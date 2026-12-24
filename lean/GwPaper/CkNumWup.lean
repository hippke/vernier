-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.CkDefs
import GwPaper.CfPoisUni

/-!
# CkNumWup (numeric leaf, kernel): upper bounds of the population Poisson weights at `D = 141`

`popWeight 141 j = ∫_0^1 poisW(λ(141, c)/2, j) dc ≤ ckWup j` for `j < 150`. Values (upper Riemann
sums with `max` of the cell end-points on 4000 cells, rounded up at 1e-12 plus 1e-12; checked against 50-digit mpmath
quadrature of `popWeight` for every 7th `j`). The upper sums themselves are rigorous: on each cell `c ↦ poisW(s(c), j)`
is unimodal (`s` increasing; `cf_poisW_le_of_le_j`, `cf_poisW_le_of_j_le` in `CfPoisUni`), so its supremum is the `max` of
the two end-point values.

## Plan (port of Cf's weight blocks with `max` instead of `min`, `D = 141`, all of `[0,1]`)
* `s(i/4000) = λ(141, i/4000)/2 = A_i/B` exactly (`Rdepth 141 · 5/32 = 1182600·143²/(20449·141²)`-type rational, cf. `cfA`).
* Kernel checker: exp UPPER bounds at the nodes (`exp(-δ) ≤ T₄(δ)` alternating Taylor with even degree, recurrence as
  `cfTay` but rounded up), Poisson rows by `x_{j+1} = ⌈x_j s/(j+1)⌉`, `max` of neighbouring rows, block sums; split into
  blocks of 500 cells (8 kernel files `CkWupK0..7` plus `CkWupSound`; create them with prefix `Ck`).
* Soundness: as `cfWCheck_sound` (`CfWBlockSound`), with `max` and upper rounding; then the Riemann upper bound
  `∫_0^1 f ≤ (1/N) Σ_i max(f(c_i), f(c_{i+1}))` from unimodality (`intervalIntegral.integral_mono_on` cell by cell,
  `intervalIntegral.sum_integral_adjacent_intervals`).
Expected 6-10 files, 100-250 lines each.

## Proof as done (2026-12-23; one file, no extra kernel files)
* Correction to the plan: on the cell that contains the mode `s = j` (exists for `60 ≤ j < 150`) the supremum of the
  unimodal integrand is the peak `poisW(j, j)`, not the `max` of the end-points; with the 4000-cell grid of the table the
  peak cells exceed the 1e-12 margin (exact mirror: up to 5.5e-11 over `ckWup j` for `j ≥ 140`). The statement is still true:
  the proof uses the finer grid `i/4200`, the end-point `max` on monotone cells and an upper bound of `poisW(j, j)` on
  the peak cell (`ckwBd`); margin ≥ 1.05e-12 for all `j < 150` (≥ 3e-7 for `j ≥ 60`).
* Kernel: 8 blocks of 525 cells (`ckw_k0..7`, ≈ 12 s and ≈ 2.5 GB each), the start value `exp(-s_0)` by 400 Taylor steps
  from `exp 0 = 1` (`ckw_kstart`), the final rational sum check against `ckWup` (`ckw_kfin`).
* Soundness: `ckwTay_sound` (`Σ_{i<13} δ^i/i! ≤ e^δ`), `ckwRow_sound`, `ckwPeak_sound`, `ckw_cell` (unimodality via
  `cf_poisW_le_of_le_j` / `cf_poisW_le_of_j_le`), `ckwBlock_inv`, `ckwCheck_sound`, `ckw_chain` (adjacent intervals).
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

/-! ## Exact integer checker (kernel side)

Grid `c_i = i/4200` (finer than the 4000 cells of the table: the cell containing the mode `s = j` needs the peak value
`poisW(j, j)` instead of the end-point `max`, and the finer grid pays for it with a large margin, ≥ 3e-7 for `j ≥ 60`).
`s_i = λ(141, c_i)/2 = ckwA i / ckwB` exactly. Values at scale `ckwW = 2^768`, all rounded UP:
* `exp(-δ) ≤ 1/T₁₃(δ)` with `T₁₃(δ) = Σ_{i<13} δ^i/i! ≤ e^δ` (`ckwTay`), `e_{i+1} = ⌊e_i·t/2^768⌋ + 1` (`ckwStep`);
* Poisson rows `x_{k+1} = ⌊x_k a/(B (k+1))⌋ + 1` (`ckwRow`);
* cell bound: `poisW(j, j)` (`ckwPeak`) if `s_i < j < s_{i+1}`, else `max` of the two end-point rows (`ckwBd`).
Data `ckwEs`, `ckwTs`. -/

/-- Grid denominator. -/
def ckwN : ℕ := 4200
/-- Number of Poisson weights. -/
def ckwJ : ℕ := 150
/-- Scale of the Poisson values (irreducible for the elaborator; the kernel unfolds it). -/
@[irreducible] def ckwW : ℕ := Nat.pow 2 768
/-- `s(i/4200) = ckwA i / ckwB` (`Rdepth 141 · 5/32 = 1182600/19881`). -/
def ckwB : ℕ := 19881 * ckwN ^ 4
def ckwA (i : ℕ) : ℕ := 1182600 * (ckwN ^ 4 + 6 * ckwN ^ 2 * i ^ 2 + i ^ 4)

/-- `12! · B^12 · T₁₃(d/B)`. -/
def ckwTayP (d : ℕ) : ℕ :=
  479001600 * ckwB ^ 12 + 479001600 * d * ckwB ^ 11 + 239500800 * d ^ 2 * ckwB ^ 10 +
  79833600 * d ^ 3 * ckwB ^ 9 + 19958400 * d ^ 4 * ckwB ^ 8 + 3991680 * d ^ 5 * ckwB ^ 7 +
  665280 * d ^ 6 * ckwB ^ 6 + 95040 * d ^ 7 * ckwB ^ 5 + 11880 * d ^ 8 * ckwB ^ 4 +
  1320 * d ^ 9 * ckwB ^ 3 + 132 * d ^ 10 * ckwB ^ 2 + 12 * d ^ 11 * ckwB + d ^ 12

def ckwWQ : ℕ := ckwW * (479001600 * ckwB ^ 12)

/-- `⌊2^768 / T₁₃(d/B)⌋ + 1 ≥ 2^768 · exp(-d/B)`. -/
def ckwTay (d : ℕ) : ℕ := Nat.add (Nat.div ckwWQ (ckwTayP d)) 1

/-- One exp step: `⌊e · ckwTay d / 2^768⌋ + 1`. -/
def ckwStep (e d : ℕ) : ℕ := Nat.add (Nat.div (Nat.mul e (ckwTay d)) ckwW) 1

/-- Row of Poisson upper bounds `[x_j, …, x_{j+n-1}]`, `x_{k+1} = ⌊x_k a/(B(k+1))⌋ + 1` (fuel `n`). -/
def ckwRow (a : ℕ) : ℕ → ℕ → ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ) (fun _ _ => [])
    (fun _ ih j x => x :: ih (Nat.succ j) (Nat.add (Nat.div (Nat.mul x a) (Nat.mul ckwB (Nat.succ j))) 1))

/-- Upper bound of `2^768 · poisW(j, j)` from `e ≥ 2^768 exp(-a/B)`, `a ≤ jB`. -/
def ckwPeak (e a j : ℕ) : ℕ :=
  (ckwRow (Nat.mul j ckwB) (Nat.succ j) 0 (ckwStep e (Nat.sub (Nat.mul j ckwB) a))).getD j 0

/-- Cell bound: the peak if `a0 < jB < a1`, else the larger end-point value. -/
def ckwBd (a0 a1 e j p q : ℕ) : ℕ :=
  cond (Nat.ble (Nat.succ a0) (Nat.mul j ckwB) && Nat.ble (Nat.succ (Nat.mul j ckwB)) a1)
    (ckwPeak e a0 j) (cond (Nat.ble p q) q p)

/-- Elementwise `acc_j + ckwBd …` (indices from `j`). -/
def ckwAdd (a0 a1 e : ℕ) : List ℕ → List ℕ → List ℕ → ℕ → List ℕ
  | c :: cs, p :: ps, q :: qs, j => Nat.add c (ckwBd a0 a1 e j p q) :: ckwAdd a0 a1 e cs ps qs (Nat.succ j)
  | _, _, _, _ => []

/-- Process `n` cells from node `i`: state `(e_i, row_i, acc)`. -/
def ckwBlock : ℕ → ℕ → ℕ → List ℕ → List ℕ → ℕ × List ℕ × List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → List ℕ → ℕ × List ℕ × List ℕ)
    (fun _ e prev acc => (e, prev, acc))
    (fun _ ih i e prev acc =>
      let e' := ckwStep e (Nat.sub (ckwA (Nat.succ i)) (ckwA i))
      let row := ckwRow (ckwA (Nat.succ i)) ckwJ 0 e'
      ih (Nat.succ i) e' row (ckwAdd (ckwA i) (ckwA (Nat.succ i)) e acc prev row 0))

/-- `acc_j · 2^64 ≤ T_j · 4200 · 2^768` for every entry of `acc`. -/
def ckwAllLe : List ℕ → List ℕ → Bool
  | a :: as, t :: ts => Nat.ble (Nat.mul a (Nat.pow 2 64)) (Nat.mul t (Nat.mul ckwN ckwW)) && ckwAllLe as ts
  | [], _ => true
  | _ :: _, [] => false

/-- Block check: from `e0 ≥ 2^768 exp(-s_{i0})`: `e1 ≥ 2^768 exp(-s_{i0+n})` and `T_j/2^64 ≥ ∫` over the block. -/
def ckwCheck (i0 n e0 e1 : ℕ) (T : List ℕ) : Bool :=
  let r := ckwBlock n i0 e0 (ckwRow (ckwA i0) ckwJ 0 e0) (List.replicate ckwJ 0)
  Nat.ble r.1 e1 && ckwAllLe r.2.2 T

/-- `k` exp steps of size `d`. -/
def ckwIter : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ e => e) (fun _ ih d e => ih d (ckwStep e d))

/-- Upper bounds `E_b ≥ 2^768 · exp(-s_{525 b})` at the block boundaries (generated, exact mirror). -/
def ckwEs : List ℕ := [
  22776887585876315295071396970400607655539615888062985930164006093410641561878943199407578366248227642146928295847327606257116319678797737732091716267182700465708904685463704675269933634099312897967950099204,
  84975312690675239263427397125522303005995776081178476379380490995198216824177044637599468661955677202313279083684410471671601684592770490868709640038137532337603590451062361144041362315187861481616698805,
  3706839177710730906635182533965646802174813695706267354122541160250630871108622536756165630634263195077167888699974710467927980380559213078177537722507755002390412180316227501357597774205825528541,
  1120920159189614204700657823994078109697178293009912766341833751584253756457459499074789964351395005021463168088966325039820946316037610525115597977003171151257160275820599094427491404,
  983070236967220678872773121125270214967458894987393782936642656171374703792272053477343945797236213487627072165472557512606881718482892407864319913812441206137390507,
  738318765538461343647591308865020853581510616775690634773322868761195941259709310053077496348480645075269016573273526436489725383935827998873,
  98945239395892053519971633622123888125724969547650130701539348019064249061579024926647883428526928118760777670,
  347945539020083485044331520455731113963531181592001946913204690550900794,
  3331948938815235121630897]

/-- Block tables `T_b` (scale `2^64`): upper bounds of `∫` over block `b` (generated). -/
def ckwTs : List (List ℕ) := [
  [1, 1, 1, 1, 1, 1,
    1, 8, 54, 354, 2124, 11597,
    58058, 268349, 1151960, 4616301, 17346318, 61359147,
    205030404, 649186471, 1953172120, 5597853817, 15317983933, 40103488188,
    100644086107, 242537017837, 562147724833, 1255024293595, 2702607646079, 5620840661860,
    11303883974609, 22006410981789, 41516648188486, 75975855510352, 134993439259205, 233084801724667,
    391416298762120, 639775516331898, 1018597077418539, 1580772237873015, 2392869856041397, 3535318954503156,
    5101075182349068, 7192340453668956, 9915045144794149, 13371039851277770, 17648264033509805, 22809525926639640,
    28880887283171100, 35840932304022243, 43612347666077617, 52057199405618796, 60977039058787991, 70118517755323718,
    79184581944786679, 87850648458708973, 95784508575389982, 102668190816673876, 108219703556582999, 112212532040330329,
    114491493125472064, 114984235990571130, 113699762824813896, 110727353353212759, 106228043352582962, 100420914391995154,
    93564785637438964, 85940924242220538, 77837266891669302, 69530067366078256, 61270266775469531, 53273418143803188,
    45713432031800592, 38720026054106565, 32379447466653350, 26737825148196198, 21806399790105575, 17567869520345126,
    13983153420160358, 10997993358047234, 8548960498130935, 6568584649812188, 4989465042842635, 3747338612566969,
    2783170584810613, 2044390997247335, 1485432310057840, 1067732215776286, 759357943863717, 534389586769432,
    372175415920504, 256545937822396, 175048525757210, 118242703567756, 79078465728977, 52366586071981,
    34340402614019, 22302492056085, 14346269604493, 9141170445730, 5770062035452, 3608383481035,
    2235811424010, 1372725857668, 835206101652, 503615336977, 300976901026, 178290857548,
    104693263570, 60944366460, 35172589017, 20126174163, 11419151525, 6424675804,
    3584609894, 1983507763, 1088566027, 592558995, 319956544, 171379627,
    91067201, 48009235, 25111497, 13032572, 6711532, 3429818,
    1739411, 875464, 437323, 216829, 106710, 52130,
    25281, 12171, 5818, 2761, 1301, 609,
    283, 131, 60, 28, 13, 6,
    3, 2, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 5, 28,
    153, 779, 3680, 16246, 67268, 262230,
    965788, 3370943, 11181520, 35336451, 106637432, 307939745,
    852549625, 2266904662, 5798417967, 14288919725, 33970937590, 78018433681,
    173298469774, 372728823256, 777060590812, 1571868436599, 3088076427691, 5897381227663,
    10957162892352, 19822329179589, 34943136448855, 60067181131551, 100759081132663, 165041523513562,
    264145381215510, 413334339534017, 632741993436839, 948129290656576, 1391441723064500, 2001024355220570,
    2821344801540492, 3902085368146489, 5296499787266320, 7058988323936457, 9241924614834282, 11891861206754655,
    15045337374988677, 18724598896913019, 22933601038813902, 27654691019756503, 32846346828473405, 38442283667324369,
    44352132435610725, 50463757864203342, 56647133295805300, 62759543136098599, 68651760606653498, 74174762229503937,
    79187905279172540, 83564209893626003, 87193533888481157, 89988879753092563, 91889453636169255, 92862258272401571,
    92902246888019202, 92031153973897902, 90295193624994246, 87761864308599747, 84516120957323936, 80656174570811990,
    76289161188504149, 71526891912906406, 66481859025648441, 61263634564412930, 55975760145031604, 50712081293034963,
    45555873154259254, 40579801586543136, 35843879128104814, 31395196151004320, 27268137368081302, 23485017007783985,
    20057056741837013, 16985624408359243, 14263649554444439, 11877133856942177, 9806680327887404, 8028974344670254,
    6518161188921822, 5247077988214202, 4188311722498022, 3315068316783438, 2601849962600812, 2024948065375379,
    1562767212270502, 1196001144458789, 907684963974839, 683148945278613, 509898710882145, 377444587312522,
    277100113301579, 201766329258537, 145714981863019, 104380403015773, 74166763138177, 52274774987301,
    36549790863249, 25351596638933, 17445026227881, 11909741827306, 8067078356643, 5421662050610,
    3615514245349, 2392481350439, 1571040582646, 1023778976514, 662101602126, 424974046055,
    270731780956, 171188607718, 107445682427, 66942392553, 41402947017, 25421348575,
    15496109860, 9378274315, 5635320163, 3362241017, 1991923809, 1171842282,
    684600110, 397186783, 228855398, 130964765, 74437700, 42023738,
    23565552, 13126821, 7263703, 3992921, 2180594, 1183116],
  [1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    2, 6, 25, 98, 369, 1337,
    4640, 15470, 49611, 153246, 456593, 1313879,
    3655842, 9847196, 25703210, 65078984, 159984045, 382187157,
    887971637, 2008105888, 4423458622, 9498003648, 19892527024, 40664304820,
    81183603113, 158383128289, 302119179842, 563779828195, 1029737030028, 1841805245946,
    3227517497372, 5543709770436, 9337526512353, 15429389489888, 25022531104952, 39843168412641,
    62314059702929, 95761837852275, 144655019069735, 214864930813913, 313936153773421, 451346812683133,
    638732795732053, 890044561412169, 1221601580906531, 1652008675206027, 2201901437271172, 2893495196281229,
    3749923753168275, 4794369991990076, 6049009416504890, 7533808040875795, 9265235773113115, 11254973120100927,
    13508700414018728, 16025062885948109, 18794900546387836, 21800818639683108, 25017153117962345, 28410357840372090,
    31939808602654724, 35558986753845970, 39216975353391096, 42860176625981538, 46434143335722060, 49886521046792112,
    53167677274131536, 56230882324051653, 59034788495016060, 61544339648640796, 63731325298055772, 65574585221832488,
    67059895423922603, 68179586595315758, 68931960018503056, 69320572430377104, 69353460854822379, 69042371660245497,
    68402046448579333, 67449602529137477, 66204029478374328, 64685807360255567, 62916638064068962, 60919270031478666,
    58717389095188903, 56335544505893749, 53799079346917958, 51134037953575078, 48367028943068608, 45525030145866023,
    42635130184185934, 39724209779680236, 36818573316672000, 33943530235157118, 31122084154322432, 28375886001514280,
    25724996993124348, 23187019633756882, 20776841214727793, 18506458074389660, 16384887934616621, 14418172191168822,
    12609464850649344, 10959200240078766, 9465327940749298, 8123600786387894, 6927900283163402, 5870583426810761,
    4942835501591045, 4135014879071717, 3436977886836520, 2838374268179408, 2328906388236679, 1898547965279657,
    1537720555848516, 1237428176182881, 989352218831827, 785910181478412, 620282659725688, 486413590952498,
    378988918145305, 293398730589391, 225687598934222, 172497322444907, 131005708886613, 98864367355077,
    74137856528342, 55245929689999, 40910077417065, 30105103452416, 22016085274397, 16000768030130],
  [1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 3,
    8, 24, 70, 200, 561, 1536,
    4108, 10736, 27424, 68510, 167466, 400726,
    939113, 2156391, 4853559, 10712543, 23194993, 49286609,
    102814503, 210631236, 423917256, 838438820, 1630162871, 3116685079,
    5861192049, 10845134579, 19749724029, 35406402878, 62504534764, 108682916418,
    186182635959, 314304401812, 522995236176, 857987642964, 1388027333868, 2214848807411,
    3486683273560, 5416197816608, 8303850448783, 12567679892179, 18780504203795, 27715348623044,
    40399630104036, 58178167472172, 82784444101224, 116418720401335, 161830591458623, 222402449989746,
    302229112366604, 406187689106881, 539990748493721, 710215067874269, 924297933233746, 1190493167589726,
    1517779951808950, 1915719114872604, 2394253923736471, 2963455434973102, 3633216044309928, 4412898774368593,
    5310953799655435, 6334517400638876, 7489011627137380, 8777765110975479, 10201676422931101, 11758940923772903,
    13444860124730582, 15251749183709647, 17168953483175587, 19182979547461667, 21277739244146478, 23434899726186619,
    25634325386266580, 27854592674244437, 30073554376870016, 32268944086066353, 34419856200361060, 36505941010597821,
    38507767000539582, 40407791883212576, 42190698876347155, 43843631875386750, 45356324770440082, 46721125998167674,
    47932924839772190, 48988990653370746, 49888739924055041, 50633448579131145, 51225928392517976, 51670186519757179,
    51971086365069878, 52134026241798708, 52164649841731118, 52068599589569571, 51851320739470506, 51517920771224985,
    51073085440868054, 50521049880798905, 49865620541406150, 49110241600312760, 48258097786547320, 47312244397912831,
    46275754630250151, 45151874167987008, 43944173271955513, 42656687296489776, 41294037617185250, 39861526289648498,
    38365199318347905, 36811875119229663, 35209136533541496, 33565286516425822, 31889269307591028, 30190560422999576],
  [1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 2, 4, 9, 22, 52,
    120, 275, 622, 1389, 3058, 6639,
    14218, 30036, 62604, 128767, 261405, 523857,
    1036512, 2025215, 3908178, 7449957, 14030629, 26110241,
    48019747, 87290616, 156861391, 278693055, 489617940, 850683256,
    1461890872, 2485160993, 4179665466, 6955523384, 11454398392, 18668991227,
    30118027086, 48099372217, 76051676498, 119064731498, 184590834287, 283424069090,
    431031656611, 649341285338, 969110280095, 1433025884633, 2099709709777, 3048821890186,
    4387479498497, 6258216492788, 8848715566907, 12403531908328, 17238000923205, 23754472307053,
    32460937585021, 43992014339482, 59132115968453, 78840470961132, 104277462650033, 136831544304566,
    178145753486892, 230142615261939, 295046000718956, 375398312573799, 474071222522720, 594268105425228,
    739516322570608, 913647617193707, 1120765112944418, 1365195757263622, 1651427526294448, 1984031297230962,
    2367567979841294, 2806482254068542, 3304985049453928, 3866927682113815, 4495671289034142, 5193955818775426,
    5963773305279886, 6806250425583452, 7721545389831257, 8708764011830337, 9765899353350887, 10889798633992209,
    12076160175053593, 13319562039928447, 14613522797512345, 15950593531342981, 17322478914037793, 18720183933986476],
  [1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 2, 3, 5,
    10, 21, 41, 82, 161, 315,
    612, 1179, 2250, 4257, 7981, 14832,
    27327, 49915, 90398, 162334, 289072, 510488,
    894085, 1553162, 2676272, 4574559, 7757172, 13050350,
    21783836, 36080163, 59299722, 96719618, 156560274, 251524701,
    401086834, 634864664, 997550401, 1556055638, 2409779503, 3705240736,
    5656753204, 8575395665, 12909262236, 19298916266, 28653147387, 42251592748,
    61882573648, 90026661734, 130099063841, 186766931787, 266361178522, 377406308894],
  [1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1]]

def ckwE (b : ℕ) : ℕ := ckwEs.getD b 0
def ckwT (b : ℕ) : List ℕ := ckwTs.getD b []
/-- `Σ_{b<m} (T_b)_j`. -/
def ckwTS (j : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun m ih => Nat.add ih ((ckwT m).getD j 0))

/-! ## Kernel checks -/

theorem ckw_kstart : Nat.ble (ckwIter 400 (ckwA 0 / 400) ckwW) (ckwE 0) = true := by decide +kernel

theorem ckw_kfin :
    (List.range 150).all (fun j => decide (((ckwTS j 8 : ℕ) : ℚ) / 2 ^ 64 ≤ ckWup j)) = true := by
  decide +kernel

theorem ckw_k0 : ckwCheck (525 * 0) 525 (ckwE 0) (ckwE (0 + 1)) (ckwT 0) = true := by
  decide +kernel

theorem ckw_k1 : ckwCheck (525 * 1) 525 (ckwE 1) (ckwE (1 + 1)) (ckwT 1) = true := by
  decide +kernel

theorem ckw_k2 : ckwCheck (525 * 2) 525 (ckwE 2) (ckwE (2 + 1)) (ckwT 2) = true := by
  decide +kernel

theorem ckw_k3 : ckwCheck (525 * 3) 525 (ckwE 3) (ckwE (3 + 1)) (ckwT 3) = true := by
  decide +kernel

theorem ckw_k4 : ckwCheck (525 * 4) 525 (ckwE 4) (ckwE (4 + 1)) (ckwT 4) = true := by
  decide +kernel

theorem ckw_k5 : ckwCheck (525 * 5) 525 (ckwE 5) (ckwE (5 + 1)) (ckwT 5) = true := by
  decide +kernel

theorem ckw_k6 : ckwCheck (525 * 6) 525 (ckwE 6) (ckwE (6 + 1)) (ckwT 6) = true := by
  decide +kernel

theorem ckw_k7 : ckwCheck (525 * 7) 525 (ckwE 7) (ckwE (7 + 1)) (ckwT 7) = true := by
  decide +kernel

/-! ## Real side -/

/-- `s(c) = lamOf 141 c / 2`. -/
def ckwS (c : ℝ) : ℝ := GwQ1.lamOf 141 c / 2
/-- The integrand of `popWeight 141 j`. -/
def ckwF (j : ℕ) (c : ℝ) : ℝ := GwQ1.poisW (ckwS c) j

private lemma ckw_B_pos : (0 : ℝ) < (ckwB : ℝ) := by
  have : 0 < ckwB := by unfold ckwB ckwN; norm_num
  exact_mod_cast this

set_option exponentiation.threshold 800 in
private lemma ckw_W_pos' : 0 < ckwW := by unfold ckwW; exact Nat.two_pow_pos 768

private lemma ckw_W_pos : (0 : ℝ) < (ckwW : ℝ) := by exact_mod_cast ckw_W_pos'

private lemma ckw_N_pos : (0 : ℝ) < (ckwN : ℝ) := by unfold ckwN; norm_num

private lemma ckwS_node (i : ℕ) : ckwS ((i : ℝ) / ckwN) = (ckwA i : ℝ) / ckwB := by
  unfold ckwS GwQ1.lamOf GwQ1.Rdepth GwQ1.gOrient ckwA ckwB ckwN
  push_cast
  field_simp
  ring

private lemma ckwS_mono {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) : ckwS a ≤ ckwS c := by
  have h := GwQ1.lamOf_monotoneOn 141 (show a ∈ Set.Ici (0:ℝ) from ha)
    (show c ∈ Set.Ici (0:ℝ) from ha.trans hac) hac
  unfold ckwS
  linarith

private lemma ckwS_nonneg (c : ℝ) : 0 ≤ ckwS c := by
  unfold ckwS
  have := GwQ1.lamOf_nonneg 141 c
  linarith

private lemma ckwF_continuous (j : ℕ) : Continuous (ckwF j) := by
  unfold ckwF GwQ1.poisW ckwS GwQ1.lamOf GwQ1.gOrient
  fun_prop

private lemma ckw_div_add_one (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := a) hb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have : a ≤ (a / b + 1) * b := by rw [Nat.add_mul, one_mul]; omega
  exact_mod_cast this

/-! ### exp steps -/

private lemma ckwTayP_eq (d : ℕ) :
    (ckwTayP d : ℝ) = 479001600 * (ckwB : ℝ) ^ 12 *
      ∑ i ∈ Finset.range 13, ((d : ℝ) / ckwB) ^ i / (i.factorial : ℝ) := by
  have hB := ckw_B_pos
  unfold ckwTayP
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]
  push_cast
  field_simp
  ring

private lemma ckwTay_sound (d : ℕ) : Real.exp (-((d : ℝ) / ckwB)) ≤ (ckwTay d : ℝ) / ckwW := by
  have hB := ckw_B_pos
  have hW := ckw_W_pos
  set δ := (d : ℝ) / ckwB with hδdef
  have hδ : 0 ≤ δ := by positivity
  set T := ∑ i ∈ Finset.range 13, δ ^ i / (i.factorial : ℝ) with hTdef
  have hT1 : 1 ≤ T := by
    rw [hTdef, Finset.sum_range_succ']
    have : 0 ≤ ∑ i ∈ Finset.range 12, δ ^ (i + 1) / ((i + 1).factorial : ℝ) :=
      Finset.sum_nonneg (fun i _ => by positivity)
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    linarith
  have hTe : T ≤ Real.exp δ := Real.sum_le_exp_of_nonneg hδ 13
  have hP : (ckwTayP d : ℝ) = 479001600 * (ckwB : ℝ) ^ 12 * T := ckwTayP_eq d
  have hPpos : (0 : ℝ) < (ckwTayP d : ℝ) := by rw [hP]; positivity
  have hPpos' : 0 < ckwTayP d := by exact_mod_cast hPpos
  have hWQ : (ckwWQ : ℝ) = ckwW * (479001600 * (ckwB : ℝ) ^ 12) := by unfold ckwWQ; push_cast; ring
  have h1 : (ckwWQ : ℝ) / ckwTayP d ≤ ckwTay d := ckw_div_add_one _ _ hPpos'
  have h2 : Real.exp (-δ) ≤ 1 / T := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) hTe
  calc Real.exp (-δ) ≤ 1 / T := h2
    _ = ((ckwWQ : ℝ) / ckwTayP d) / ckwW := by
        rw [hWQ, hP]; field_simp
    _ ≤ (ckwTay d : ℝ) / ckwW := div_le_div_of_nonneg_right h1 hW.le

private lemma ckwStep_sound {e d : ℕ} {x : ℝ} (he : Real.exp (-x) ≤ (e : ℝ) / ckwW) :
    Real.exp (-(x + (d : ℝ) / ckwB)) ≤ (ckwStep e d : ℝ) / ckwW := by
  have hW := ckw_W_pos
  have h1 : ((e * ckwTay d : ℕ) : ℝ) / ckwW ≤ (ckwStep e d : ℝ) :=
    ckw_div_add_one _ _ ckw_W_pos'
  have ht := ckwTay_sound d
  rw [neg_add, Real.exp_add]
  calc Real.exp (-x) * Real.exp (-((d : ℝ) / ckwB))
      ≤ ((e : ℝ) / ckwW) * ((ckwTay d : ℝ) / ckwW) :=
        mul_le_mul he ht (Real.exp_nonneg _) (by positivity)
    _ = ((e * ckwTay d : ℕ) : ℝ) / ckwW / ckwW := by push_cast; field_simp
    _ ≤ (ckwStep e d : ℝ) / ckwW := div_le_div_of_nonneg_right h1 hW.le

private lemma ckwIter_succ (k d e : ℕ) : ckwIter (k + 1) d e = ckwIter k d (ckwStep e d) := rfl

private lemma ckwIter_sound : ∀ (k d e : ℕ) (x : ℝ), Real.exp (-x) ≤ (e : ℝ) / ckwW →
    Real.exp (-(x + (k : ℝ) * ((d : ℝ) / ckwB))) ≤ (ckwIter k d e : ℝ) / ckwW := by
  intro k
  induction k with
  | zero =>
    intro d e x he
    rw [show ckwIter 0 d e = e from rfl]
    simpa using he
  | succ k ih =>
    intro d e x he
    rw [ckwIter_succ]
    have := ih d (ckwStep e d) (x + (d : ℝ) / ckwB) (ckwStep_sound he)
    convert this using 3
    push_cast; ring

/-! ### Poisson rows -/

private lemma ckwRow_succ (a n j x : ℕ) :
    ckwRow a (n + 1) j x = x :: ckwRow a n (j + 1) (x * a / (ckwB * (j + 1)) + 1) := rfl

private lemma ckwRow_zero (a j x : ℕ) : ckwRow a 0 j x = [] := rfl

private lemma ckwRow_length (a n j x : ℕ) : (ckwRow a n j x).length = n := by
  induction n generalizing j x with
  | zero => rw [ckwRow_zero]; rfl
  | succ n ih => rw [ckwRow_succ, List.length_cons, ih]

private lemma ckw_poisW_succ (μ : ℝ) (j : ℕ) :
    GwQ1.poisW μ (j + 1) = GwQ1.poisW μ j * μ / ((j + 1 : ℕ) : ℝ) := by
  unfold GwQ1.poisW
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

private lemma ckwRow_sound (a : ℕ) : ∀ (n j x k : ℕ), k < n →
    GwQ1.poisW ((a : ℝ) / ckwB) j ≤ (x : ℝ) / ckwW →
    GwQ1.poisW ((a : ℝ) / ckwB) (j + k) ≤ (((ckwRow a n j x).getD k 0 : ℕ) : ℝ) / ckwW := by
  have hs := ckw_W_pos
  have hB := ckw_B_pos
  have hμ0 : (0 : ℝ) ≤ (a : ℝ) / ckwB := by positivity
  intro n
  induction n with
  | zero => intro j x k hk; omega
  | succ n ih =>
    intro j x k hk hx
    rw [ckwRow_succ]
    cases k with
    | zero => simpa using hx
    | succ k' =>
      rw [List.getD_cons_succ, show j + (k' + 1) = (j + 1) + k' by ring]
      refine ih (j + 1) _ k' (by omega) ?_
      have hj : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hBj : 0 < ckwB * (j + 1) := by
        have : 0 < ckwB := by exact_mod_cast hB
        positivity
      rw [ckw_poisW_succ]
      calc GwQ1.poisW ((a : ℝ) / ckwB) j * ((a : ℝ) / ckwB) / ((j + 1 : ℕ) : ℝ)
          ≤ (x : ℝ) / ckwW * ((a : ℝ) / ckwB) / ((j + 1 : ℕ) : ℝ) := by
            apply div_le_div_of_nonneg_right _ hj.le
            exact mul_le_mul_of_nonneg_right hx hμ0
        _ = (((x * a : ℕ) : ℝ) / ((ckwB * (j + 1) : ℕ) : ℝ)) / ckwW := by
            push_cast; field_simp
        _ ≤ (((x * a / (ckwB * (j + 1)) + 1 : ℕ) : ℝ)) / ckwW :=
            div_le_div_of_nonneg_right (ckw_div_add_one _ _ hBj) hs.le

/-! ### Peak and cell bound -/

private lemma ckw_poisW_le_peak {s : ℝ} (hs : 0 ≤ s) (j : ℕ) :
    GwQ1.poisW s j ≤ GwQ1.poisW (j : ℝ) j := by
  rcases le_total s j with h | h
  · exact cf_poisW_le_of_le_j hs h le_rfl
  · exact cf_poisW_le_of_j_le le_rfl h

private lemma ckwPeak_sound {e a j : ℕ} (he : Real.exp (-((a : ℝ) / ckwB)) ≤ (e : ℝ) / ckwW)
    (ha : a ≤ j * ckwB) : GwQ1.poisW (j : ℝ) j ≤ (ckwPeak e a j : ℝ) / ckwW := by
  have hB := ckw_B_pos
  have hs := ckwStep_sound (d := j * ckwB - a) he
  have hjB : ((j * ckwB : ℕ) : ℝ) / ckwB = j := by push_cast; field_simp
  have hx : (a : ℝ) / ckwB + ((j * ckwB - a : ℕ) : ℝ) / ckwB = ((j * ckwB : ℕ) : ℝ) / ckwB := by
    rw [Nat.cast_sub ha]; field_simp; ring
  rw [hx] at hs
  have h0 : GwQ1.poisW (((j * ckwB : ℕ) : ℝ) / ckwB) 0 ≤
      (ckwStep e (j * ckwB - a) : ℝ) / ckwW := by
    unfold GwQ1.poisW; simpa using hs
  have := ckwRow_sound (j * ckwB) (j + 1) 0 _ j (by omega) h0
  rw [Nat.zero_add, hjB] at this
  exact this

private lemma ckw_cond_ge_left (p q : ℕ) : p ≤ cond (Nat.ble p q) q p := by
  cases h : Nat.ble p q
  · exact le_rfl
  · simpa [Nat.ble_eq] using h

private lemma ckw_cond_ge_right (p q : ℕ) : q ≤ cond (Nat.ble p q) q p := by
  cases h : Nat.ble p q
  · have : ¬ p ≤ q := by
      intro hpq
      have : Nat.ble p q = true := Nat.ble_eq.symm ▸ hpq
      rw [h] at this; exact absurd this Bool.false_ne_true
    show q ≤ p; omega
  · exact le_rfl

private lemma ckw_cell (i j e p q : ℕ) (he : Real.exp (-((ckwA i : ℝ) / ckwB)) ≤ (e : ℝ) / ckwW)
    (hp : GwQ1.poisW ((ckwA i : ℝ) / ckwB) j ≤ (p : ℝ) / ckwW)
    (hq : GwQ1.poisW ((ckwA (i + 1) : ℝ) / ckwB) j ≤ (q : ℝ) / ckwW) :
    ∫ c in ((i : ℝ) / ckwN)..(((i + 1 : ℕ) : ℝ) / ckwN), ckwF j c ≤
      (ckwBd (ckwA i) (ckwA (i + 1)) e j p q : ℝ) / (ckwN * ckwW) := by
  have hW := ckw_W_pos
  have hN := ckw_N_pos
  have hB := ckw_B_pos
  have hab : (i : ℝ) / ckwN ≤ ((i + 1 : ℕ) : ℝ) / ckwN := by
    apply div_le_div_of_nonneg_right _ hN.le; push_cast; linarith
  have ha0 : 0 ≤ (i : ℝ) / ckwN := by positivity
  set M := (ckwBd (ckwA i) (ckwA (i + 1)) e j p q : ℝ) / ckwW with hM
  have hpt : ∀ c ∈ Set.Icc ((i : ℝ) / ckwN) (((i + 1 : ℕ) : ℝ) / ckwN), ckwF j c ≤ M := by
    intro c hc
    have hs1 : (ckwA i : ℝ) / ckwB ≤ ckwS c := by rw [← ckwS_node]; exact ckwS_mono ha0 hc.1
    have hs2 : ckwS c ≤ (ckwA (i + 1) : ℝ) / ckwB := by
      rw [← ckwS_node]; exact ckwS_mono (ha0.trans hc.1) hc.2
    unfold ckwF
    by_cases hpk : ckwA i < j * ckwB ∧ j * ckwB < ckwA (i + 1)
    · have hc1 : (Nat.ble (Nat.succ (ckwA i)) (Nat.mul j ckwB) &&
          Nat.ble (Nat.succ (Nat.mul j ckwB)) (ckwA (i + 1))) = true := by
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact ⟨hpk.1, hpk.2⟩
      have hbd : ckwBd (ckwA i) (ckwA (i + 1)) e j p q = ckwPeak e (ckwA i) j := by
        unfold ckwBd; rw [hc1]; rfl
      rw [hM, hbd]
      exact (ckw_poisW_le_peak (ckwS_nonneg c) j).trans (ckwPeak_sound he hpk.1.le)
    · have hc1 : (Nat.ble (Nat.succ (ckwA i)) (Nat.mul j ckwB) &&
          Nat.ble (Nat.succ (Nat.mul j ckwB)) (ckwA (i + 1))) = false := by
        rw [Bool.eq_false_iff]
        intro h
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
        exact hpk ⟨h.1, h.2⟩
      have hbd : ckwBd (ckwA i) (ckwA (i + 1)) e j p q = cond (Nat.ble p q) q p := by
        unfold ckwBd; rw [hc1]; rfl
      rw [hM, hbd]
      rcases not_and_or.1 hpk with h | h
      · -- `j B ≤ A_i`: decreasing part
        have hj : (j : ℝ) ≤ (ckwA i : ℝ) / ckwB := by
          rw [le_div_iff₀ hB]; exact_mod_cast not_lt.1 h
        refine (cf_poisW_le_of_j_le hj hs1).trans (hp.trans ?_)
        apply div_le_div_of_nonneg_right _ hW.le
        exact_mod_cast ckw_cond_ge_left p q
      · -- `A_{i+1} ≤ j B`: increasing part
        have hj : (ckwA (i + 1) : ℝ) / ckwB ≤ j := by
          rw [div_le_iff₀ hB]; exact_mod_cast not_lt.1 h
        refine (cf_poisW_le_of_le_j (ckwS_nonneg c) hs2 hj).trans (hq.trans ?_)
        apply div_le_div_of_nonneg_right _ hW.le
        exact_mod_cast ckw_cond_ge_right p q
  have hint : ∫ c in ((i : ℝ) / ckwN)..(((i + 1 : ℕ) : ℝ) / ckwN), ckwF j c ≤
      ∫ _ in ((i : ℝ) / ckwN)..(((i + 1 : ℕ) : ℝ) / ckwN), M :=
    intervalIntegral.integral_mono_on hab ((ckwF_continuous j).intervalIntegrable _ _)
      intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  have hw : ((i + 1 : ℕ) : ℝ) / ckwN - (i : ℝ) / ckwN = 1 / ckwN := by
    push_cast; field_simp; ring
  rw [hw] at hint
  calc _ ≤ 1 / (ckwN : ℝ) * M := hint
    _ = _ := by rw [hM]; field_simp

/-! ### Accumulator and blocks -/

private lemma ckwAdd_cons (a0 a1 e c p q j0 : ℕ) (cs ps qs : List ℕ) :
    ckwAdd a0 a1 e (c :: cs) (p :: ps) (q :: qs) j0 =
      (c + ckwBd a0 a1 e j0 p q) :: ckwAdd a0 a1 e cs ps qs (j0 + 1) := rfl

private lemma ckwAdd_nil (a0 a1 e j0 : ℕ) : ckwAdd a0 a1 e [] [] [] j0 = [] := rfl

private lemma ckwAdd_spec (a0 a1 e : ℕ) (acc : List ℕ) : ∀ (p q : List ℕ) (j0 : ℕ),
    acc.length = p.length → p.length = q.length →
    (ckwAdd a0 a1 e acc p q j0).length = acc.length ∧
    ∀ k < acc.length, (ckwAdd a0 a1 e acc p q j0).getD k 0 =
      acc.getD k 0 + ckwBd a0 a1 e (j0 + k) (p.getD k 0) (q.getD k 0) := by
  induction acc with
  | nil =>
    intro p q j0 h1 h2
    cases p with
    | cons _ _ => simp at h1
    | nil =>
      cases q with
      | cons _ _ => simp at h2
      | nil =>
        rw [ckwAdd_nil]
        exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | cons c cs ih =>
    intro p q j0 h1 h2
    cases p with
    | nil => simp at h1
    | cons p ps =>
      cases q with
      | nil => simp at h2
      | cons q qs =>
        have ih' := ih ps qs (j0 + 1) (by simpa using h1) (by simpa using h2)
        rw [ckwAdd_cons]
        refine ⟨by rw [List.length_cons, List.length_cons, ih'.1], ?_⟩
        intro k hk
        cases k with
        | zero =>
          rw [List.getD_cons_zero, List.getD_cons_zero, List.getD_cons_zero, List.getD_cons_zero,
            Nat.add_zero]
        | succ k =>
          rw [List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
          rw [ih'.2 k (by simpa using hk)]
          rw [show j0 + 1 + k = j0 + (k + 1) by ring]

private lemma ckwBlock_succ (n i e : ℕ) (prev acc : List ℕ) :
    ckwBlock (n + 1) i e prev acc =
      ckwBlock n (i + 1) (ckwStep e (ckwA (i + 1) - ckwA i))
        (ckwRow (ckwA (i + 1)) ckwJ 0 (ckwStep e (ckwA (i + 1) - ckwA i)))
        (ckwAdd (ckwA i) (ckwA (i + 1)) e acc prev
          (ckwRow (ckwA (i + 1)) ckwJ 0 (ckwStep e (ckwA (i + 1) - ckwA i))) 0) := rfl

private lemma ckwBlock_zero (i e : ℕ) (prev acc : List ℕ) : ckwBlock 0 i e prev acc = (e, prev, acc) := rfl

private lemma ckwA_mono {i k : ℕ} (h : i ≤ k) : ckwA i ≤ ckwA k := by
  unfold ckwA; gcongr

private lemma ckwRow0_sound {a e : ℕ} (he : Real.exp (-((a : ℝ) / ckwB)) ≤ (e : ℝ) / ckwW) :
    ∀ j < ckwJ, GwQ1.poisW ((a : ℝ) / ckwB) j ≤ (((ckwRow a ckwJ 0 e).getD j 0 : ℕ) : ℝ) / ckwW := by
  intro j hj
  have h0 : GwQ1.poisW ((a : ℝ) / ckwB) 0 ≤ (e : ℝ) / ckwW := by
    unfold GwQ1.poisW; simpa using he
  have := ckwRow_sound a ckwJ 0 e j hj h0
  rwa [Nat.zero_add] at this

private lemma ckwBlock_inv : ∀ (n i e : ℕ) (prev acc : List ℕ),
    Real.exp (-((ckwA i : ℝ) / ckwB)) ≤ (e : ℝ) / ckwW → prev.length = ckwJ →
    (∀ j < ckwJ, GwQ1.poisW ((ckwA i : ℝ) / ckwB) j ≤ ((prev.getD j 0 : ℕ) : ℝ) / ckwW) →
    acc.length = ckwJ →
    Real.exp (-((ckwA (i + n) : ℝ) / ckwB)) ≤ ((ckwBlock n i e prev acc).1 : ℝ) / ckwW ∧
    (ckwBlock n i e prev acc).2.2.length = ckwJ ∧
    ∀ j < ckwJ, (∫ c in ((i : ℝ) / ckwN)..(((i + n : ℕ) : ℝ) / ckwN), ckwF j c) +
        ((acc.getD j 0 : ℕ) : ℝ) / (ckwN * ckwW) ≤
      (((ckwBlock n i e prev acc).2.2.getD j 0 : ℕ) : ℝ) / (ckwN * ckwW) := by
  intro n
  induction n with
  | zero =>
    intro i e prev acc he _ _ ha
    rw [ckwBlock_zero]
    refine ⟨by simpa using he, ha, ?_⟩
    intro j _
    simp
  | succ n ih =>
    intro i e prev acc he hp hpj ha
    rw [ckwBlock_succ]
    set e' := ckwStep e (ckwA (i + 1) - ckwA i) with he'
    set row := ckwRow (ckwA (i + 1)) ckwJ 0 e' with hrow
    have hB := ckw_B_pos
    have hexp : Real.exp (-((ckwA (i + 1) : ℝ) / ckwB)) ≤ (e' : ℝ) / ckwW := by
      have := ckwStep_sound (d := ckwA (i + 1) - ckwA i) he
      rw [Nat.cast_sub (ckwA_mono (Nat.le_succ i))] at this
      convert this using 3
      field_simp; ring
    have hrowlen : row.length = ckwJ := ckwRow_length _ _ _ _
    have hrowj := ckwRow0_sound hexp
    have hspec := ckwAdd_spec (ckwA i) (ckwA (i + 1)) e acc prev row 0 (by omega) (by omega)
    obtain ⟨h1, h2, h3⟩ := ih (i + 1) e' row _ hexp hrowlen hrowj (hspec.1.trans ha)
    rw [show i + 1 + n = i + (n + 1) by ring] at h1
    refine ⟨h1, h2, ?_⟩
    intro j hj
    have h3j := h3 j hj
    rw [hspec.2 j (by omega), Nat.zero_add] at h3j
    have hcell := ckw_cell i j e (prev.getD j 0) (row.getD j 0) he (hpj j hj) (hrowj j hj)
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      ((ckwF_continuous j).intervalIntegrable ((i : ℝ) / ckwN) (((i + 1 : ℕ) : ℝ) / ckwN))
      ((ckwF_continuous j).intervalIntegrable (((i + 1 : ℕ) : ℝ) / ckwN) (((i + 1 + n : ℕ) : ℝ) / ckwN))
    rw [show i + 1 + n = i + (n + 1) by ring] at hadj h3j
    rw [← hadj]
    have hsplit : ((acc.getD j 0 + ckwBd (ckwA i) (ckwA (i + 1)) e j (prev.getD j 0) (row.getD j 0) : ℕ) : ℝ) /
        (ckwN * ckwW) = ((acc.getD j 0 : ℕ) : ℝ) / (ckwN * ckwW) +
          ((ckwBd (ckwA i) (ckwA (i + 1)) e j (prev.getD j 0) (row.getD j 0) : ℕ) : ℝ) / (ckwN * ckwW) := by
      rw [Nat.cast_add, add_div]
    rw [hsplit] at h3j
    linarith

private lemma ckwAllLe_sound : ∀ (acc T : List ℕ), ckwAllLe acc T = true → ∀ j,
    acc.getD j 0 * 2 ^ 64 ≤ T.getD j 0 * (ckwN * ckwW)
  | [], T, _, j => by simp
  | a :: as, [], h, j => by
      have e : ckwAllLe (a :: as) [] = false := rfl
      rw [e] at h; exact absurd h Bool.false_ne_true
  | a :: as, t :: ts, h, j => by
      have h' : Nat.ble (Nat.mul a (Nat.pow 2 64)) (Nat.mul t (Nat.mul ckwN ckwW)) = true ∧
          ckwAllLe as ts = true := by
        simpa only [ckwAllLe, Bool.and_eq_true] using h
      cases j with
      | zero => have := h'.1; rw [Nat.ble_eq] at this; simpa using this
      | succ j =>
        simp only [List.getD_cons_succ]
        exact ckwAllLe_sound as ts h'.2 j

private lemma ckwCheck_sound {i0 n e0 e1 : ℕ} {T : List ℕ} (h : ckwCheck i0 n e0 e1 T = true)
    (he0 : Real.exp (-((ckwA i0 : ℝ) / ckwB)) ≤ (e0 : ℝ) / ckwW) :
    Real.exp (-((ckwA (i0 + n) : ℝ) / ckwB)) ≤ (e1 : ℝ) / ckwW ∧
      ∀ j < ckwJ, ∫ c in ((i0 : ℝ) / ckwN)..(((i0 + n : ℕ) : ℝ) / ckwN), ckwF j c ≤
        ((T.getD j 0 : ℕ) : ℝ) / 2 ^ 64 := by
  have hW := ckw_W_pos
  have hN := ckw_N_pos
  have hinv := ckwBlock_inv n i0 e0 (ckwRow (ckwA i0) ckwJ 0 e0) (List.replicate ckwJ 0) he0
    (ckwRow_length _ _ _ _) (ckwRow0_sound he0) List.length_replicate
  unfold ckwCheck at h
  dsimp only at h
  generalize ckwBlock n i0 e0 (ckwRow (ckwA i0) ckwJ 0 e0) (List.replicate ckwJ 0) = r at h hinv
  have h' : Nat.ble r.1 e1 = true ∧ ckwAllLe r.2.2 T = true := by
    simpa only [Bool.and_eq_true] using h
  obtain ⟨hA, _, hC⟩ := hinv
  refine ⟨?_, ?_⟩
  · have h1 : r.1 ≤ e1 := by have := h'.1; rwa [Nat.ble_eq] at this
    have h2 : (r.1 : ℝ) ≤ e1 := by exact_mod_cast h1
    exact hA.trans (div_le_div_of_nonneg_right h2 hW.le)
  · intro j hj
    have h1 := ckwAllLe_sound r.2.2 T h'.2 j
    have h2 : ((r.2.2.getD j 0 : ℕ) : ℝ) * 2 ^ 64 ≤ ((T.getD j 0 : ℕ) : ℝ) * (ckwN * ckwW) := by
      exact_mod_cast h1
    have h3 := hC j hj
    have h4 : (List.replicate ckwJ (0 : ℕ)).getD j 0 = 0 := by
      rw [List.getD_eq_getElem?_getD]; simp [hj]
    rw [h4] at h3
    simp only [Nat.cast_zero, zero_div, add_zero] at h3
    have h5 : ((r.2.2.getD j 0 : ℕ) : ℝ) / (ckwN * ckwW) ≤ ((T.getD j 0 : ℕ) : ℝ) / 2 ^ 64 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact h3.trans h5

/-! ## Assembly -/

private lemma ckwTS_succ (j m : ℕ) : ckwTS j (m + 1) = ckwTS j m + (ckwT m).getD j 0 := rfl

private lemma ckw_chain : ∀ m : ℕ,
    (∀ b < m, ckwCheck (525 * b) 525 (ckwE b) (ckwE (b + 1)) (ckwT b) = true) →
    Real.exp (-((ckwA 0 : ℝ) / ckwB)) ≤ (ckwE 0 : ℝ) / ckwW →
    Real.exp (-((ckwA (525 * m) : ℝ) / ckwB)) ≤ (ckwE m : ℝ) / ckwW ∧
      ∀ j < ckwJ, ∫ c in (0 : ℝ)..(((525 * m : ℕ) : ℝ) / ckwN), ckwF j c ≤ (ckwTS j m : ℝ) / 2 ^ 64 := by
  intro m
  induction m with
  | zero =>
    intro _ h0
    refine ⟨by simpa using h0, ?_⟩
    intro j _
    simp [show ckwTS j 0 = 0 from rfl]
  | succ m ih =>
    intro hb h0
    obtain ⟨hE, hI⟩ := ih (fun b hb' => hb b (by omega)) h0
    have hk := hb m (by omega)
    obtain ⟨hE', hI'⟩ := ckwCheck_sound hk hE
    rw [show 525 * m + 525 = 525 * (m + 1) by ring] at hE' hI'
    refine ⟨hE', ?_⟩
    intro j hj
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      ((ckwF_continuous j).intervalIntegrable 0 (((525 * m : ℕ) : ℝ) / ckwN))
      ((ckwF_continuous j).intervalIntegrable (((525 * m : ℕ) : ℝ) / ckwN)
        (((525 * (m + 1) : ℕ) : ℝ) / ckwN))
    rw [← hadj, ckwTS_succ]
    have a1 := hI j hj
    have a2 := hI' j hj
    push_cast at a1 a2 ⊢
    rw [add_div]
    linarith

private lemma ckw_start : Real.exp (-((ckwA 0 : ℝ) / ckwB)) ≤ (ckwE 0 : ℝ) / ckwW := by
  have hW := ckw_W_pos
  have h1 := ckwIter_sound 400 (ckwA 0 / 400) ckwW 0 (by rw [neg_zero, Real.exp_zero, div_self hW.ne'])
  have h2 : (ckwIter 400 (ckwA 0 / 400) ckwW) ≤ ckwE 0 := by
    have := ckw_kstart; rwa [Nat.ble_eq] at this
  have h3 : (0 : ℝ) + ((400 : ℕ) : ℝ) * (((ckwA 0 / 400 : ℕ) : ℝ) / ckwB) = (ckwA 0 : ℝ) / ckwB := by
    have hd : ckwA 0 / 400 * 400 = ckwA 0 := by decide +kernel
    have h4 : ((ckwA 0 / 400 : ℕ) : ℝ) * ((400 : ℕ) : ℝ) = (ckwA 0 : ℝ) := by rw [← Nat.cast_mul, hd]
    rw [zero_add, ← h4]; ring
  rw [h3] at h1
  exact h1.trans (div_le_div_of_nonneg_right (by exact_mod_cast h2) hW.le)

theorem ck_wup_nonneg (j : ℕ) : 0 ≤ ckWup j := by
  have hall : ckWupTab.all (fun x => decide (0 ≤ x)) = true := by decide +kernel
  unfold ckWup
  rw [List.getD_eq_getElem?_getD]
  cases h : ckWupTab[j]? with
  | none => simp
  | some x =>
    have := List.all_eq_true.1 hall x (List.mem_of_getElem? h)
    simpa using this

theorem ck_num_wup : ∀ j < 150, popWeight 141 j ≤ ((ckWup j : ℚ) : ℝ) := by
  intro j hj
  have hb : ∀ b < 8, ckwCheck (525 * b) 525 (ckwE b) (ckwE (b + 1)) (ckwT b) = true := by
    intro b hb
    interval_cases b
    exacts [ckw_k0, ckw_k1, ckw_k2, ckw_k3, ckw_k4, ckw_k5, ckw_k6, ckw_k7]
  obtain ⟨_, hI⟩ := ckw_chain 8 hb ckw_start
  have h1 := hI j hj
  have hN : (((525 * 8 : ℕ) : ℝ) / ckwN) = 1 := by unfold ckwN; norm_num
  rw [hN] at h1
  have hfin : (((ckwTS j 8 : ℕ) : ℚ) / 2 ^ 64 ≤ ckWup j) := by
    have := List.all_eq_true.1 ckw_kfin j (List.mem_range.2 hj)
    simpa using this
  have hfin' : (((ckwTS j 8 : ℕ) : ℝ) / 2 ^ 64 ≤ ((ckWup j : ℚ) : ℝ)) := by
    have := (Rat.cast_le (K := ℝ)).2 hfin
    push_cast at this
    exact this
  have hpw : popWeight 141 j = ∫ c in (0 : ℝ)..1, ckwF j c := rfl
  rw [hpw]
  exact h1.trans hfin'

end GwPaper.Cr
