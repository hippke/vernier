-- SPDX-License-Identifier: GPL-3.0-or-later
import GwPaper.ChDefs

/-!
# Ch: numeric leaves for the covariance numbers of the interior bound

Values (mpmath, 50 digits; agree with U5/U7's arb values up to the sign convention
`chCaq = -E v_i³`): `chCa 0 0 = 5.36341265`, `chCa 1 1 = 0.54593326`, `chCa 2 2 = 5.36298131`,
`chCaq 0 0 = 1.93081513`, `chCaq 1 1 = -3.659e-5`, `chCaq 2 2 = -1.93077690`, `κ = -2.03176801`,
`chK1 = -11.03176801`, `chK2 = 33.08329135`.

## Proof plan
All quantities are finite sums of products of the rationals `chRot`, `chKapR` and square roots
`√((2a+3)(2b+3)(2j+3))`. Products of two such roots with the same `j` combine to `(2j+3)√((2a+3)(2b+3)(2a'+3)(2b'+3))`
(`Real.sqrt_mul_self`, `Real.sqrt_mul`), leaving the radicals `√3, √5, √7, √15, √21, √35, √105` (and their
squares). Strategy: `simp only [chCa, chCaq, chAlpha, chKap, chKapR, Fin.sum_univ_succ, Matrix.cons_val_*]`, collect
each quantity as `q₀ + Σ q_ρ √ρ` with rational `q` (`ring_nf`), then bound each radical by rational enclosures with
10 correct digits (`Real.lt_sqrt`, `Real.sqrt_lt'`, `norm_num`) and finish with `linarith`/`norm_num`.
(The Nv toolkit's interval square roots may be used.)
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace GwPaper.Cr

private def cB (i : Fin 3) (j : Fin 6) : ℝ :=
  -(∑ a : Fin 3, ∑ b : Fin 3, chRot a i * chRot b i * Real.sqrt (2 * (a : ℝ) + 3) * Real.sqrt (2 * (b : ℝ) + 3) * (chKapR a b j : ℝ))

private lemma cAlpha_eq (i : Fin 3) (j : Fin 6) : chAlpha i j = Real.sqrt (2 * (j : ℝ) + 3) * cB i j := by
  have h : ∀ a b : Fin 3, chRot a i * chRot b i * chKap a b j = Real.sqrt (2 * (j : ℝ) + 3) *
      (chRot a i * chRot b i * Real.sqrt (2 * (a : ℝ) + 3) * Real.sqrt (2 * (b : ℝ) + 3) * (chKapR a b j : ℝ)) := by
    intro a b
    have ha : (0:ℝ) ≤ 2 * (a : ℝ) + 3 := by positivity
    have hb : (0:ℝ) ≤ 2 * (b : ℝ) + 3 := by positivity
    unfold chKap
    rw [Real.sqrt_mul (mul_nonneg ha hb), Real.sqrt_mul ha]
    ring
  unfold chAlpha cB
  simp_rw [h, ← Finset.mul_sum]
  ring

private lemma cCa_eq (i k : Fin 3) : chCa i k = ∑ j : Fin 6, (2 * (j : ℝ) + 3) * cB i j * cB k j := by
  unfold chCa
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cAlpha_eq, cAlpha_eq]
  have : (0:ℝ) ≤ 2 * (j : ℝ) + 3 := by positivity
  calc _ = (Real.sqrt (2 * (j:ℝ) + 3) * Real.sqrt (2 * (j:ℝ) + 3)) * cB i j * cB k j := by ring
    _ = _ := by rw [Real.mul_self_sqrt this]

private lemma cCaq_eq (i k : Fin 3) : chCaq i k =
    ∑ a : Fin 3, Real.sqrt (2 * (a : ℝ) + 3) * cB i (chI3 a) * chRot a k := by
  unfold chCaq
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cAlpha_eq]
  have : ((chI3 a : Fin 6) : ℝ) = (a : ℝ) := by simp [chI3]
  rw [this]

private lemma hx : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma hy : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private lemma hz : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
private lemma h105 : Real.sqrt 105 ^ 2 = 105 := Real.sq_sqrt (by norm_num)
private lemma cs21 : Real.sqrt 21 = Real.sqrt 3 * Real.sqrt 7 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num
private lemma cs105 : Real.sqrt 105 = Real.sqrt 3 * Real.sqrt 5 * Real.sqrt 7 := by
  rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]; norm_num
private lemma h5105 : Real.sqrt 5 * Real.sqrt 105 = 5 * Real.sqrt 21 := by
  rw [← Real.sqrt_mul (by norm_num)]
  rw [show (5:ℝ) * 105 = 5 ^ 2 * 21 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private lemma cCa00 : chCa 0 0 = ((268052904907219297613056201246444:ℝ)/90635776082481475771154840302055) + ((8052931048505893994216818667808:ℝ)/15338362106266095899733896051117) * Real.sqrt 21 := by
  rw [cCa_eq, cs21]
  simp [Fin.sum_univ_succ, cB, chKapR, chRot]
  norm_num
  linear_combination (((4613621290335957476566981476:ℝ)/995997539367928305177525717605)*(Real.sqrt 3)^2 + ((18122776117088018223656959776:ℝ)/1394396555115099627248536004647)*(Real.sqrt 3)*(Real.sqrt 7) + ((78809786591766364996875000000:ℝ)/1394396555115099627248536004647)*(Real.sqrt 5)^2 + ((29661715595482163220554850240:ℝ)/1394396555115099627248536004647)*(Real.sqrt 7)^2 + ((13840863871007872429700944428:ℝ)/995997539367928305177525717605)*1) * hx + (((119066499657120891375000000000:ℝ)/1394396555115099627248536004647)*(Real.sqrt 3)*(Real.sqrt 7) + ((15931682817382812500000000000:ℝ)/1394396555115099627248536004647)*(Real.sqrt 5)^2 + ((541325675701195031250000000000:ℝ)/15338362106266095899733896051117)*(Real.sqrt 7)^2 + ((316087773862213157490625000000:ℝ)/1394396555115099627248536004647)*1) * hy + (((129460279357191481030162713600:ℝ)/15338362106266095899733896051117)*(Real.sqrt 3)*(Real.sqrt 7) + ((2860499323742291941653166464000:ℝ)/1395790951670214726875784540651647)*(Real.sqrt 7)^2 + ((4615594930434710635865563383360:ℝ)/18127155216496295154230968060411)*1) * hz

private lemma cCa01 : chCa 0 1 = ((-5855184687508484058843962521304:ℝ)/598196122144377740089621945993563) + ((-28748370045538643286056418480:ℝ)/199199507873585661035505143521) * Real.sqrt 21 := by
  rw [cCa_eq, cs21]
  simp [Fin.sum_univ_succ, cB, chKapR, chRot]
  norm_num
  linear_combination (((2196448412310083524870152000:ℝ)/199199507873585661035505143521)*(Real.sqrt 3)^2 + ((3449010797115047292539545200:ℝ)/1394396555115099627248536004647)*(Real.sqrt 3)*(Real.sqrt 7) + ((72229287048835042991228924928:ℝ)/6971982775575498136242680023235)*(Real.sqrt 5)^2 + ((-41607550872023837234008475160:ℝ)/1394396555115099627248536004647)*(Real.sqrt 7)^2 + ((6589345236930250574610456000:ℝ)/199199507873585661035505143521)*1) * hx + (((-39682781865415484096190842112:ℝ)/1394396555115099627248536004647)*(Real.sqrt 3)*(Real.sqrt 7) + ((348099943680000000000:ℝ)/1394396555115099627248536004647)*(Real.sqrt 5)^2 + ((254387059264208096185430010560:ℝ)/46015086318798287699201688153351)*(Real.sqrt 7)^2 + ((216687869849003720973686774784:ℝ)/6971982775575498136242680023235)*1) * hy + (((-1881673340434032057008479200:ℝ)/1394396555115099627248536004647)*(Real.sqrt 3)*(Real.sqrt 7) + ((4805648654695826575885262424000:ℝ)/1395790951670214726875784540651647)*(Real.sqrt 7)^2 + ((-22596813156033672540460169572520:ℝ)/598196122144377740089621945993563)*1) * hz

private lemma cCa02 : chCa 0 2 = ((-485151402539330482455320327989844:ℝ)/996993536907296233482703243322605) + ((-679065588448170252367675995408:ℝ)/15338362106266095899733896051117) * Real.sqrt 21 := by
  rw [cCa_eq, cs21]
  simp [Fin.sum_univ_succ, cB, chKapR, chRot]
  norm_num
  linear_combination (((922897405545088574386509120:ℝ)/199199507873585661035505143521)*(Real.sqrt 3)^2 + ((2588910623851483177711266816:ℝ)/199199507873585661035505143521)*(Real.sqrt 3)*(Real.sqrt 7) + ((-163719193420924854781106838220:ℝ)/4183189665345298881745608013941)*(Real.sqrt 5)^2 + ((148274174603257853595356029952:ℝ)/6971982775575498136242680023235)*(Real.sqrt 7)^2 + ((2768692216635265723159527360:ℝ)/199199507873585661035505143521)*1) * hx + (((-39689556510541959518633785200:ℝ)/1394396555115099627248536004647)*(Real.sqrt 3)*(Real.sqrt 7) + ((2276565713523834468750000000:ℝ)/199199507873585661035505143521)*(Real.sqrt 5)^2 + ((-48452250336134399742595944000:ℝ)/2191194586609442271390556578731)*(Real.sqrt 7)^2 + ((-84039393447590648374856838220:ℝ)/1394396555115099627248536004647)*1) * hy + (((18486156439223365451140399104:ℝ)/2191194586609442271390556578731)*(Real.sqrt 3)*(Real.sqrt 7) + ((2858635876353844348729680445440:ℝ)/1395790951670214726875784540651647)*(Real.sqrt 7)^2 + ((-4618009889734131211192804789056:ℝ)/142427648129613747640386177617515)*1) * hz

private lemma cCa11 : chCa 1 1 = ((459831231798323903524717742102724:ℝ)/199398707381459246696540648664521) + ((-5891427215835570047107861704000:ℝ)/15338362106266095899733896051117) * Real.sqrt 21 := by
  rw [cCa_eq, cs21]
  simp [Fin.sum_univ_succ, cB, chKapR, chRot]
  norm_num
  linear_combination (((5228415299327896973520000000:ℝ)/199199507873585661035505143521)*(Real.sqrt 3)^2 + ((-86268731576311637092296000000:ℝ)/1394396555115099627248536004647)*(Real.sqrt 3)*(Real.sqrt 7) + ((4098939633167228928000:ℝ)/1394396555115099627248536004647)*(Real.sqrt 5)^2 + ((118619339731588165983053400000:ℝ)/1394396555115099627248536004647)*(Real.sqrt 7)^2 + ((15685245897983690920560000000:ℝ)/199199507873585661035505143521)*1) * hx + (((-5202493014936239308800:ℝ)/1394396555115099627248536004647)*(Real.sqrt 3)*(Real.sqrt 7) + ((190145592557568:ℝ)/34859913877877490681213400116175)*(Real.sqrt 5)^2 + ((19870605204417004032000:ℝ)/15338362106266095899733896051117)*(Real.sqrt 7)^2 + ((61484094687654026477568:ℝ)/6971982775575498136242680023235)*1) * hy + (((-434936969668595743081275960000:ℝ)/15338362106266095899733896051117)*(Real.sqrt 3)*(Real.sqrt 7) + ((8073506188481244128414868721500:ℝ)/1395790951670214726875784540651647)*(Real.sqrt 7)^2 + ((58961204224921905622250039401500:ℝ)/199398707381459246696540648664521)*1) * hz

private lemma cCa12 : chCa 1 2 = ((-5738091306620792656542165816652:ℝ)/598196122144377740089621945993563) + ((-2214233127248680037864041997040:ℝ)/15338362106266095899733896051117) * Real.sqrt 21 := by
  rw [cCa_eq, cs21]
  simp [Fin.sum_univ_succ, cB, chKapR, chRot]
  norm_num
  linear_combination (((2196860571738642561411200000:ℝ)/199199507873585661035505143521)*(Real.sqrt 3)^2 + ((491515235939374786780320000:ℝ)/199199507873585661035505143521)*(Real.sqrt 3)*(Real.sqrt 7) + ((14419311921667685182847271360:ℝ)/1394396555115099627248536004647)*(Real.sqrt 5)^2 + ((-374386890619808647698103664000:ℝ)/12549568996035896645236824041823)*(Real.sqrt 7)^2 + ((6590581715215927684233600000:ℝ)/199199507873585661035505143521)*1) * hx + (((-39696327059712467259864063888:ℝ)/1394396555115099627248536004647)*(Real.sqrt 3)*(Real.sqrt 7) + ((49741914005268258816:ℝ)/199199507873585661035505143521)*(Real.sqrt 5)^2 + ((60705117943649699903547981228:ℝ)/10955972933047211356952782893655)*(Real.sqrt 7)^2 + ((43257937505970045732930872640:ℝ)/1394396555115099627248536004647)*1) * hy + (((-2948472621765100292199436800:ℝ)/2191194586609442271390556578731)*(Real.sqrt 3)*(Real.sqrt 7) + ((4802518056705097455675342167040:ℝ)/1395790951670214726875784540651647)*(Real.sqrt 7)^2 + ((-3222467712842996597162028367948:ℝ)/85456588877768248584231706570509)*1) * hz

private lemma cCa22 : chCa 2 2 = ((421189598500052011346059010159912:ℝ)/142427648129613747640386177617515) + ((8052342585736327699407167467008:ℝ)/15338362106266095899733896051117) * Real.sqrt 21 := by
  rw [cCa_eq, cs21]
  simp [Fin.sum_univ_succ, cB, chKapR, chRot]
  norm_num
  linear_combination (((8307635269624068716882048000:ℝ)/1792795570862270949319546291689)*(Real.sqrt 3)^2 + ((18121971827921512780677734400:ℝ)/1394396555115099627248536004647)*(Real.sqrt 3)*(Real.sqrt 7) + ((11263676732326695716197704000:ℝ)/199199507873585661035505143521)*(Real.sqrt 5)^2 + ((29647955068462138349580042240:ℝ)/1394396555115099627248536004647)*(Real.sqrt 7)^2 + ((8307635269624068716882048000:ℝ)/597598523620756983106515430563)*1) * hx + (((17010119488101706472945241600:ℝ)/199199507873585661035505143521)*(Real.sqrt 3)*(Real.sqrt 7) + ((2277176902892032204183188600:ℝ)/199199507873585661035505143521)*(Real.sqrt 5)^2 + ((77302609825301419725000576000:ℝ)/2191194586609442271390556578731)*(Real.sqrt 7)^2 + ((45176914711440248169509055000:ℝ)/199199507873585661035505143521)*1) * hy + (((129345930356537255080126316544:ℝ)/15338362106266095899733896051117)*(Real.sqrt 3)*(Real.sqrt 7) + ((14283868214459898373267973210112:ℝ)/6978954758351073634378922703258235)*(Real.sqrt 7)^2 + ((253742169188871915007493474214912:ℝ)/996993536907296233482703243322605)*1) * hz

private lemma cCaq00 : chCaq 0 0 = ((29597079967069682275000:ℝ)/66003085127154454239359) * Real.sqrt 5 + ((5978234292407743500000:ℝ)/66003085127154454239359) * Real.sqrt 105 := by
  rw [cCaq_eq, cs105]
  simp [Fin.sum_univ_succ, cB, chKapR, chRot, chI3]
  norm_num
  linear_combination (((608765651175536775000:ℝ)/9429012161022064891337)*(Real.sqrt 5)) * hx + (((1333195214843750000000:ℝ)/66003085127154454239359)*(Real.sqrt 5)) * hy + (((1449575031166380000000:ℝ)/66003085127154454239359)*(Real.sqrt 5)) * hz

private lemma cCaq01 : chCaq 0 1 = ((21916883363562176099968:ℝ)/330015425635772271196795) * Real.sqrt 5 + ((491911643153977128504:ℝ)/66003085127154454239359) * Real.sqrt 105 := by
  rw [cCaq_eq, cs105]
  simp [Fin.sum_univ_succ, cB, chKapR, chRot, chI3]
  norm_num
  linear_combination (((3130936240460363140608:ℝ)/47145060805110324456685)*(Real.sqrt 5)) * hx + (((197067450000000000:ℝ)/66003085127154454239359)*(Real.sqrt 5)) * hy + (((-1252505839210155710080:ℝ)/66003085127154454239359)*(Real.sqrt 5)) * hz

private lemma cCaq02 : chCaq 0 2 = ((139200048008121618822:ℝ)/9429012161022064891337) * Real.sqrt 5 + ((284573580124868173080:ℝ)/9429012161022064891337) * Real.sqrt 105 := by
  rw [cCaq_eq, cs105]
  simp [Fin.sum_univ_succ, cB, chKapR, chRot, chI3]
  norm_num
  linear_combination (((202932722469373816674:ℝ)/9429012161022064891337)*(Real.sqrt 5)) * hx + (((-190482023460937500000:ℝ)/9429012161022064891337)*(Real.sqrt 5)) * hy + (((482811997904687668800:ℝ)/66003085127154454239359)*(Real.sqrt 5)) * hz

private lemma cCaq10 : chCaq 1 0 = ((47480140150507261456720:ℝ)/198009255381463362718077) * Real.sqrt 5 + ((-3984954573324271807584:ℝ)/66003085127154454239359) * Real.sqrt 105 := by
  rw [cCaq_eq, cs105]
  simp [Fin.sum_univ_succ, cB, chKapR, chRot, chI3]
  norm_num
  linear_combination (((483126837836883400320:ℝ)/9429012161022064891337)*(Real.sqrt 5)) * hx + (((29129702400000:ℝ)/66003085127154454239359)*(Real.sqrt 5)) * hy + (((2434735561405438748080:ℝ)/198009255381463362718077)*(Real.sqrt 5)) * hz

private lemma cCaq11 : chCaq 1 1 = ((7018032399903106944:ℝ)/66003085127154454239359) * Real.sqrt 5 + ((-1767151159964755200:ℝ)/66003085127154454239359) * Real.sqrt 105 := by
  rw [cCaq_eq, cs105]
  simp [Fin.sum_univ_succ, cB, chKapR, chRot, chI3]
  norm_num
  linear_combination (((214200440696448000:ℝ)/9429012161022064891337)*(Real.sqrt 5)) * hx + (((21529165824:ℝ)/330015425635772271196795)*(Real.sqrt 5)) * hy + (((359974731964076160:ℝ)/66003085127154454239359)*(Real.sqrt 5)) * hz

private lemma cCaq12 : chCaq 1 2 = ((-2261077401041451538716:ℝ)/9429012161022064891337) * Real.sqrt 5 + ((569376374447005517160:ℝ)/9429012161022064891337) * Real.sqrt 105 := by
  rw [cCaq_eq, cs105]
  simp [Fin.sum_univ_succ, cB, chKapR, chRot, chI3]
  norm_num
  linear_combination (((-483006552889263448800:ℝ)/9429012161022064891337)*(Real.sqrt 5)) * hx + (((-4161944623104:ℝ)/9429012161022064891337)*(Real.sqrt 5)) * hy + (((-812057721563938076796:ℝ)/66003085127154454239359)*(Real.sqrt 5)) * hz

private lemma cCaq20 : chCaq 2 0 = ((-139712427218689025320:ℝ)/9429012161022064891337) * Real.sqrt 5 + ((-1993279719083471692416:ℝ)/66003085127154454239359) * Real.sqrt 105 := by
  rw [cCaq_eq, cs105]
  simp [Fin.sum_univ_succ, cB, chKapR, chRot, chI3]
  norm_num
  linear_combination (((-608929085434783750960:ℝ)/28287036483066194674011)*(Real.sqrt 5)) * hx + (((190507591089860625000:ℝ)/9429012161022064891337)*(Real.sqrt 5)) * hy + (((-483321297233208399360:ℝ)/66003085127154454239359)*(Real.sqrt 5)) * hz

private lemma cCaq21 : chCaq 2 1 = ((-3131303505901856909184:ℝ)/47145060805110324456685) * Real.sqrt 5 + ((-490144491994012373304:ℝ)/66003085127154454239359) * Real.sqrt 105 := by
  rw [cCaq_eq, cs105]
  simp [Fin.sum_univ_succ, cB, chKapR, chRot, chI3]
  norm_num
  linear_combination (((-626270052595774303040:ℝ)/9429012161022064891337)*(Real.sqrt 5)) * hx + (((28160050954069440:ℝ)/9429012161022064891337)*(Real.sqrt 5)) * hy + (((6262043281760905900416:ℝ)/330015425635772271196795)*(Real.sqrt 5)) * hz

private lemma cCaq22 : chCaq 2 2 = ((-4228375809858419001006:ℝ)/9429012161022064891337) * Real.sqrt 5 + ((-853949954571873690240:ℝ)/9429012161022064891337) * Real.sqrt 105 := by
  rw [cCaq_eq, cs105]
  simp [Fin.sum_univ_succ, cB, chKapR, chRot, chI3]
  norm_num
  linear_combination (((-608961612384955216800:ℝ)/9429012161022064891337)*(Real.sqrt 5)) * hx + (((-190533162150622812150:ℝ)/9429012161022064891337)*(Real.sqrt 5)) * hy + (((-206975023135777041408:ℝ)/9429012161022064891337)*(Real.sqrt 5)) * hz

private lemma cK2 : chK2 = ((1063328262718427904376444351540692971893914680687:ℝ)/38140789972729153786574749661957853141970807101) + ((54421502945686076792263398443206789944804409680:ℝ)/47920479709326372706209300857331661639912039691) * Real.sqrt 21 := by
  unfold chK2 chKappa
  rw [cCa01, cCa02, cCa12, cCaq02, cCaq12, cCaq01, cCaq21, cCaq10, cCaq20]
  linear_combination (((1073927950457932320124559605977411107173536272:ℝ)/46675791924668544843710357977920449649264973725)) * hy + (((-31282931084933491646654900092378151339225856:ℝ)/4356407246302397518746300077939241967264730881)) * h105 + (((595998734654108657051097964102052247010158048:ℝ)/21782036231511987593731500389696209836323654405)) * h5105
private lemma cK1 : chK1 = ((-9477415361361878711658626398456549:ℝ)/996993536907296233482703243322605) + ((-5106923209203325823258062215408:ℝ)/15338362106266095899733896051117) * Real.sqrt 21 := by
  unfold chK1 chKappa; rw [cCa01, cCa02, cCa12]; ring

private lemma b5 : (2236067977499:ℝ) / 10 ^ 12 ≤ Real.sqrt 5 ∧ Real.sqrt 5 ≤ (2236067977500:ℝ) / 10 ^ 12 :=
  ⟨((Real.lt_sqrt (by positivity)).2 (by norm_num)).le, ((Real.sqrt_lt' (by positivity)).2 (by norm_num)).le⟩
private lemma b21 : (4582575694955:ℝ) / 10 ^ 12 ≤ Real.sqrt 21 ∧ Real.sqrt 21 ≤ (4582575694956:ℝ) / 10 ^ 12 :=
  ⟨((Real.lt_sqrt (by positivity)).2 (by norm_num)).le, ((Real.sqrt_lt' (by positivity)).2 (by norm_num)).le⟩
private lemma b105 : (10246950765959:ℝ) / 10 ^ 12 ≤ Real.sqrt 105 ∧ Real.sqrt 105 ≤ (10246950765960:ℝ) / 10 ^ 12 :=
  ⟨((Real.lt_sqrt (by positivity)).2 (by norm_num)).le, ((Real.sqrt_lt' (by positivity)).2 (by norm_num)).le⟩

theorem ch_num_K1 : -(110318 : ℝ) / 10000 ≤ chK1 ∧ chK1 ≤ -(110317 : ℝ) / 10000 := by
  rw [cK1]
  obtain ⟨l, u⟩ := b21
  constructor <;> linarith

theorem ch_num_K2 : 0 ≤ chK2 ∧ chK2 ≤ (330834 : ℝ) / 10000 := by
  rw [cK2]
  obtain ⟨l, u⟩ := b21
  constructor <;> linarith

theorem ch_num_enclose :
    |chCa 0 0 - 5363413 / 10 ^ 6| ≤ 1 / 10 ^ 6 ∧ |chCa 1 1 - 545933 / 10 ^ 6| ≤ 1 / 10 ^ 6 ∧
      |chCa 2 2 - 5362981 / 10 ^ 6| ≤ 1 / 10 ^ 6 ∧ |chCaq 0 0 - 1930815 / 10 ^ 6| ≤ 1 / 10 ^ 6 ∧
      |chCaq 1 1| ≤ 1 / 10 ^ 4 ∧ |chCaq 2 2 + 1930777 / 10 ^ 6| ≤ 1 / 10 ^ 6 := by
  obtain ⟨l21, u21⟩ := b21
  obtain ⟨l5, u5⟩ := b5
  obtain ⟨l105, u105⟩ := b105
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cCa00, abs_le]; constructor <;> linarith
  · rw [cCa11, abs_le]; constructor <;> linarith
  · rw [cCa22, abs_le]; constructor <;> linarith
  · rw [cCaq00, abs_le]; constructor <;> linarith
  · rw [cCaq11, abs_le]; constructor <;> linarith
  · rw [cCaq22, abs_le]; constructor <;> linarith

theorem ch_num_var (i : Fin 3) : chCa i i ≤ (53635 : ℝ) / 10000 := by
  obtain ⟨h0, h1, h2, -⟩ := ch_num_enclose
  fin_cases i
  · have := (abs_le.1 h0).2; simp only [Fin.zero_eta]; linarith
  · have := (abs_le.1 h1).2; simpa using (by linarith : chCa 1 1 ≤ (53635 : ℝ) / 10000)
  · have := (abs_le.1 h2).2; simpa using (by linarith : chCa 2 2 ≤ (53635 : ℝ) / 10000)

theorem ch_num_sp (i : Fin 3) : chCaq i i ^ 2 < chCa i i := by
  obtain ⟨h0, h1, h2, g0, g1, g2⟩ := ch_num_enclose
  rw [abs_le] at h0 h1 h2 g0 g1 g2
  fin_cases i
  · show chCaq 0 0 ^ 2 < chCa 0 0
    nlinarith [g0.1, g0.2, h0.1]
  · show chCaq 1 1 ^ 2 < chCa 1 1
    nlinarith [g1.1, g1.2, h1.1]
  · show chCaq 2 2 ^ 2 < chCa 2 2
    nlinarith [g2.1, g2.2, h2.1]

end GwPaper.Cr
