# Reference plans (test and benchmark fixtures)

The `*.plan.json` files are frozen executor inputs for tests and benchmarks across the budget frontier.

The `*.cert.json` files of **b1e14, b1e18, b1e20, b1e22 and b1e25 are legacy and not valid certificates**: they were
written under an older size rule, and the stored plans do not meet the false-alarm target as stored (current
`final_size_bound` 0.14 to 7.6e3 against the target 0.0095 = 0.95 alpha). Their depths (`D_P` 29.52, 71.5, 108.05,
136.27, 139.26) are not certified results. The other certificates (b1e08, b1e09, b1e10, b1e12, b1e16, b3e10,
delta_1e13) meet the target. For certified designs use the planner (`vernier plan`, `vernier.plan_search`) or the
atlas (`vernier.atlas()`, `AtlasEntry.to_design()`).
