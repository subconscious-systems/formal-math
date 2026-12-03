import PaperA.Basic
import PaperA.Hypotheses
import PaperA.Counterexample
import PaperA.OneCusp
import PaperA.GaussFlat
import PaperA.CuspCS
import PaperA.ProductMoment
import PaperA.Classical
import PaperA.Kdep2
import PaperA.Construction
import PaperA.FiniteCoset
import PaperA.FiniteProduct
import PaperA.ConstantSieve
import PaperA.ConstantMain
import PaperA.Mertens3
import PaperA.SelbergMajorant
import PaperA.Final

/-!
# Paper A — formal companion (root module)

"On the number of cusps of dense subsets of the primes" (draft).

This root file imports every module of the library. See `README.md` for the map from
Lean names to paper labels, and `PaperA/Final.lean` for the final form of every paper
statement, in which all interface hypotheses (`H_<Module>_...`) are discharged, Mertens' third
theorem and Selberg's majorant (proved in `Mertens3` and `SelbergMajorant`) are discharged, and
only the remaining literature hypotheses of `PaperA/Hypotheses.lean` (namespace `PaperA.Hyp`)
occur, as explicit arguments.

* `PaperA.Basic`          — shared definitions: `eC`, `T`, `distZ`, `IsCusp`, `WellSpaced`.
* `PaperA.Hypotheses`     — literature hypotheses `PaperA.Hyp.*`, shared definitions,
                             interface statements `PaperA.Interface.*`.
* `PaperA.Counterexample` — `thm:Kdep`, first version (namespace `PaperA.Kdep`).
* `PaperA.OneCusp`        — `prop:Aone`, first bullet (namespace `PaperA`).
* `PaperA.GaussFlat`      — `thm:finite` (c), finite model of `thm:construction`
                             (namespace `PaperA.GaussFlat`).
* `PaperA.CuspCS`         — claim D0 (Cauchy–Schwarz/Parseval cusp bound)
                             (namespace `PaperA.CuspCS`).
* `PaperA.ProductMoment`  — `thm:finite-product` Steps 1–2 and the reduction step of `lem:moment`
                             (namespace `PaperA.ProductMoment`).
* `PaperA.Classical`      — elementary prime estimates: Mertens 1–3, Chebyshev, Erdős–Bateman,
                             van Lint–Richert, Landau (namespace `PaperA.Classical`).
* `PaperA.Kdep2`          — `thm:Kdep` (all parts), `prop:corrected`, `prop:Aone`(ii),
                             `lem:Kdep-*`, `rem:Kdep-*` (namespace `PaperA.Kdep2`).
* `PaperA.Construction`   — `thm:construction`, `cor:s5-monotone`, `prop:s5-everyA`, §5 lemmas
                             (namespace `PaperA.Construction`).
* `PaperA.FiniteCoset`    — `thm:finite`(a),(c), `lem:s6-Phi`, `lem:s6-charsum`,
                             `prop:s6-coset`, `lem:remarks-Kone` (namespace `PaperA.FiniteCoset`).
* `PaperA.FiniteProduct`  — `thm:finite`(b), `lem:moment`, `lem:s6-mertens`, `lem:s6-local`,
                             `rem:s6-energy` (namespace `PaperA.FiniteProduct`).
* `PaperA.ConstantSieve`  — sieve weights of §4: `lem:const-Ra31`, `lem:const-eta`,
                             `lem:const-weights`, `lem:const-dyadic` (namespace
                             `PaperA.ConstantSieve`).
* `PaperA.ConstantMain`   — `lem:const-kernel`, `prop:const-explicit`, `prop:const-asymp`,
                             `thm:constant`, `cor:cuspconst`, `rem:const-farey`
                             (namespace `PaperA.ConstantMain`).
* `PaperA.Mertens3`       — Mertens' third theorem `Hyp.MertensThird`, proved
                             (namespace `PaperA.Mertens3`).
* `PaperA.SelbergMajorant` — Selberg's majorant `Hyp.SelbergMajorant` (`lem:const-majorant`),
                             proved (namespace `PaperA.SelbergMajorant`).
* `PaperA.Final`          — final statements, named after the paper labels
                             (namespace `PaperA.Final`).
-/
