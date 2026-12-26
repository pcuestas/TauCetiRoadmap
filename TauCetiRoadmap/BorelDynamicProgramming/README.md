# Roadmap: Borel-space discrete-time stochastic dynamic programming

**Summary.** This roadmap develops the measure-theoretic theory of discrete-time stochastic optimal
control and dynamic programming on Polish and standard Borel state and control spaces. A Borel
control model specifies Polish state and control spaces, an analytic control-constraint set with
nonempty vertical sections, a Borel stochastic transition kernel, a lower semianalytic one-stage
extended-real cost, and a nonnegative discount factor. Under upper addition in which positive
infinity dominates negative infinity, admissible history-dependent, semi-Markov, Markov, and
stationary universally measurable policies induce trajectory probability laws via the universally
measurable Ionescu–Tulcea theorem and define extended expected costs over finite and infinite
horizons.

Over a finite horizon with lower semianalytic terminal cost and one-sided integrability ensuring
Fubini factorization, the Bellman optimality operator preserves lower semianalyticity and its
iterates equal the optimal finite-horizon cost over all universally measurable policies and over
deterministic Markov policies. Randomized Markov policies are uniformly near-optimal and attain
negative infinity wherever the optimal cost does; deterministic semi-Markov policies achieve
uniform near-optimality with any Borel fallback on the negative-infinity locus; deterministic
Markov policies are uniformly near-optimal whenever values avoid negative infinity and near-optimal
in expectation for any initial state law; and everywhere attainment gives exact universally
measurable Markov optimal policies. Under weak transition continuity and lower semicontinuous costs
bounded below on the constraint set, control-space compactness or inf-compactness with one-stage
finite feasibility yields lower semicontinuous value functions and exact Borel deterministic Markov
optimal policies; dually, upper semicontinuous bounded-above costs on open constraints yield upper
semicontinuous values and Borel near-optimal Markov policies. On countable discrete state spaces
with finite actions and bounded rewards, both finite-horizon and discounted models match the
discrete Markov decision process formalism up to sign reversal.

Over an infinite horizon, the roadmap treats the positive model (nonnegative costs, arbitrary
nonnegative discount), the negative model (nonpositive costs, arbitrary nonnegative discount), and
the bounded or weighted-norm discounted model. Strategic-measure analyticity in the positive model,
unconditional downward value iteration in the negative model, and Banach contraction on weighted
lower semianalytic functions in the weighted discounted model establish lower semianalyticity of the
optimal cost, deterministic Markov sufficiency, Bellman's optimality equation, extremal or unique
fixed-point characterizations, and the dual stationary optimality criteria separating the three
regimes. Universally measurable near-optimal policies are built as deterministic Markov policies in
the positive model, deterministic stationary policies in discounted positive and weighted
discounted models, and randomized or fallback-controlled deterministic semi-Markov policies (plus
initial-law-averaged deterministic Markov policies) in the negative model. Sublevel compactness or
lower semicontinuous inf-compactness gives upward positive value-iteration convergence and exact
universally measurable or Borel stationary optimal policies, whereas a countable-state
counterexample exhibits strict undershoot without compactness. Finally, Suslin's closed subset of
the Baire plane with non-Borel analytic projection produces Blackwell's bounded, lower
semicontinuous, weakly continuous model whose optimal cost is non-Borel and which admits an exact
universally measurable stationary optimal policy yet no Borel near-optimal policy, together with
Blackwell's constant-value uniformization equivalence.

This roadmap builds directly on
[PolishProbabilityMeasuresAndSemianalyticSelection](../PolishProbabilityMeasuresAndSemianalyticSelection/README.md)
for Polish probability measures, disintegration, extended-real integration, universally measurable
kernels and trajectory laws, lower semianalytic preservation, and measurable selection. It verifies
specialization against [MarkovDecisionProcesses](../MarkovDecisionProcesses/README.md) and
complements [OptimalControlAndHamiltonJacobi](../OptimalControlAndHamiltonJacobi/README.md),
[OptimalStopping](../OptimalStopping/README.md), and
[LinearQuadraticControl](../LinearQuadraticControl/README.md).

Layer 1 builds Borel control models, cost extension, one-step operators, the policy hierarchy,
trajectory laws, extended cost functionals, and Borel almost-everywhere realization; Layer 2 proves
finite-horizon Bellman recursion, universally measurable and semicontinuous Borel policy theorems,
and the discrete MDP bridge; Layer 3 develops infinite-horizon positive, negative, and bounded or
weighted discounted models; Layer 4 proves infinite-horizon near-optimal policy existence,
inf-compact value iteration, Borel stationary optimality, and the positive value-iteration
counterexample; and Layer 5 proves Suslin's non-Borel projection and Blackwell's pathology and
uniformization equivalence.

## Conventions

- **State and control spaces.** State space `S` and control space `C` are Polish Borel spaces:
  `[TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]` and similarly for `C`.
  Total measurable selection theorems take `[Nonempty C]`, matching
  `PolishProbabilityMeasuresAndSemianalyticSelection §4.1`.
- **Extended-real arithmetic and minimization.** Following Bertsekas–Shreve (Chs. 8–9), all control
  problems minimize expected discounted cost in `EReal`, using upper addition
  `erealUpperAdd a b = -((-a) + (-b))` (`⊤ +^u ⊥ = ⊥ +^u ⊤ = ⊤`) and `erealIntegral`
  (`∞ − ∞ = +∞`) from `PolishProbabilityMeasuresAndSemianalyticSelection §1.3`. The discount factor
  is `discount : ℝ≥0`, allowing `α ≥ 0` in finite horizon and Models `(P)` and `(N)` (with `α < 1`
  or `α · β < 1` in Model `(D)`).
- **Universal measurability and admissibility.** The universal σ-algebra
  `universallyMeasurableSpace`, analytic σ-algebra `analyticSigmaAlgebra`, canonical extension
  `universalExtension`, universally measurable kernels `UMKernel` with `UMKernel.eval` and
  `UMKernel.umCompProd`, and trajectory laws `umTrajMeasure` are imported from
  `PolishProbabilityMeasuresAndSemianalyticSelection §§2.1–2.3`. Admissibility of a decision kernel
  `κ` at `x` is stated by `∀ᵐ u ∂(UMKernel.eval κ x), (x, u) ∈ M.constraint`.
- **Policy hierarchy.** Policies form the nested hierarchy
  `UMStationaryPolicy M ↪ UMMarkovPolicy M ↪ UMSemiMarkovPolicy M ↪ UMPolicy M`, with deterministic
  constructors `.ofDet` and Borel measurability predicate `UMPolicy.IsBorel`.
- **Discrete MDP sign convention.** In `MarkovDecisionProcesses`, `TauCeti.MDP` maximizes bounded
  real rewards; the verification bridge negates rewards (`cost (s, a) = -reward s a`) and terminal
  values to convert maximization into minimization.
- **Namespace.** All target signatures in `Suggested.lean` live in
  `TauCetiRoadmap.BorelDynamicProgramming`.

## Layer 1: Borel stochastic control models, universally measurable policies, and trajectory laws

### 1.1 Borel stochastic control models and one-step DP operators

This section packages the Borel stochastic control model on Polish Borel spaces, connects
domain-restricted costs on `Γ` to ambient `S × C`, and establishes the algebraic, order, and
measurability closure properties of the one-step Bellman optimality and evaluation operators.

**Definitions.**

- `extendCost`: extends a domain-restricted one-stage cost `g₀ : Γ → EReal` to `S × C` by
  assigning `⊤` outside `Γ` (Bertsekas–Shreve, §8.1, pp. 187–188).
- `BorelControlModel`: structure on Polish Borel `S, C` bundling analytic `constraint : Set (S × C)`
  (`analyticSet_constraint`), nonempty vertical sections `nonempty_section`, Borel Markov kernel
  `trans : Kernel (S × C) S` (`isMarkovKernel_trans`), lower semianalytic `cost : S × C → EReal`
  (`isLowerSemianalytic_cost`), and `discount : ℝ≥0` (Bertsekas–Shreve, §8.1 and §9.1).
- `bellmanArg`: one-step objective
  `erealUpperAdd (M.cost p) (((M.discount : ℝ) : EReal) * erealIntegral (M.trans p) J)`.
- `bellmanOp`: one-step Bellman optimality operator
  `bellmanInf M.constraint M.trans M.cost M.discount J x` (Bertsekas–Shreve, §8.2 and §9.4).
- `evalOp`: one-step policy evaluation operator
  `erealIntegral (UMKernel.eval μ x) (fun u ↦ M.bellmanArg J (x, u))` for `μ : UMKernel S C`.
- `detEvalOp`: deterministic evaluation `M.bellmanArg J (x, f x)`.

**Targets.**

1. **Domain extension and lower-semianalyticity preservation** (Bertsekas–Shreve, §§8.1–8.2):
   - `isLowerSemianalytic_extendCost_iff`: `extendCost Γ g₀` is lower semianalytic on `S × C` iff
     `g₀` is lower semianalytic in the subspace topology on `Γ`;
   - `bellmanOp_eq_partialInf_bellmanArg` identifies `M.bellmanOp J` with
     `partialInf M.constraint (M.bellmanArg J)`, and `evalOp_deterministic_eq_detEvalOp` reduces
     `M.evalOp` on a deterministic universally measurable kernel to `M.detEvalOp`;
   - for `IsLowerSemianalytic J`, both `M.bellmanArg J` and `M.bellmanOp J` are lower semianalytic
     (`isLowerSemianalytic_bellmanArg`, `isLowerSemianalytic_bellmanOp`).
2. **Order, universal measurability, and constant-shift equivariance**:
   - `M.bellmanOp` and `M.evalOp μ` are monotone (`bellmanOp_mono`, `evalOp_mono`);
   - for Markov `μ : UMKernel S C` and `UniversallyMeasurable J`, `M.evalOp μ J` is universally
     measurable (`universallyMeasurable_evalOp`);
   - for admissible Markov `μ : UMKernel S C`, `M.bellmanOp J ≤ M.evalOp μ J`
     (`bellmanOp_le_evalOp`);
   - for `UniversallyMeasurable J` and `c : ℝ`,
     `M.bellmanOp (fun y ↦ J y + (c : EReal)) x = M.bellmanOp J x + ((M.discount : ℝ) * c : EReal)`
     (`bellmanOp_add_const`).

**Proof route.**

- `isLowerSemianalytic_extendCost_iff` observes that for every `c : ℝ`,
  `{p : S × C | extendCost Γ g₀ p < (c : EReal)} ⊆ Γ`, so continuous surjections from `ℕ → ℕ`
  transfer between `S × C` and `Γ` via `Subtype.val` and `Continuous.codRestrict`.
- `isLowerSemianalytic_bellmanArg` chains `IsLowerSemianalytic.erealIntegral_kernel`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §3.3`),
  `IsLowerSemianalytic.const_mul_of_nonneg`, and `isLowerSemianalytic_erealUpperAdd`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §3.1`); `isLowerSemianalytic_bellmanOp`
  applies `isLowerSemianalytic_partialInf` (`PolishProbabilityMeasuresAndSemianalyticSelection §3.2`).
- `universallyMeasurable_evalOp` applies `lintegral_universalCompProd`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §2.2`) to the positive and negative parts of
  `M.bellmanArg J`; `bellmanOp_le_evalOp` integrates the `μ x`-a.e. pointwise inequality
  `M.bellmanOp J x ≤ M.bellmanArg J (x, u)`; `bellmanOp_add_const` uses `erealIntegral_upperAdd`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §1.3`) on the constant `c` (handling
  `⊤ + d = ⊤` and `⊥ + d = ⊥`).

*Needs:* PolishProbabilityMeasuresAndSemianalyticSelection §§1.3, 2.1, 2.2, 3.1, 3.2, 3.3, 4.1;
Mathlib ProbabilityTheory.Kernel, ProbabilityTheory.IsMarkovKernel, MeasureTheory.AnalyticSet.

**Checks.**

- When `M.discount = 0`, `M.bellmanOp J x = partialInf M.constraint M.cost x` for every `J`,
  independent of `J`, and `bellmanOp_add_const` holds with `0 * c = 0`.
- When `M.cost ≡ 0` and `J = -1_A` for an analytic non-Borel `A ⊆ S`, `M.bellmanOp J` remains lower
  semianalytic even if `M.trans` is deterministic and `M.constraint` is closed.
- While `bellmanOp_add_const` holds even on empty fibers (since `⊤ + d = ⊤`), `M.nonempty_section`
  is essential for policy existence and keeps the admissibility hypothesis of `bellmanOp_le_evalOp`
  non-vacuous at every state.

### 1.2 Universally measurable, semi-Markov, Markov, stationary, and Borel policies

This section constructs the nested hierarchy of universally measurable policies, deterministic
constructors, history-conditioning shifts, and the Borel policy predicate.

**Definitions.**

- `UMPolicy`: history-dependent randomized universally measurable admissible policy with `first` and
  `next n` Markov and admissible at every stage (Bertsekas–Shreve, §8.1 and §9.1).
- `UMSemiMarkovPolicy`: randomized universally measurable semi-Markov policy whose stage-`n + 1`
  kernel depends only on `(x₀, x_{n+1})`.
- `UMMarkovPolicy`: randomized universally measurable Markov policy with `step n : UMKernel S C`
  and one-step shift `UMMarkovPolicy.shift`.
- `UMStationaryPolicy`: randomized universally measurable stationary policy with `rule : UMKernel S C`.
- Canonical embeddings `UMSemiMarkovPolicy.toUMPolicy`, `UMMarkovPolicy.toUMSemiMarkovPolicy`,
  `UMMarkovPolicy.toUMPolicy`, `UMStationaryPolicy.toUMMarkovPolicy`,
  `UMStationaryPolicy.toUMPolicy`; deterministic constructors `UMStationaryPolicy.ofDet`,
  `UMMarkovPolicy.ofDet`, `UMSemiMarkovPolicy.ofDet`; history-conditioning continuation
  `UMPolicy.shift`; and Borel measurability predicate `UMPolicy.IsBorel`.

**Targets.**

1. **Existence of an `analyticSigmaAlgebra`-measurable deterministic stationary policy**
   (`BorelControlModel.exists_det_stationary_policy`, Bertsekas–Shreve, §8.1): whenever
   `[Nonempty C]`, `M.constraint` admits a feasible selector `f : S → C` measurable for
   `analyticSigmaAlgebra S` (hence `UniversallyMeasurable`).
2. **Borel preservation for deterministic selectors** (`UMStationaryPolicy.isBorel_ofDet`,
   `UMMarkovPolicy.isBorel_ofDet`): every Borel-measurable feasible selector `f : S → C` or
   sequence `f : ℕ → S → C` induces a policy satisfying `UMPolicy.IsBorel`.

**Proof route.**

- `BorelControlModel.exists_det_stationary_policy` applies
  `IsLowerSemianalytic.exists_analyticSigmaAlgebra_measurable_eps_optimal`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §4.1`) to `M.constraint` with constant cost
  `0` (or `AnalyticSet.exists_measurable_uniformization` from Tau Ceti).
- The embeddings compose `UMKernel`s with Borel coordinate projections via
  `universallyMeasurable_iff_measurable_universallyMeasurableSpace`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §2.1`).
- `UMStationaryPolicy.isBorel_ofDet` and `UMMarkovPolicy.isBorel_ofDet` follow from
  `Measure.measurable_dirac.comp hf`.

*Needs:* §1.1; PolishProbabilityMeasuresAndSemianalyticSelection §§2.1, 2.2, 4.1; Mathlib
MeasureTheory.Measure.measurable_dirac; Tau Ceti
MeasureTheory.AnalyticSet.exists_measurable_uniformization.

**Checks.**

- Because `PolishSpace C` implies `T2Space C` and hence `MeasurableSingletonClass C`, Dirac
  admissibility `Measure.dirac (f x) {u | (x, u) ∉ M.constraint} = 0` holds for any analytic (even
  non-Borel) `M.constraint` by monotonicity against `({f x} : Set C)ᶜ`.
- Every `UMStationaryPolicy.toUMPolicy` satisfies `π.shift xu = π` at every stage, and
  `UMMarkovPolicy.toUMPolicy` satisfies `(μ.toUMPolicy).shift xu = μ.shift.toUMPolicy`.

### 1.3 Trajectory laws, extended cost functionals, and Borel a.e. realization

Using `UMKernel.umCompProd` and `umTrajMeasure`, this section constructs the trajectory probability
measure of any universally measurable policy, defines finite- and infinite-horizon extended costs,
proves one-step shift decompositions under Fubini well-posedness, and establishes Borel
almost-everywhere policy realization.

**Definitions.**

- `stepKernel` (with Markov instance `instIsMarkovKernelStepKernel`): composes `M.trans` at the
  latest state-control pair with `π.next n` via `UMKernel.umCompProd`.
- `initPairLaw` and `initPairLawOfDist`: initial probability laws on `S × C` from deterministic
  `x₀ : S` or initial state distribution `p : ProbabilityMeasure S`.
- `trajMeasure` (with probability instance `instIsProbabilityMeasureTrajMeasure`) and
  `trajMeasureInit` (with probability instance `instIsProbabilityMeasureTrajMeasureInit`):
  trajectory probability laws on `ℕ → S × C` via `umTrajMeasure` (Bertsekas–Shreve, §8.1 and §9.1).
- `finitePathCost`, `finiteCost`, and `optimalFiniteCost`: recursive `N`-step discounted path cost
  under `erealUpperAdd`, its `erealIntegral` against `M.trajMeasure π x₀`, and its infimum over
  `π : UMPolicy M`.
- `infinitePathCost`, `infiniteCost`, and `optimalInfiniteCost`: unified infinite-horizon path cost
  `erealUpperAdd (∑' k, α^k g⁺(ω k)) (-(∑' k, α^k g⁻(ω k)))`, its `erealIntegral`, and its infimum
  over `π : UMPolicy M`.
- `IsFiniteNegPart` (Condition `(F⁺)`), `IsFinitePosPart` (Condition `(F⁻)`), and
  `IsWellPosedFiniteHorizon` (Bertsekas–Shreve, §8.1).

**Targets.**

1. **Trajectory law properties, Borel agreement, and cost measurability**:
   - `x₀ ↦ M.trajMeasure π x₀` is universally measurable into `Measure (ℕ → S × C)`
     (`universallyMeasurable_trajMeasure`);
   - `M.trajMeasure π x₀`-a.e., `(ω 0).1 = x₀` and `∀ k, ω k ∈ M.constraint`
     (`ae_state_zero_and_mem_constraint_trajMeasure`);
   - for any Borel policy `π` (`π.IsBorel`), `M.trajMeasure π x₀` coincides with Mathlib's Borel
     `Kernel.trajMeasure` (`trajMeasure_eq_kernelTrajMeasure_of_isBorel`);
   - `M.finiteCost 0 gN π x₀ = gN x₀` for universally measurable `gN` (`finiteCost_zero`), and for
     lower semianalytic `gN`, `M.finiteCost N gN π` and `M.infiniteCost π` are universally
     measurable (`universallyMeasurable_finiteCost_and_infiniteCost`).
2. **One-step shift and Markov/stationary evaluation recursions** (Bertsekas–Shreve, §8.1): under
   `IsLowerSemianalytic gN` and `IsWellPosedFiniteHorizon`,
   - `M.finiteCost (N + 1) gN π x₀` decomposes via `π.first`, `M.trans`, and `π.shift`
     (`finiteCost_succ_eq_shift`);
   - Markov and stationary policies satisfy `finiteCost_markov_succ_eq_evalOp` and
     `finiteCost_stationary_eq_iterate_evalOp`.
3. **Borel almost-everywhere policy realization** (`exists_borel_policy_eq_trajMeasureInit`,
   Bertsekas–Shreve, Prop. 8.1 and §9.1): for every `p : ProbabilityMeasure S` and `π : UMPolicy M`,
   there exist Borel Markov kernels `first'` and `next' n` whose `Kernel.trajMeasure` equals
   `M.trajMeasureInit π p`; whenever `∃ π₀ : UMPolicy M, π₀.IsBorel`, there exists a globally
   admissible Borel `π' : UMPolicy M` (`π'.IsBorel`) with `M.trajMeasureInit π' p = M.trajMeasureInit π p`.

**Proof route.**

- `instIsProbabilityMeasureTrajMeasure` and `instIsProbabilityMeasureTrajMeasureInit` apply
  `isProbabilityMeasure_umTrajMeasure` (`PolishProbabilityMeasuresAndSemianalyticSelection §2.3`);
  `universallyMeasurable_trajMeasure` follows from `measurable_umTrajFun` and `UMKernel.umComp`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §§2.2–2.3`);
  `trajMeasure_eq_kernelTrajMeasure_of_isBorel` follows from `eq_umTraj` and
  `ae_state_zero_and_mem_constraint_trajMeasure` uses `umTraj_map_frestrictLe`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §2.3`).
- `finiteCost_zero` uses the stage-`0` marginal `(M.trajMeasure π x₀).map (fun ω ↦ (ω 0).1) = Measure.dirac x₀`;
  `finiteCost_succ_eq_shift` applies `erealIntegral_universalCompProd` and `erealIntegral_upperAdd`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §§1.3, 2.2`) under `IsWellPosedFiniteHorizon`.
- `exists_borel_policy_eq_trajMeasureInit` applies `exists_borel_trajMeasure_eq_universalTrajMeasure`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §2.3`) recursively to the alternating
  state-control kernels using `instStandardBorelSpaceProbabilityMeasure`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §1.1`). When a globally admissible Borel `π₀` exists,
  the set where `next' n` fails admissibility is universally measurable and null under the prefix
  marginal `μ_n`, so taking a Borel `toMeasurable` `μ_n`-null superset and patching `next' n` with
  `π₀.next n` on that Borel null envelope restores global admissibility without altering
  `trajMeasureInit`.

*Needs:* §§1.1–1.2; PolishProbabilityMeasuresAndSemianalyticSelection §§1.1, 1.3, 2.1, 2.2, 2.3,
3.1; Mathlib MeasureTheory.toMeasurable.

**Checks.**

- Without `IsWellPosedFiniteHorizon`, `finiteCost_succ_eq_shift` fails at horizon `2` (`N = 1` in
  `finiteCost_succ_eq_shift`): take `α = 1`, `g = 0`, `x₁` distributed as a symmetric Cauchy law on
  `ℝ` (`∫ |x₁| = ∞`), `x₂ = ±|x₁|` equally likely, and `g₂(x₂) = x₂`. The iterated integral is `0`
  at every `x₁`, while the joint `erealIntegral` of `x₂` is `⊤`.
- The hypothesis `∃ π₀ : UMPolicy M, π₀.IsBorel` in the globally admissible clause of
  `exists_borel_policy_eq_trajMeasureInit` cannot be dropped: for disjoint coanalytic sets
  `C₁, C₂ ⊆ ℕ → ℕ` that cannot be Borel separated, `Γ = (C₁ᶜ ×ˢ {true}) ∪ (C₂ᶜ ×ˢ {false})` is
  analytic with nonempty sections yet admits no globally admissible Borel policy (any Borel kernel
  `κ` admissible everywhere would Borel-separate `C₁, C₂` via `{x | (κ x {true}).toReal > 1 / 2}`).

## Layer 2: Finite-horizon Borel dynamic programming and the discrete MDP bridge

### 2.1 Finite-horizon Bellman recursion and universally measurable policies

This section proves the finite-horizon dynamic programming algorithm, deterministic Markov policy
sufficiency, and existence of universally measurable `ε`-optimal and exact optimal Markov and
semi-Markov policies.

**Targets.**

1. **Lower semianalyticity, finite-horizon DP algorithm, and deterministic Markov sufficiency**
   (Bertsekas–Shreve, Prop. 8.2): for `[Nonempty C]`, `IsLowerSemianalytic gN`, and
   `M.IsWellPosedFiniteHorizon N gN`, every iterate `(M.bellmanOp)^[k] gN` is lower semianalytic
   (`isLowerSemianalytic_iterate_bellmanOp`), and `M.optimalFiniteCost N gN = (M.bellmanOp)^[N] gN`
   is lower semianalytic and equals the pointwise infimum over deterministic universally measurable
   Markov policies (`optimalFiniteCost_eq_iterate_bellmanOp`).
2. **Universally measurable `ε`-optimal Markov and semi-Markov policies** (Bertsekas–Shreve,
   Props. 8.3–8.4): under `[Nonempty C]`, `IsLowerSemianalytic gN`,
   `M.IsWellPosedFiniteHorizon N gN`, and `ε > 0`,
   - a randomized universally measurable Markov policy achieves uniform `ε`-optimality and attains
     `⊥` wherever `J_N^* = ⊥` (`exists_eps_optimal_markov_finiteHorizon`);
   - when `∀ k ≤ N, ∀ x, (M.bellmanOp)^[k] gN x ≠ ⊥`, an `analyticSigmaAlgebra S`-measurable
     deterministic Markov policy achieves uniform `ε`-optimality
     (`exists_eps_optimal_det_markov_finiteHorizon`);
   - for any initial law `p : ProbabilityMeasure S`, a deterministic universally measurable Markov
     policy is `p`-`ε`-optimal (`exists_p_eps_optimal_det_markov_finiteHorizon`);
   - for any Borel fallback `b : S → ℝ`, a deterministic universally measurable semi-Markov policy
     achieves uniform `ε`-optimality off `{J_N^* = ⊥}` and `≤ b x` on `{J_N^* = ⊥}`
     (`exists_eps_optimal_det_semiMarkov_finiteHorizon`, Prop. 8.4).
3. **Exact universally measurable optimal Markov policies** (Bertsekas–Shreve, Prop. 8.3,
   Cor. 8.3.1, and Prop. 8.5):
   - everywhere attainment of `attainmentSet M.constraint (M.bellmanArg ((M.bellmanOp)^[k] gN))`
     for all `k < N` yields an exact deterministic universally measurable Markov optimal policy
     (`exists_optimal_det_markov_finiteHorizon_of_attainment`);
   - when `∀ k ≤ N, ∀ x, (M.bellmanOp)^[k] gN x ≠ ⊥`, optimal policies exist for every horizon
     `k ≤ N` iff every stage Bellman infimum for `k < N` is attained everywhere
     (`exists_optimal_forall_le_iff_attainment_finiteHorizon`).

**Proof route.**

- `isLowerSemianalytic_iterate_bellmanOp` inducts with `isLowerSemianalytic_bellmanOp` (§1.1).
- For `optimalFiniteCost_eq_iterate_bellmanOp` and `exists_eps_optimal_markov_finiteHorizon`,
  induction on `N` gives `(M.bellmanOp)^[N] gN ≤ M.finiteCost N gN π` via `finiteCost_succ_eq_shift`
  (§1.3). For the upper bound, `IsLowerSemianalytic.exists_analyticSigmaAlgebra_measurable_eps_optimal`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §4.1`) with tolerances
  `ε_k = ε / ((N + 1) * max ((M.discount : ℝ) ^ k) 1)` and fallbacks `b_n ≡ -2 ^ n` gives
  `analyticSigmaAlgebra S`-measurable selectors `f_{k,n}`; their stagewise geometric mixture
  `∑' n, 2 ^ (-(n + 1)) • Measure.dirac (f_{k,n} x)` yields a randomized Markov kernel hitting `⊥`
  wherever `(M.bellmanOp)^[k+1] gN x = ⊥` and within `ε_k` elsewhere.
- When `⊥` is avoided, a single `analyticSigmaAlgebra S`-measurable sequence `f_k` gives
  `exists_eps_optimal_det_markov_finiteHorizon`. Under `IsFinitePosPart`, monotone convergence along
  `b_n ≡ -n` yields `exists_p_eps_optimal_det_markov_finiteHorizon`, whose specialization at
  `p = diracProba x₀` implies deterministic Markov sufficiency in
  `optimalFiniteCost_eq_iterate_bellmanOp` even when `J_N^*(x₀) = ⊥`; conditioning stage `k ≥ 1` on
  `x₀` to select a fallback level for the `(N - 1)`-step transition kernel `M.trans (x₀, f₀ x₀)`
  gives `exists_eps_optimal_det_semiMarkov_finiteHorizon` (Prop. 8.4).
- `exists_optimal_det_markov_finiteHorizon_of_attainment` uses
  `IsLowerSemianalytic.bellmanInf_and_exists_policy`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §4.1`); the reverse direction of
  `exists_optimal_forall_le_iff_attainment_finiteHorizon` extracts an optimal stage-`0` action a.e.
  under `π.first x`.

*Needs:* Layer 1; PolishProbabilityMeasuresAndSemianalyticSelection §§3.1, 3.2, 3.3, 4.1.

**Checks.**

- Randomization, semi-Markov dependence, or `⊥`-avoidance cannot be dropped from
  `exists_eps_optimal_det_markov_finiteHorizon`: on `S = [0, 1] ∪ {⋆}`, `C = [0, ∞)`, `N = 2`,
  `α = 1`, `g_2 = 0`, `g(⋆, u) = -u`, `g(x, u) = 0` for `x ≠ ⋆`, moving `x ∈ [0, 1]` to `⋆` w.p.
  `x` and to absorbing `0` w.p. `1 - x`, we have `J_2^*(x) = ⊥` for all `x ∈ (0, 1]`, yet any
  deterministic Markov `(μ_0, μ_1)` achieves `J_2(π, x) = -x · μ_1(⋆) → 0` as `x → 0⁺`.
- In `exists_optimal_forall_le_iff_attainment_finiteHorizon`, quantifying over all `k ≤ N` is
  necessary: on `S = {0, 1, 2}` with `g_2(0) = g_2(1) = 10`, `g_2(2) = 0`, `0 → 2` and `2 → 2` at
  cost `0`, and at `1` either `1 → 0` at cost `0` or `1 → 2` at cost `u ∈ (0, 1)`, horizon `N = 2`
  admits an exact optimal policy (`1 → 0 → 2`) even though `J_1^*(1) = 0` is unattained.

### 2.2 Semicontinuous finite-horizon models and exact Borel Markov policies

Under weak transition continuity and semicontinuity of costs, universal measurability upgrades to
Borel measurability via `PolishProbabilityMeasuresAndSemianalyticSelection §§1.3, 4.2`.

**Definitions.**

- `IsWeaklyContinuousTrans`: weak continuity
  `Continuous (fun p : S × C ↦ M.trans.probabilityMeasure p)` of the transition kernel into
  `ProbabilityMeasure S`.

**Targets.**

1. **Inf-compact lower semicontinuous finite-horizon model**
   (`exists_borel_optimal_markov_of_infCompact`, Bertsekas–Shreve, Prop. 8.6;
   Feinberg–Kasyanov–Zadoianchuk, Thm. 2.1): if `M.IsWeaklyContinuousTrans`, `M.cost` and `gN` are
   `LowerSemicontinuous` with on-`Γ` lower bound `∀ p ∈ M.constraint, (c : EReal) ≤ M.cost p` and
   `∀ x, (c : EReal) ≤ gN x`, `IsInfCompact M.constraint M.cost`, and one-stage finite feasibility
   `∀ x, ∃ u, (x, u) ∈ M.constraint ∧ M.cost (x, u) < ⊤`, then every `(M.bellmanOp)^[k] gN` is
   `LowerSemicontinuous` and an exact Borel-measurable deterministic Markov optimal policy exists.
2. **Compact control space lower semicontinuous finite-horizon model**
   (`exists_borel_optimal_markov_of_compactSpace`, Bertsekas–Shreve, Prop. 8.6): if
   `[CompactSpace C]`, `M.IsWeaklyContinuousTrans`, `IsClosed M.constraint`, and `M.cost`, `gN` are
   `LowerSemicontinuous` with on-`Γ` lower bound `∀ p ∈ M.constraint, (c : EReal) ≤ M.cost p` and
   `∀ x, (c : EReal) ≤ gN x`, then every `(M.bellmanOp)^[k] gN` is `LowerSemicontinuous` and an
   exact Borel-measurable deterministic Markov optimal policy exists.
3. **Upper semicontinuous open-domain finite-horizon model**
   (`exists_borel_eps_optimal_markov_of_isOpen`, Bertsekas–Shreve, Prop. 8.7): if `[Nonempty C]`,
   `M.IsWeaklyContinuousTrans`, `IsOpen M.constraint`, and `M.cost`, `gN` are `UpperSemicontinuous`
   with on-`Γ` upper bound `∀ p ∈ M.constraint, M.cost p ≤ (c : EReal)` and
   `∀ x, gN x ≤ (c : EReal)`, then for every `ε > 0` every `(M.bellmanOp)^[k] gN` is
   `UpperSemicontinuous` and admits a Borel-measurable randomized Markov `ε`-optimal policy (and a
   Borel deterministic Markov `ε`-optimal policy whenever `∀ k ≤ N, ∀ x, (M.bellmanOp)^[k] gN x ≠ ⊥`).

**Proof route.**

- In targets 1 and 2, truncate `g̃(p) := max (M.cost p) (c : EReal)`, which stays globally
  `LowerSemicontinuous`, agrees with `M.cost` on `M.constraint`, and avoids `(⊥, ⊤)` discontinuities
  in `erealUpperAdd`. Inducting on `k ≤ N`,
  `lowerSemicontinuous_erealIntegral_probabilityMeasure_prod_of_bddBelow`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §1.3`) makes
  `H_k(p) := erealUpperAdd (g̃ p) (α * erealIntegral (M.trans p) J_k)` lower semicontinuous and
  bounded below. Under `IsInfCompact M.constraint M.cost`, sublevel sets of `H_k` over compact
  `K ⊆ S` are closed subsets of compact sublevel sets of `M.cost`, giving `IsInfCompact M.constraint H_k`
  and `LowerSemicontinuous J_{k+1}` on all of `S`. Applying `IsInfCompact.exists_measurable_minimizer`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §4.2`) on the Borel `F_σ` subtype
  `{x | J_{k+1} x < ⊤}` and gluing on the complementary `G_δ` set `{x | J_{k+1} x = ⊤}` with the
  one-stage Borel minimizer of `(M.constraint, M.cost)` (from `hfin`) yields exact Borel minimizers
  `f_k`. Under `[CompactSpace C]` and `IsClosed M.constraint`,
  `LowerSemicontinuous.exists_measurable_minimizer_of_compactSpace`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §4.2`) applies directly.
- In target 3, truncating `min (M.cost p) (c : EReal)` preserves global `UpperSemicontinuous` and
  lets `upperSemicontinuous_erealIntegral_probabilityMeasure_prod_of_bddAbove`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §1.3`) and
  `UpperSemicontinuous.exists_measurable_eps_optimal_of_isOpen`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §4.2`) build Borel `ε`-optimal
  selectors (geometrically mixed to attain `⊥` where needed).

*Needs:* §2.1; PolishProbabilityMeasuresAndSemianalyticSelection §§1.3, 4.2.

**Checks.**

- Lower boundedness on `M.constraint` prevents `(⊥, ⊤)` discontinuities of `erealUpperAdd`: if
  `M.cost (x_n, u_n) = ⊥` with finite integral `n → ⊤` while `M.cost (x, u) = ⊥` with integral `⊤`,
  then `erealUpperAdd ⊥ n = ⊥` fails to lower-semicontinuously approach `erealUpperAdd ⊥ ⊤ = ⊤`.
- One-stage finite feasibility `∀ x, ∃ u, (x, u) ∈ M.constraint ∧ M.cost (x, u) < ⊤` cannot be
  dropped from `exists_borel_optimal_markov_of_infCompact`: if `M.constraint` is a closed subset of
  `(ℕ → ℕ) × (ℕ → ℕ)` with nonempty sections admitting no Borel uniformizer and `M.cost ≡ ⊤`,
  `IsInfCompact` holds vacuously while no Borel policy exists.

### 2.3 Verification bridge to countable-state finite-action MDPs

This section verifies that specializing `BorelControlModel` to countable discrete states, finite
discrete actions, and uniformly bounded negated rewards reproduces the finite-horizon trajectory
laws, returns, and Bellman iterates of `MarkovDecisionProcesses` (`TauCeti.MDP.finiteReturn`,
`TauCeti.MDP.bellman`, `TauCeti.HistoryPolicy`).

**Definitions.**

- `BorelControlModel.ofDiscreteMDP`: embeds `(trans : S → A → PMF S, reward : S → A → ℝ, γ : ℝ≥0)`
  into `BorelControlModel S A` on discrete countable `S` and discrete finite nonempty `A`, with
  `constraint = Set.univ`, `trans = Kernel.ofPMF (fun sa ↦ trans sa.1 sa.2)`, and
  `cost (s, a) = (-reward s a : EReal)`.
- `UMPolicy.ofBorelHistory`: lifts Borel history-dependent Markov kernels `(first, next)` (the data
  of `TauCeti.HistoryPolicy`) to a `UMPolicy` for `BorelControlModel.ofDiscreteMDP`.

**Targets.**

1. **Trajectory law agreement** (`BorelControlModel.trajMeasure_ofDiscreteMDP_eq_trajLaw`):
   `trajMeasure` under `ofDiscreteMDP` and `ofBorelHistory` equals the `Kernel.trajMeasure` law of
   `TauCeti.HistoryPolicy.trajLaw`.
2. **Finite-horizon return agreement**
   (`BorelControlModel.finiteCost_ofDiscreteMDP_eq_neg_finiteReturn`): for bounded `reward` and
   bounded `g`, `finiteCost` with terminal cost `-g` equals negated `TauCeti.MDP.finiteReturn`.
3. **Finite-horizon optimal value agreement**
   (`BorelControlModel.optimalFiniteCost_ofDiscreteMDP_eq_neg_iterate_maxBellman`): for
   `g : lp (fun _ : S ↦ ℝ) ∞`, `optimalFiniteCost N (-g) s` equals the negated `N`-fold iterate of
   the finite-action maximizing Bellman operator (`TauCeti.MDP.bellman`).

**Proof route.**

- On countable discrete `S` and finite discrete `A`, `universallyMeasurableSpace` equals the
  discrete Borel σ-algebra (`PolishProbabilityMeasuresAndSemianalyticSelection §2.1`), so
  `trajMeasure_eq_kernelTrajMeasure_of_isBorel` (§1.3) yields
  `trajMeasure_ofDiscreteMDP_eq_trajLaw`.
- Boundedness makes `finitePathCost` finite real and Bochner integrable, so
  `erealIntegral_coe_eq_integral` (`PolishProbabilityMeasuresAndSemianalyticSelection §1.3`) yields
  `finiteCost_ofDiscreteMDP_eq_neg_finiteReturn`, and `optimalFiniteCost_eq_iterate_bellmanOp`
  (§2.1) with `⨅ a, (-f a) = -(⨆ a, f a)` yields
  `optimalFiniteCost_ofDiscreteMDP_eq_neg_iterate_maxBellman`.

*Needs:* §1.3, §2.1; PolishProbabilityMeasuresAndSemianalyticSelection §§1.3, 2.1, 2.2, 2.3;
Mathlib ProbabilityTheory.Kernel.trajMeasure, lp; Tau Ceti ProbabilityTheory.Kernel.ofPMF,
TauCeti.MDP, TauCeti.HistoryPolicy, TauCeti.HistoryPolicy.trajLaw, TauCeti.MDP.finiteReturn,
TauCeti.MDP.bellman.

**Checks.**

- For `N = 0`, `finiteCost_ofDiscreteMDP_eq_neg_finiteReturn` reduces via `finiteCost_zero` (§1.3)
  to `(-g s : EReal) = (-(g s) : EReal)`, matching `TauCeti.MDP.finiteReturn_zero`.
- For `γ = 0` and `N = 1`, `optimalFiniteCost_ofDiscreteMDP_eq_neg_iterate_maxBellman` reduces to
  `⨅ a : A, (-reward s a : EReal) = (-(⨆ a : A, reward s a) : EReal)`.

## Layer 3: Infinite-horizon Borel models — Positive `(P)`, Negative `(N)`, and Discounted `(D)`

### 3.1 Strategic measures, the positive model `(P)`, and the Bellman optimality equation

In Model `(P)` (`g ≥ 0`, arbitrary `α ≥ 0`), finite-horizon value iteration `T^k(0)` can strictly
undershoot `J^*`, so lower semianalyticity of `J^*` and the Bellman optimality equation are proved
via analyticity of the strategic trajectory measures on `S × ProbabilityMeasure (ℕ → S × C)`.

**Definitions.**

- `IsPositiveModel`: Assumption `(P)`, asserting `∀ p ∈ M.constraint, 0 ≤ M.cost p`
  (Bertsekas–Shreve, §9.1).
- `strategicMeasures`: strategic trajectory-law locus
  `{(x₀, P) | ∃ π : UMPolicy M, (P : Measure (ℕ → S × C)) = M.trajMeasure π x₀}` in
  `S × ProbabilityMeasure (ℕ → S × C)` (Bertsekas–Shreve, §§9.2–9.3).

**Targets.**

1. **Analyticity of strategic measures** (`analyticSet_strategicMeasures`, Bertsekas–Shreve,
   §§9.2–9.3): for `[Nonempty C]`, `M.strategicMeasures` is `AnalyticSet` in the Polish space
   `S × ProbabilityMeasure (ℕ → S × C)`.
2. **Monotone approximation and stationary policy evaluation in `(P)`**
   (`infiniteCost_eq_iSup_finiteCost_of_pos`, `infiniteCost_stationary_eq_evalOp_of_pos`,
   Bertsekas–Shreve, §§9.1, 9.4): `M.infiniteCost π x₀ = ⨆ N, M.finiteCost N 0 π x₀`, and for any
   `μ : UMStationaryPolicy M`, `J_μ = M.evalOp μ.rule J_μ = ⨆ k, (M.evalOp μ.rule)^[k] 0` is the
   least nonnegative universally measurable supersolution of `M.evalOp μ.rule J ≤ J`.
3. **Lower semianalyticity, Bellman optimality equation, and deterministic Markov sufficiency in
   `(P)`** (`isLowerSemianalytic_and_bellmanOp_optimalInfiniteCost_of_pos`, Bertsekas–Shreve,
   Props. 9.1 and 9.8): `IsLowerSemianalytic M.optimalInfiniteCost`,
   `M.bellmanOp M.optimalInfiniteCost = M.optimalInfiniteCost`, and `M.optimalInfiniteCost x₀`
   equals the infimum over deterministic universally measurable Markov policies.
4. **Least-fixed-point characterization in `(P)`** (`optimalInfiniteCost_le_of_bellmanOp_le_of_pos`,
   Bertsekas–Shreve, Prop. 9.10): every nonnegative lower semianalytic `J` with `M.bellmanOp J ≤ J`
   satisfies `M.optimalInfiniteCost ≤ J`.
5. **Stationary optimality characterization in `(P)`** (`isOptimal_stationary_iff_evalOp_eq_of_pos`,
   `exists_optimal_iff_exists_det_stationary_optimal_of_pos`, Bertsekas–Shreve, Prop. 9.12 and
   Cor. 9.12.1): `μ : UMStationaryPolicy M` is optimal iff
   `M.evalOp μ.rule M.optimalInfiniteCost = M.optimalInfiniteCost`, and an optimal policy exists iff
   a deterministic universally measurable stationary optimal policy exists.

**Proof route.**

- For `analyticSet_strategicMeasures`, `ProbabilityMeasure (ℕ → S × C)` is Polish by
  `instPolishSpaceProbabilityMeasure` (`PolishProbabilityMeasuresAndSemianalyticSelection §1.1`). By
  `exists_borel_policy_eq_trajMeasureInit` (§1.3) and `condProbabilityMeasure`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §1.2`), `(x₀, P)` lies in
  `M.strategicMeasures` iff (i) the marginal of `P` at `(ω 0).1` is `diracProba x₀` (closed),
  (ii) `1 ≤ P {ω | ω k ∈ M.constraint}` for every `k` (analytic by
  `AnalyticSet.analyticSet_setOf_probabilityMeasure_le`,
  `PolishProbabilityMeasuresAndSemianalyticSelection §3.3`), and (iii) `P` satisfies the one-step
  transition disintegration against `M.trans` on a countable generating test family (Borel by
  `measurable_erealIntegral_probabilityMeasure_prod`,
  `PolishProbabilityMeasuresAndSemianalyticSelection §1.3`).
- `infiniteCost_eq_iSup_finiteCost_of_pos` and `infiniteCost_stationary_eq_evalOp_of_pos` follow
  from monotone convergence on nonnegative partial sums and
  `finiteCost_stationary_eq_iterate_evalOp` (§1.3).
- Writing `M.optimalInfiniteCost x₀ = partialInf M.strategicMeasures (fun p ↦ erealIntegral p.2 M.infinitePathCost) x₀`
  gives `IsLowerSemianalytic M.optimalInfiniteCost` via
  `IsLowerSemianalytic.erealIntegral_probabilityMeasure_prod` and `isLowerSemianalytic_partialInf`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §§3.2–3.3`). Conditioning step `0` yields
  `T(J^*) ≤ J^*`, while pasting `(x₀, u₀)` with an `ε`-optimal strategic measure selected via
  `IsLowerSemianalytic.exists_analyticSigmaAlgebra_measurable_eps_optimal`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §4.1`) gives `J^* ≤ T(J^*)`.
- `optimalInfiniteCost_le_of_bellmanOp_le_of_pos` selects stagewise deterministic Markov `f_k` with
  `M.detEvalOp (f_k) J ≤ J + ε / (2^(k+1) * max(α^k, 1))`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §4.1`), giving `M.finiteCost N 0 π ≤ J + ε`
  for all `N` and letting `N → ∞`, `ε ↓ 0`; setting `J = J^*` also yields deterministic Markov
  sufficiency. `isOptimal_stationary_iff_evalOp_eq_of_pos` and
  `exists_optimal_iff_exists_det_stationary_optimal_of_pos` follow from `J_μ = T_μ(J_μ)` and
  `bellmanInf_and_exists_policy` (`PolishProbabilityMeasuresAndSemianalyticSelection §4.1`).

*Needs:* §1.3, §2.1; PolishProbabilityMeasuresAndSemianalyticSelection §§1.1, 1.2, 1.3, 2.3, 3.1,
3.2, 3.3, 4.1.

**Checks.**

- In Model `(P)`, `M.bellmanOp J_μ = J_μ` does NOT imply `μ` is optimal: on `S = Unit`, `C = Bool`,
  `α = 1`, `g((), false) = 0`, `g((), true) = 1`, stationary `μ ≡ true` gives
  `J_μ = ⊤ = M.bellmanOp J_μ`, whereas `J^* = 0` (attained by `false`).
- Nonnegative solutions to `M.bellmanOp J = J` need not be unique in `(P)`: on `S = Unit`,
  `C = Unit`, `α = 1`, `g ≡ 0`, every constant `c ∈ [0, ∞]` solves `M.bellmanOp J = J`, and
  `J^* = 0` is the least solution.

### 3.2 The negative model `(N)`, unconditional value iteration, and stationary optimality

In Model `(N)` (`g ≤ 0`, arbitrary `α ≥ 0`), finite-horizon value iteration converges downward to
`J^*` unconditionally, reversing both the fixed-point extremality and the stationary optimality
criterion relative to Model `(P)`.

**Definitions.**

- `IsNegativeModel`: Assumption `(N)`, asserting `∀ p ∈ M.constraint, M.cost p ≤ 0`
  (Bertsekas–Shreve, §9.1).

**Targets.**

1. **Monotone approximation and stationary policy evaluation in `(N)`**
   (`infiniteCost_eq_iInf_finiteCost_of_neg`, `infiniteCost_stationary_eq_evalOp_of_neg`,
   Bertsekas–Shreve, §§9.1, 9.4): `M.infiniteCost π x₀ = ⨅ N, M.finiteCost N 0 π x₀`, and for any
   `μ : UMStationaryPolicy M`, `J_μ = M.evalOp μ.rule J_μ = ⨅ k, (M.evalOp μ.rule)^[k] 0` is the
   greatest nonpositive universally measurable subsolution of `J ≤ M.evalOp μ.rule J`.
2. **Unconditional value iteration convergence in `(N)`**
   (`iInf_iterate_bellmanOp_eq_optimalInfiniteCost_of_neg`, Bertsekas–Shreve, Prop. 9.14): for
   `[Nonempty C]` and `M.IsNegativeModel`,
   `(fun x ↦ ⨅ k : ℕ, (M.bellmanOp)^[k] 0 x) = M.optimalInfiniteCost` unconditionally.
3. **Lower semianalyticity, Bellman optimality equation, deterministic Markov sufficiency, and
   greatest-fixed-point characterization in `(N)`**
   (`isLowerSemianalytic_and_bellmanOp_optimalInfiniteCost_of_neg`,
   `le_optimalInfiniteCost_of_le_bellmanOp_of_neg`, Bertsekas–Shreve, Props. 9.1, 9.8, and 9.11):
   `IsLowerSemianalytic M.optimalInfiniteCost`,
   `M.bellmanOp M.optimalInfiniteCost = M.optimalInfiniteCost`, `M.optimalInfiniteCost x₀` equals
   the infimum over deterministic universally measurable Markov policies, and every nonpositive
   universally measurable `J` with `J ≤ M.bellmanOp J` satisfies `J ≤ M.optimalInfiniteCost`.
4. **Stationary optimality characterization in `(N)`**
   (`isOptimal_stationary_iff_bellmanOp_eq_of_neg`, Bertsekas–Shreve, Prop. 9.13): in Model `(N)`,
   `μ : UMStationaryPolicy M` is optimal iff
   `M.bellmanOp (M.infiniteCost μ.toUMPolicy) = M.infiniteCost μ.toUMPolicy`, and optimality implies
   `M.evalOp μ.rule M.optimalInfiniteCost = M.optimalInfiniteCost`.

**Proof route.**

- `infiniteCost_eq_iInf_finiteCost_of_neg` and `infiniteCost_stationary_eq_evalOp_of_neg` apply
  monotone convergence to the nonnegative negated partial sums.
- For `iInf_iterate_bellmanOp_eq_optimalInfiniteCost_of_neg`, commuting two infima gives
  `J^*(x₀) = ⨅ π, ⨅ k, M.finiteCost k 0 π x₀ = ⨅ k, (M.bellmanOp)^[k] 0 x₀` by §2.1, and
  deterministic Markov sufficiency in §2.1 together with `J(π) ≤ J_k(π)` directly yields
  deterministic Markov sufficiency in `(N)`.
- `IsLowerSemianalytic M.optimalInfiniteCost` follows from `IsLowerSemianalytic.iInf`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §3.1`) on `⨅ k, T^k(0)`. Monotonicity gives
  `T(J^*) ≤ ⨅ k, T^{k+1}(0) = J^*`, while `J^* ≤ T(J^*)` pastes `(x₀, u₀)` with an `ε`-optimal
  strategic measure on `M.strategicMeasures` (§3.1) using
  `IsLowerSemianalytic.exists_analyticSigmaAlgebra_measurable_eps_optimal`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §4.1`) and a trajectory mixture on `{J^* = ⊥}`.
- `le_optimalInfiniteCost_of_le_bellmanOp_of_neg` inducts `J ≤ (M.bellmanOp)^[k] J ≤ (M.bellmanOp)^[k] 0`
  and takes `⨅ k`, yielding `isOptimal_stationary_iff_bellmanOp_eq_of_neg` (with necessity
  `J_μ = J^* → T_μ(J^*) = J^*` immediate from `J_μ = T_μ(J_μ)`).

*Needs:* §1.3, §2.1, §3.1; PolishProbabilityMeasuresAndSemianalyticSelection §§3.1, 3.2, 3.3, 4.1.

**Checks.**

- In Model `(N)`, `M.evalOp μ.rule J^* = J^*` is necessary for optimality of `μ` but NOT
  sufficient: on `S = Bool`, `C = Bool`, `α = 1`, absorbing `false` with cost `0`, from `true`
  action `false` stays at `true` at cost `0` and action `true` jumps to `false` at cost `-1`, we
  have `J^*(true) = -1`, `J^*(false) = 0`, and `μ ≡ false` satisfies `T_μ(J^*) = J^*` while
  `J_μ(true) = 0 > -1`.
- Compact control space and continuous bounded cost in `(N)` do NOT guarantee an optimal policy when
  `α = 1`: on `S = Option ℕ`, `C = Bool`, stopping at `some n` yields `-(1 - 2 ^ (-(n + 1)))` and
  continuing moves `some n → some (n + 1)` at cost `0`; `J^*(some n) = -1` is unattained.

### 3.3 Discounted Borel models `(D)` — bounded and weighted-norm Banach contractions

This section proves pointwise-limit closure of lower semianalytic functions, develops bounded and
weighted-norm discounted Borel models via Banach's contraction principle on the complete metric
space of weighted lower semianalytic functions, and verifies infinite-horizon agreement with
`MarkovDecisionProcesses`.

**Definitions.**

- `IsDiscountedBoundedModel`: `M.discount < 1 ∧ 0 ≤ B` and `|M.cost p| ≤ B` on `M.constraint`.
- `IsWeightedDiscountedModel`: Borel `w : S → ℝ` with `∀ x, 1 ≤ w x`, `0 ≤ B`, `M.discount * β < 1`,
  `|M.cost p| ≤ B · w p.1` and `∫⁻ x', ENNReal.ofReal (w x') ∂(M.trans p) ≤ ENNReal.ofReal (β * w p.1)`
  on `M.constraint` (Wessels, 1977; Hernández-Lerma–Lasserre, §8.3).
- `WeightedLowerSemianalytic`: subtype
  `{f : lp (fun _ : S ↦ ℝ) ∞ // IsLowerSemianalytic (fun x ↦ ((f x * w x : ℝ) : EReal))}`.
- `weightedBellmanOp`: rescaled Bellman operator on `WeightedLowerSemianalytic S w`.

**Targets.**

1. **Pointwise-limit closure, completeness, and weighted-norm contraction** (Bertsekas–Shreve,
   Lem. 7.30(2); Wessels, 1977; Hernández-Lerma–Lasserre, §8.3):
   - pointwise limits of sequences of lower semianalytic functions on a Polish space remain lower
     semianalytic (`isLowerSemianalytic_of_tendsto`);
   - `IsDiscountedBoundedModel M B` specializes `IsWeightedDiscountedModel` at `w ≡ 1, β = 1`
     (`isWeightedDiscountedModel_of_discountedBounded`);
   - for Borel `w ≥ 1`, `WeightedLowerSemianalytic S w` is closed in `lp (fun _ : S ↦ ℝ) ∞`
     (`isClosed_weightedLowerSemianalytic`) and hence `CompleteSpace`
     (`completeSpace_weightedLowerSemianalytic`);
   - under `IsWeightedDiscountedModel M w β B`, `M.weightedBellmanOp hD` is well-defined
     (`memℓp_infty_weightedBellmanOp`, `isLowerSemianalytic_weightedBellmanOp`) and satisfies
     `ContractingWith (M.discount * β) (M.weightedBellmanOp hD)`
     (`contractingWith_weightedBellmanOp`).
2. **Unique fixed point, deterministic Markov sufficiency, geometric rate, and three-way stationary
   optimality** (`optimalInfiniteCost_unique_fixedPoint_of_weightedDiscounted`,
   `optimalInfiniteCost_unique_fixedPoint_of_discountedBounded`,
   `isOptimal_stationary_iff_of_weightedDiscounted`, Bertsekas–Shreve, Ch. 9): `M.optimalInfiniteCost`
   is lower semianalytic, `w`-bounded by `B / (1 - α · β)`, equals the infimum over deterministic
   universally measurable Markov policies, is the unique `w`-bounded universally measurable fixed
   point of `M.bellmanOp`, enjoys geometric value-iteration convergence at rate `(α · β)^k`, and in
   every weighted discounted model satisfies `J_μ = J^* ↔ T_μ(J^*) = J^* ↔ T(J_μ) = J_μ`.
3. **Infinite-horizon discrete MDP verification bridge**
   (`BorelControlModel.infiniteCost_ofDiscreteMDP_eq_neg_expectedReturn`,
   `BorelControlModel.optimalInfiniteCost_ofDiscreteMDP_eq_neg_optimalValue`): for `γ < 1`,
   `ofDiscreteMDP` agrees with negated `TauCeti.MDP.expectedReturn` and negated
   `TauCeti.MDP.optimalValue`.

**Proof route.**

- `isLowerSemianalytic_of_tendsto` rewrites `g x = ⨅ m : ℕ, ⨆ n ≥ m, f n x` and applies
  `IsLowerSemianalytic.iSup` and `IsLowerSemianalytic.iInf`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §3.1`), immediately yielding
  `isClosed_weightedLowerSemianalytic` since convergence in `lp (fun _ : S ↦ ℝ) ∞` implies pointwise
  convergence of `f_n x * w x`.
- `memℓp_infty_weightedBellmanOp`, `isLowerSemianalytic_weightedBellmanOp`, and
  `contractingWith_weightedBellmanOp` follow from `∫ w dt ≤ β · w` and
  `isLowerSemianalytic_bellmanOp` (§1.1).
- `optimalInfiniteCost_unique_fixedPoint_of_weightedDiscounted` invokes `ContractingWith.fixedPoint`
  on `WeightedLowerSemianalytic S w`, compares the fixed point `J_⋆` with `M.finiteCost N 0 π` via
  the tail bound `(α · β)^N · (B / (1 - α · β)) · w(x₀) → 0`, and selects deterministic stationary
  `ε · w`-optimal policies via `PolishProbabilityMeasuresAndSemianalyticSelection §4.1`
  (`IsLowerSemianalytic.exists_analyticSigmaAlgebra_measurable_eps_optimal`) to obtain deterministic
  Markov sufficiency. Because `M.evalOp μ.rule`
  is also an `(α · β)`-contraction on `w`-bounded universally measurable functions, both fixed-point
  equations uniquely characterize `J_μ = J^*` (`isOptimal_stationary_iff_of_weightedDiscounted`).
  Setting `w ≡ 1, β = 1` gives the bounded specialization and the discrete MDP bridge via §2.3.

*Needs:* §1.3, §2.1, §2.3; PolishProbabilityMeasuresAndSemianalyticSelection §§1.3, 3.1, 3.2, 3.3,
4.1; Mathlib ContractingWith.fixedPoint, lp; Tau Ceti TauCeti.MDP.expectedReturn,
TauCeti.MDP.optimalValue.

**Checks.**

- `IsWeightedDiscountedModel` allows `M.discount ≥ 1` provided `M.discount * β < 1` (e.g., `α = 2`
  with drift `β = 1 / 4`), extending Banach contraction strictly beyond `α < 1`, and allows linear
  growth `w(x) = 1 + |x|` with `β ≥ 1` whenever `α < β⁻¹`.
- For `M.discount = 0` and bounded `cost`, `contractingWith_weightedBellmanOp` gives a
  `0`-contraction and `M.optimalInfiniteCost = M.bellmanOp 0` in one step.

## Layer 4: Value iteration convergence in `(P)` and existence of universally measurable and Borel policies

### 4.1 Universally measurable `ε`-optimal policies in `(P)`, `(N)`, and `(D)`

This section establishes infinite-horizon universally measurable `ε`-optimal policy existence across
Models `(P)`, `(N)`, and `(D)`, isolating the structural boundary between stationary, Markov, and
semi-Markov policies.

**Targets.**

1. **Model `(P)` nonstationary Markov and discounted-`(P)` stationary `ε`-optimal policies**
   (Bertsekas–Shreve, Prop. 9.19): for `[Nonempty C]`, `M.IsPositiveModel`, and `ε > 0`,
   - for arbitrary `α ≥ 0`, there exists an `analyticSigmaAlgebra S`-measurable deterministic
     nonstationary Markov `ε`-optimal policy (`exists_eps_optimal_det_markov_of_pos`);
   - when `M.discount < 1` (even for unbounded nonnegative `cost`), there exists an
     `analyticSigmaAlgebra S`-measurable deterministic stationary `ε`-optimal policy
     (`exists_eps_optimal_det_stationary_of_pos_lt_one`).
2. **Model `(N)` semi-Markov and `p`-Markov `ε`-optimal policies** (Bertsekas–Shreve, Prop. 9.20;
   Strauch, 1966, Thms. 7.1 and 8.1): for `[Nonempty C]`, `M.IsNegativeModel`, and `ε > 0`,
   - unconditionally for arbitrary `α ≥ 0`, there exists a randomized universally measurable
     semi-Markov `ε`-optimal policy attaining `⊥` wherever `J^* = ⊥`
     (`exists_eps_optimal_semiMarkov_of_neg`);
   - unconditionally for any Borel fallback `b : S → ℝ`, there exists a deterministic universally
     measurable semi-Markov policy achieving `≤ J^*(x) + ε` where `J^*(x) ≠ ⊥` and `≤ b x` where
     `J^*(x) = ⊥` (`exists_eps_optimal_det_semiMarkov_of_neg`);
   - for any initial law `p : ProbabilityMeasure S`, there exists a deterministic universally
     measurable Markov `p`-`ε`-optimal policy (`exists_p_eps_optimal_det_markov_of_neg`).
3. **Model `(D)` stationary `analyticSigmaAlgebra`-measurable `ε`-optimal policies**
   (`exists_eps_optimal_det_stationary_of_weightedDiscounted`): under
   `IsWeightedDiscountedModel M w β B` and `ε > 0`, an `analyticSigmaAlgebra S`-measurable
   deterministic stationary policy achieves weighted `ε · w(x)`-optimality everywhere, and
   unweighted `ε`-optimality everywhere whenever `M.discount < 1`.

**Proof route.**

- In Model `(P)`, `IsLowerSemianalytic M.optimalInfiniteCost`, `0 ≤ J^*`, and `T(J^*) = J^*` (§3.1)
  allow `IsLowerSemianalytic.exists_analyticSigmaAlgebra_measurable_eps_optimal`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §4.1`) to choose `analyticSigmaAlgebra S`-measurable
  `f_k` with `T_{f_k}(J^*) ≤ J^* + ε / (2^(k+1) * max(α^k, 1))`, giving
  `T_{f_0} ⋯ T_{f_{N-1}}(0) ≤ J^* + ε` and letting `N → ∞` for `exists_eps_optimal_det_markov_of_pos`.
  When `α < 1`, a single selector `f` with `T_f(J^*) ≤ J^* + (1 - α) ε` yields
  `exists_eps_optimal_det_stationary_of_pos_lt_one`.
- In Model `(N)`, `⨅ k, T^k(0) = J^*` (§3.2) partitions `S` into universally measurable level sets
  according to the least horizon `N(x₀)` where `(T^{N(x₀)} 0)(x₀)` approximates `J^*(x₀)` within
  `ε / 2` (or `≤ b(x₀) - 1` on `{J^* = ⊥}`). Running the `N(x₀)`-step deterministic semi-Markov
  policy of §2.1 (`exists_eps_optimal_det_semiMarkov_finiteHorizon`, Prop. 8.4) on each piece and
  continuing arbitrarily afterward yields `exists_eps_optimal_det_semiMarkov_of_neg` (since `g ≤ 0`).
  For `exists_eps_optimal_semiMarkov_of_neg`, choose for each `n : ℕ` a deterministic semi-Markov
  policy `π_n` achieving `≤ J^*(x₀) + ε` off `{J^* = ⊥}` and `≤ -2^n` on `{J^* = ⊥}`, form the
  countable trajectory-law mixture `P_{x₀} = ∑' n, 2 ^ (-(n + 1)) • M.trajMeasure π_n.toUMPolicy x₀`,
  and extract a behavioral randomized semi-Markov policy with the same stage-`k` `(x_k, u_k)`-marginals
  (uniform Derman–Strauch / Bertsekas–Shreve Prop. 9.1 marginal matching, applying a universal Borel
  disintegration map `ProbabilityMeasure (S × C) × S → ProbabilityMeasure C` constructed via
  martingale convergence along a refining countable Borel partition of Polish `S`, Bertsekas–Shreve,
  Prop. 7.27 and Cor. 7.27.1 and `PolishProbabilityMeasuresAndSemianalyticSelection §1.2`, to the
  stage-`k` marginal of `P_{x₀}`, patched with an admissible universally measurable selector from
  §1.2 on the universally measurable null set where admissibility fails). For fixed `p`, monotone
  convergence chooses one finite horizon `N` so §2.1 gives `exists_p_eps_optimal_det_markov_of_neg`.
- In weighted Model `(D)`, since `1 ≤ w x`, applying
  `IsLowerSemianalytic.exists_analyticSigmaAlgebra_measurable_eps_optimal`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §4.1`) with constant tolerance `(1 - (M.discount * β : ℝ)) * ε > 0` (or `(1 - (M.discount : ℝ)) * ε` when `α < 1`)
  gives `analyticSigmaAlgebra S`-measurable `f` with `T_f(J^*)(x) ≤ J^*(x) + (1 - α · β) ε · w(x)`,
  and the weighted tail bound `(α · β)^N · C · w(x) → 0` closes
  `exists_eps_optimal_det_stationary_of_weightedDiscounted`.

*Needs:* §1.2, §2.1, §3.1, §3.2, §3.3; PolishProbabilityMeasuresAndSemianalyticSelection §§1.2, 4.1.

**Checks.**

- In Model `(P)` with `α = 1`, stationary `ε`-optimal policies fail in general: on `S = Unit`,
  `C = Set.Ioo (0 : ℝ) 1`, `g((), u) = u > 0`, nonstationary `u_k = ε · 2^(-(k+1))` achieves total
  cost `ε` (`J^* = 0`), whereas every stationary policy has cost `⊤`.
- In Model `(N)` with `α = 1`, additive `ε`-optimal deterministic stationary policies fail in
  general (Ornstein, 1969): on `S = Option ℕ` with absorbing `none`, `g(some n, stop) = -(n : ℝ)`
  jumping to `none`, and `g(some n, go) = 0` moving to `some (n + 1)` w.p. `(n + 1) / (n + 2)` and
  to `none` w.p. `1 / (n + 2)`, we have `J^*(some n) = -(n + 1)`, yet every deterministic stationary
  policy incurs error at least `1` at some state (either never stopping from some `N`, incurring `0`,
  or stopping at some `n`, incurring `-n = J^*(some n) + 1`).
- In Model `(N)`, even randomized stationary `ε`-optimal policies fail when `0 < α < 1` and `J^*`
  is finite everywhere: on `S = Option ℕ`, `C = Bool`, `α = 1 / 2`, `none` absorbing (`g = 0`),
  `cont` moving `some n → some (n + 1)` at cost `0`, and `stop` moving `some n → none` at cost
  `-2^n (1 - (n + 1)⁻¹)`, we have `J^*(some n) = -2^n ∈ ℝ`; any stationary policy stopping at
  `some n` w.p. `p_n` with `J_ν ≤ J^* + 1 / 2` must satisfy `p_n ≤ (n + 1) / 2^(n + 1)` (summable),
  forcing `J_ν(some n₀) ≥ -(1 / 4) 2^{n₀} > -2^{n₀} + 1 / 2` for large `n₀`.

### 4.2 Inf-compact value iteration convergence in `(P)` and exact Borel stationary policies

This section proves value-iteration convergence in Model `(P)` under compactness, upgrades
stationary optimal and near-optimal policies to Borel measurability under semicontinuity and
inf-compactness, and exhibits the countable-state counterexample where value iteration fails in `(P)`
without compactness.

**Definitions.**

- `HasCompactSublevelsPos`: Bertsekas–Shreve finite-horizon sublevel compactness condition asserting
  `∃ k₀, ∀ k ≥ k₀, ∀ x c, IsCompact {u : C | (x, u) ∈ M.constraint ∧ M.bellmanArg ((M.bellmanOp)^[k] 0) (x, u) ≤ (c : EReal)}`
  (Bertsekas–Shreve, Prop. 9.17).

**Targets.**

1. **Value iteration convergence and exact universally measurable stationary policy in `(P)`**
   (`iSup_iterate_bellmanOp_eq_and_exists_stationary_optimal_of_compactSublevels`,
   Bertsekas–Shreve, Prop. 9.17): under `M.IsPositiveModel` and `M.HasCompactSublevelsPos`,
   `(fun x ↦ ⨆ k, (M.bellmanOp)^[k] 0 x) = M.optimalInfiniteCost` and an exact deterministic
   universally measurable stationary optimal policy exists.
2. **Exact Borel stationary optimal policies in lower semicontinuous `(P)`**
   (`exists_borel_stationary_optimal_of_pos_infCompact`,
   `exists_borel_stationary_optimal_of_pos_compactSpace`, Bertsekas–Shreve, Prop. 9.17 and §8.3):
   for `M.IsPositiveModel`, `M.IsWeaklyContinuousTrans`, and `LowerSemicontinuous M.cost`, under
   either (`IsInfCompact M.constraint M.cost` and one-stage finite feasibility
   `∀ x, ∃ u, (x, u) ∈ M.constraint ∧ M.cost (x, u) < ⊤`) or (`[CompactSpace C]` and
   `IsClosed M.constraint`), value iteration converges upward to `M.optimalInfiniteCost`,
   `M.optimalInfiniteCost` is `LowerSemicontinuous`, and an exact Borel-measurable deterministic
   stationary optimal policy exists.
3. **Exact and `ε`-optimal Borel stationary policies in semicontinuous bounded `(D)`**
   (`exists_borel_stationary_optimal_of_discountedBounded_infCompact`,
   `exists_borel_eps_optimal_stationary_of_discountedBounded_isOpen`): for
   `IsDiscountedBoundedModel M B` and `M.IsWeaklyContinuousTrans`,
   - if `LowerSemicontinuous M.cost` and `IsInfCompact M.constraint M.cost`, then
     `M.optimalInfiniteCost` is `LowerSemicontinuous` and admits an exact Borel deterministic
     stationary optimal policy;
   - if `IsOpen M.constraint` and `UpperSemicontinuous M.cost`, then `M.optimalInfiniteCost` is
     `UpperSemicontinuous` and admits a Borel deterministic stationary `ε`-optimal policy for every
     `ε > 0`.
4. **Failure of value iteration in `(P)` without compactness**
   (`exists_positiveModel_valueIterLimit_lt_optimalInfiniteCost`, Strauch, 1966; Bertsekas–Shreve,
   §9.5): there exists a Model `(P)` on `S = ℕ`, `C = ℕ` with `α = 1` where
   `(⨆ k, (M.bellmanOp)^[k] 0 x₀) = 0` while `M.optimalInfiniteCost x₀ = 1`.

**Proof route.**

- For `iSup_iterate_bellmanOp_eq_and_exists_stationary_optimal_of_compactSublevels`, set
  `J_∞ = ⨆ k, (M.bellmanOp)^[k] 0 ≤ J^*`. For `x` with `J_∞ x < c`, the compact nonempty nested sets
  `U_k(x, c) = {u | (x, u) ∈ M.constraint ∧ M.bellmanArg ((M.bellmanOp)^[k] 0) (x, u) ≤ c}`
  (`k ≥ k₀`) intersect nonemptily by
  `IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed`; monotone convergence gives
  `T(J_∞) ≤ J_∞` and attainment everywhere, so Prop. 9.10 (§3.1) forces `J^* = J_∞` and Prop. 9.12
  (§3.1) plus `PolishProbabilityMeasuresAndSemianalyticSelection §4.1`
  (`IsLowerSemianalytic.bellmanInf_and_exists_policy`) yields an exact deterministic universally
  measurable stationary optimal policy.
- For `exists_borel_stationary_optimal_of_pos_infCompact` and
  `exists_borel_stationary_optimal_of_pos_compactSpace`, truncating `max (M.cost p) 0` lets §2.2
  propagate `LowerSemicontinuous ((M.bellmanOp)^[k] 0)` and verify `HasCompactSublevelsPos M`;
  hence `J^* = ⨆ k, T^k(0)` is `LowerSemicontinuous` (`lowerSemicontinuous_iSup`). In the
  inf-compact case, gluing `IsInfCompact.exists_measurable_minimizer`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §4.2`) on the Borel `F_σ` set `{J^* < ⊤}`
  with the one-stage Borel minimizer of `M.cost` on `{J^* = ⊤}` extracts a Borel stationary `f`
  with `T_f(J^*) = J^*`, optimal by Prop. 9.12 (§3.1); in the compact case,
  `LowerSemicontinuous.exists_measurable_minimizer_of_compactSpace`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §4.2`) applies directly.
- In bounded `(D)`, truncating `max (M.cost p) (-B)` (resp. `min (M.cost p) B`) preserves global
  lower (resp. upper) semicontinuity without changing `M.bellmanOp`, keeping `J^*` in the closed
  semicontinuous subspace of `lp (fun _ : S ↦ ℝ) ∞`, where
  `PolishProbabilityMeasuresAndSemianalyticSelection §4.2` extracts the exact (resp. `ε`-optimal)
  Borel stationary policy.
- `exists_positiveModel_valueIterLimit_lt_optimalInfiniteCost` uses absorbing `0`, start `1`
  jumping to `u + 2` at cost `0`, toll state `2 → 0` at cost `1`, and countdown `n + 3 → n + 2` at
  cost `0`: every path from `1` pays `1`, while `u = k` delays state `2` past step `k`.

*Needs:* §2.2, §3.1, §3.3; PolishProbabilityMeasuresAndSemianalyticSelection §§1.3, 4.1, 4.2;
Mathlib IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed, lowerSemicontinuous_iSup.

**Checks.**

- In `exists_positiveModel_valueIterLimit_lt_optimalInfiniteCost`, `J_∞` fails Bellman's equation
  (`M.bellmanOp J_∞ 1 = 1 ≠ 0 = J_∞ 1`), strictly below the least nonnegative fixed point `J^*`.
- For bounded `(D)` with compact `C` and closed `M.constraint`, `LowerSemicontinuous M.cost`
  implies `IsInfCompact M.constraint M.cost`, so
  `exists_borel_stationary_optimal_of_discountedBounded_infCompact` covers compact control spaces
  without a separate compactness theorem.

## Layer 5: Measurability pathologies — Blackwell's counterexample

### 5.1 Non-Borel analytic projections and Blackwell's counterexample

This section constructs Suslin's diagonal closed subset of the Baire plane with non-Borel analytic
projection and proves Blackwell's counterexample together with its constant-value uniformization
equivalence, demonstrating that universal measurability and semianalyticity are mathematically
indispensable even for bounded, lower semicontinuous, weakly continuous Borel control models.

**Definitions.**

- `baireCylinder`: clopen prefix cylinder `{x : ℕ → ℕ | ∀ i : Fin s.length, x i.1 = s.get i}`.
- `suslinClosedSet` and `suslinAnalyticSet`: Suslin's diagonal closed subset of
  `(ℕ → ℕ) × (ℕ → ℕ)` cut out via `Denumerable.ofNat (List ℕ × List ℕ)` and its first projection
  `Prod.fst '' suslinClosedSet` (Suslin, 1917; Kechris, Thm. 14.2; Bertsekas–Shreve, Prop. 7.37).
- `indicatorIdentityModel`: `BorelControlModel S C` for Borel `B ⊆ S × C` and `α : ℝ≥0` with
  `constraint = Set.univ`, deterministic identity transition `Kernel.deterministic Prod.fst`, and
  `{0, 1}` indicator cost `1_{Bᶜ}` (Blackwell, 1965, Example 2; Bertsekas–Shreve, §§7.6 and 9.1).
- `blackwellModel`: Baire-space specialization
  `indicatorIdentityModel suslinClosedSet isClosed_suslinClosedSet.measurableSet α`.

**Targets.**

1. **Closedness and non-Borel analytic projection** (`isClosed_suslinClosedSet`,
   `analyticSet_and_not_measurableSet_suslinAnalyticSet`, Suslin, 1917; Kechris, Thm. 14.2):
   `suslinClosedSet` is closed in `(ℕ → ℕ) × (ℕ → ℕ)`, and `suslinAnalyticSet` is `AnalyticSet` and
   satisfies `¬ MeasurableSet suslinAnalyticSet`.
2. **Parametric and Baire-space Blackwell pathology** (`indicatorIdentityModel_pathology`,
   `blackwellModel_pathology`, Blackwell, 1965, Example 2; Bertsekas–Shreve, §§7.6 and 9.1): for
   any Borel `B ⊆ S × C` with `¬ MeasurableSet (Prod.fst '' B)` and any `α : ℝ≥0` with `α < 1`
   (in particular `blackwellModel α`, which also satisfies `LowerSemicontinuous M.cost`), the model
   is simultaneously `IsPositiveModel`, `IsDiscountedBoundedModel 1`, and `IsWeaklyContinuousTrans`,
   yet:
   - `M.optimalInfiniteCost` is `IsLowerSemianalytic`, while neither `M.optimalFiniteCost 1 0` nor
     `M.optimalInfiniteCost` is Borel measurable;
   - for every `0 < ε < (1 - (α : ℝ))⁻¹`, NO Borel policy `π : UMPolicy M` (`π.IsBorel`, even
     randomized and history-dependent) satisfies `∀ x, M.infiniteCost π x ≤ M.optimalInfiniteCost x + ε`;
   - there exists an exact optimal deterministic stationary policy measurable for
     `analyticSigmaAlgebra S` (hence universally measurable).
3. **Constant-value Borel uniformization equivalence**
   (`indicatorIdentityModel_exists_borelMarkovPolicy_iff_uniformization`, Blackwell, 1965,
   Example 2): for any Borel `B ⊆ S × C` with `Prod.fst '' B = Set.univ`, `α : ℝ≥0` with `α < 1`,
   and `0 < ε < 1`, `M := indicatorIdentityModel B hB α` has constant optimal cost `0` and an exact
   `analyticSigmaAlgebra S`-measurable optimal stationary policy, while a deterministic Borel
   Markov policy achieves `∀ x, M.infiniteCost … x ≤ (ε : EReal)` iff `B` admits a Borel
   uniformizer `f : S → C` (`∀ x, (x, f x) ∈ B`).

**Proof route.**

- `isClosed_suslinClosedSet` expresses `suslinClosedSetᶜ` as a countable union of open basic
  cylinders. For `analyticSet_and_not_measurableSet_suslinAnalyticSet`, `suslinAnalyticSet` is the
  continuous projection of closed `suslinClosedSet`, hence analytic; if it were Borel, its
  complement would be analytic and hence the projection of a closed set `F`, whose code `z₀ : ℕ → ℕ`
  enumerating basic cylinders inside `Fᶜ` gives `z₀ ∈ suslinAnalyticSetᶜ ↔ z₀ ∈ suslinAnalyticSet`.
- For `indicatorIdentityModel_pathology` and `blackwellModel_pathology`, when `B` is closed,
  `M.cost = 1_{Bᶜ}` is lower semicontinuous. Since transitions keep `x` fixed, `J_1^*(x) = 1_{(Prod.fst '' B)ᶜ}(x)`
  and `J^*(x) = (1 - (α : ℝ))⁻¹ · 1_{(Prod.fst '' B)ᶜ}(x)` (including `α = 0`, where `0^0 = 1`),
  making `{x | J^*(x) < (1 - α)⁻¹ / 2} = Prod.fst '' B` non-Borel. Applying
  `IsLowerSemianalytic.exists_analyticSigmaAlgebra_measurable_eps_optimal`
  (`PolishProbabilityMeasuresAndSemianalyticSelection §4.1`) to `M.cost` with `ε = 1 / 2` gives an
  exact `analyticSigmaAlgebra S`-measurable stationary optimal policy. If any `π : UMPolicy M` with
  `π.IsBorel` were `ε`-optimal for `0 < ε < (1 - (α : ℝ))⁻¹`, then
  `trajMeasure_eq_kernelTrajMeasure_of_isBorel` (§1.3) and `Kernel.traj` would make
  `x ↦ M.infiniteCost π x` Borel measurable, forcing
  `Prod.fst '' B = {x | M.infiniteCost π x ≤ (ε : EReal)}` to be Borel.
- In `indicatorIdentityModel_exists_borelMarkovPolicy_iff_uniformization`, any deterministic Borel
  Markov policy achieving `≤ ε < 1` must choose `(x, f 0 x) ∈ B` at stage `0` for every `x` (since
  any miss pays `1 > ε` at stage `0`); conversely, repeating a Borel uniformizer `f` pays `0`.

*Needs:* §1.3, §2.1, §3.1, §3.3, §4.1; PolishProbabilityMeasuresAndSemianalyticSelection §§1.3, 2.1,
3.1, 4.1; Mathlib Denumerable, ProbabilityTheory.Kernel.traj, MeasurableSet.analyticSet; Tau Ceti
MeasureTheory.AnalyticSet.exists_measurable_uniformization.

**Checks.**

- `blackwellModel α` satisfies every hypothesis of §4.2
  (`exists_borel_stationary_optimal_of_discountedBounded_infCompact`) except `IsInfCompact`, showing
  that without inf-compactness both Borel measurability of `J^*` and existence of Borel `ε`-optimal
  policies fail; the bound `ε < (1 - (α : ℝ))⁻¹` is sharp because any constant Borel policy achieves
  cost `≤ (1 - (α : ℝ))⁻¹` everywhere.
- Despite admitting no pointwise Borel `ε`-optimal policy for `0 < ε < (1 - α)⁻¹`,
  `blackwellModel α` admits for every fixed initial probability measure `p` a Borel `p`-optimal
  policy by `exists_borel_policy_eq_trajMeasureInit` (§1.3).
- Unlike `indicatorIdentityModel_pathology` (where `M.optimalInfiniteCost` itself is non-Borel),
  instantiating `indicatorIdentityModel_exists_borelMarkovPolicy_iff_uniformization` on a Borel set
  `B ⊆ (ℕ → ℕ) × (ℕ → ℕ)` with full projection admitting no Borel uniformizer (Blackwell, 1965,
  Example 2; Kechris, Thm. 18.17) yields a Borel control model whose optimal cost
  `M.optimalInfiniteCost ≡ 0` is constant and Borel measurable yet admits no deterministic Borel
  Markov `ε`-optimal policy for `0 < ε < 1`; stating the equivalence for deterministic Borel Markov
  policies gives an elementary stage-`0` proof without invoking measure-section Borel uniformization
  (Kechris, Cor. 18.7).

## Worked examples

1. **Unbounded nonnegative inventory control on Polish spaces (Models `(P)` and `(D)`).** Let
   `S = ℝ` (inventory), `C = [0, ∞)` (order quantity), `M.constraint = {(x, u) | 0 ≤ x + u}`
   (closed), `M.trans (x, u) = (ν : Measure ℝ).map (fun w ↦ x + u - w)` for a demand law
   `ν : ProbabilityMeasure ℝ` (weakly continuous), and `M.cost (x, u) = c · u + h · max (x + u) 0 + p · max (-(x + u)) 0`
   with `c > 0, h > 0, p > 0` (continuous, nonnegative, coercive in `u`, with finite one-stage
   feasible cost). Then `M` satisfies `IsPositiveModel`, `IsInfCompact M.constraint M.cost`, and
   one-stage finite feasibility, so §4.2 (`exists_borel_stationary_optimal_of_pos_infCompact`) proves
   that value iteration `T^k(0)` converges upward to a lower semicontinuous `J^*` and yields an
   exact Borel-measurable deterministic stationary optimal ordering rule (and under `α < 1` with
   finite first demand moment, `w(x) = 1 + |x|` also places `M` in `IsWeightedDiscountedModel`).
2. **Unbounded negative total-cost stopping on Polish spaces (Model `(N)`).** Let `S = ℝ × Bool`
   with absorbing `(x, false)`, `C = Bool`, `α = 1`, `M.cost ((x, true), true) = -f x` for a
   nonnegative lower semicontinuous reward `f : ℝ → [0, ∞]` (stopping) and `0` for continuing under
   a Borel Markov kernel `q : Kernel ℝ ℝ`. Then `M.IsNegativeModel` holds; by §3.2, value iteration
   `T^k(0) ↓ J^*` converges unconditionally, `J^*` is lower semianalytic and solves
   `M.bellmanOp J^* = J^*`, a stationary stopping rule `μ` is optimal iff `M.bellmanOp J_μ = J_μ`,
   and §4.1 constructs universally measurable semi-Markov `ε`-optimal stopping rules everywhere even
   when no optimal stopping rule exists.

## Downstream consumers

- **Partially observed Markov decision processes (POMDPs) and belief-state control:** reducing a
  partially observed Borel control problem to a completely observed control problem on the Polish
  belief space `ProbabilityMeasure S` (from
  [PolishProbabilityMeasuresAndSemianalyticSelection](../PolishProbabilityMeasuresAndSemianalyticSelection/README.md))
  consumes `BorelControlModel`, finite- and infinite-horizon Bellman recursions, and exact Borel
  stationary selection under weak continuity and inf-compactness (Bertsekas–Shreve, Ch. 10).
- **Average-cost Borel MDPs and vanishing-discount methods:** proving average-cost optimality
  equations and inequalities via the vanishing-discount limit `α ↑ 1` consumes the discounted Borel
  value function, lower semicontinuity, and Borel stationary optimal policies of §§3.3 and 4.2.
- **Zero-sum Borel stochastic games and risk-sensitive control:** Borel-space Shapley operators and
  multiplicative / risk-sensitive dynamic programming build directly on the universally measurable
  policy hierarchy, trajectory laws, and strategic-measure analyticity of Layers 1 and 3.
- **Stochastic shortest path and transient undiscounted control:** positive and negative
  undiscounted (`α = 1`) total-cost problems on uncountable state spaces consume Models `(P)` and
  `(N)` directly from §§3.1–3.2 and Layer 4.

## Scope and ownership

This roadmap is complete when every target in Layers 1–5 is proved in Tau Ceti at the stated
generality, every owned definition and structure carries its stated API and instances, and every
target theorem in `Suggested.lean` is discharged without `sorry`.

**Owned here.**

- **Layer 1 (§§1.1–1.3):** Borel stochastic control models, domain-restricted cost extension,
  one-step Bellman and evaluation operators, the nested universally measurable policy hierarchy and
  Borel predicate, universally measurable trajectory laws, extended finite- and infinite-horizon
  cost functionals, Fubini well-posedness conditions, and Borel almost-everywhere policy realization.
- **Layer 2 (§§2.1–2.3):** Finite-horizon Bellman recursion and deterministic Markov sufficiency,
  universally measurable Markov and semi-Markov `ε`-optimal and exact optimal policy theorems
  (Bertsekas–Shreve, Props. 8.2–8.5), weakly continuous semicontinuous and inf-compact Borel Markov
  policy theorems (Props. 8.6–8.7), and the countable-state discrete MDP verification bridge.
- **Layer 3 (§§3.1–3.3):** Strategic-measure analyticity, infinite-horizon positive `(P)`, negative
  `(N)`, and bounded or weighted-norm discounted `(D)` models, Bellman optimality equations,
  extremal and unique fixed-point characterizations, dual stationary optimality criteria, pointwise
  lower-semianalytic limit closure, and the infinite-horizon discrete MDP bridge.
- **Layer 4 (§§4.1–4.2):** Infinite-horizon universally measurable Markov, semi-Markov, and
  stationary `ε`-optimal policies across `(P)`, `(N)`, and `(D)` (Props. 9.19–9.20), finite-horizon
  sublevel compactness and value-iteration convergence in `(P)` (Prop. 9.17), exact and `ε`-optimal
  Borel stationary policies in semicontinuous `(P)` and `(D)`, and the non-compact `(P)`
  value-iteration failure counterexample.
- **Layer 5 (§5.1):** Suslin's diagonal closed subset of the Baire plane with non-Borel analytic
  projection, Blackwell's parametric and Baire-space measurability pathology, and Blackwell's
  constant-value Borel uniformization equivalence.

**Not owned here.**

- **Measure-theoretic and descriptive prerequisites:** Polish probability-measure spaces,
  measure-valued disintegration, `erealUpperAdd`, `erealIntegral`, `universallyMeasurableSpace`,
  `analyticSigmaAlgebra`, `UMKernel`, `umTrajMeasure`, `IsLowerSemianalytic`, `partialInf`,
  `bellmanInf`, `IsInfCompact`, and all measurable selection theorems belong to
  [PolishProbabilityMeasuresAndSemianalyticSelection](../PolishProbabilityMeasuresAndSemianalyticSelection/README.md)
  and are consumed directly without duplication.
- **Countable-state MDPs and reinforcement learning:** Policy iteration, finite-state linear
  programming, asynchronous stochastic approximation, Q-learning, and TD(0) on countable state
  spaces with finite actions belong to
  [MarkovDecisionProcesses](../MarkovDecisionProcesses/README.md).
- **Continuous-time control, optimal stopping, and LQR:** Continuous-time deterministic control and
  viscosity solutions of Hamilton–Jacobi–Bellman equations belong to
  [OptimalControlAndHamiltonJacobi](../OptimalControlAndHamiltonJacobi/README.md); filtered Snell
  envelopes, the secretary problem, and prophet inequalities belong to
  [OptimalStopping](../OptimalStopping/README.md); matrix Riccati recursions and discrete-time LQR
  belong to [LinearQuadraticControl](../LinearQuadraticControl/README.md).
- **Partially observed models, average-cost criteria, and stochastic games:** POMDP belief-state
  reductions (Bertsekas–Shreve, Ch. 10), long-run average-cost MDPs, and two-player zero-sum
  stochastic games lie outside this roadmap.

## Exact supplier contracts

### From PolishProbabilityMeasuresAndSemianalyticSelection

- **Layer 1 (§§1.1–1.3):** `instPolishSpaceProbabilityMeasure`,
  `instStandardBorelSpaceProbabilityMeasure`, `condProbabilityMeasure`, `erealUpperAdd`,
  `erealIntegral`, `erealIntegral_coe_eq_integral`, `erealIntegral_upperAdd`,
  `measurable_erealIntegral_probabilityMeasure_prod`,
  `lowerSemicontinuous_erealIntegral_probabilityMeasure_prod_of_bddBelow`,
  `upperSemicontinuous_erealIntegral_probabilityMeasure_prod_of_bddAbove`.
- **Layer 2 (§§2.1–2.3):** `universallyMeasurableSpace`, `UniversallyMeasurable`,
  `analyticSigmaAlgebra`, `le_universallyMeasurableSpace`, `universalExtension`,
  `instIsProbabilityMeasure_universalExtension`, `analyticSigmaAlgebra_le_universallyMeasurableSpace`,
  `universallyMeasurable_iff_measurable_universallyMeasurableSpace`, `UMKernel`, `UMKernel.eval`,
  `UMKernel.umComp`, `UMKernel.umCompProd`, `UMKernel.instIsMarkovKernelUmCompProd`,
  `lintegral_universalCompProd`, `erealIntegral_universalCompProd`, `measurable_umTrajFun`,
  `umTrajMeasure`, `umTraj_map_frestrictLe`, `eq_umTraj`, `isProbabilityMeasure_umTrajMeasure`,
  `exists_borel_trajMeasure_eq_universalTrajMeasure`.
- **Layer 3 (§§3.1–3.3):** `IsLowerSemianalytic`, `Measurable.isLowerSemianalytic`,
  `IsLowerSemianalytic.universallyMeasurable`, `IsLowerSemianalytic.iInf`,
  `IsLowerSemianalytic.iSup`, `isLowerSemianalytic_erealUpperAdd`,
  `IsLowerSemianalytic.const_mul_of_nonneg`, `partialInf`, `isLowerSemianalytic_partialInf`,
  `AnalyticSet.analyticSet_setOf_probabilityMeasure_le`,
  `IsLowerSemianalytic.erealIntegral_probabilityMeasure_prod`,
  `IsLowerSemianalytic.erealIntegral_kernel`.
- **Layer 4 (§§4.1–4.2):** `attainmentSet`, `bellmanInf`,
  `IsLowerSemianalytic.exists_analyticSigmaAlgebra_measurable_eps_optimal`,
  `IsLowerSemianalytic.bellmanInf_and_exists_policy`, `IsInfCompact`,
  `IsInfCompact.exists_measurable_minimizer`,
  `LowerSemicontinuous.exists_measurable_minimizer_of_compactSpace`,
  `UpperSemicontinuous.exists_measurable_eps_optimal_of_isOpen`.

### From Mathlib

- **Polish, Borel, analytic, compactness, semicontinuity, and enumerability**
  (`Mathlib/Topology/MetricSpace/Polish.lean`,
  `Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean`,
  `Mathlib/MeasureTheory/Constructions/Polish/Basic.lean`,
  `Mathlib/Topology/Compactness/Compact.lean`, `Mathlib/Topology/Semicontinuity/Basic.lean`,
  `Mathlib/Basic/Denumerable.lean`): `PolishSpace`, `BorelSpace`, `MeasureTheory.AnalyticSet`,
  `MeasurableSet.analyticSet`,
  `IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed`, `lowerSemicontinuous_iSup`,
  `Denumerable`, `Denumerable.ofNat`.
- **Measures, Giry monad, kernels, and Ionescu–Tulcea**
  (`Mathlib/MeasureTheory/Measure/Dirac/Def.lean`, `Mathlib/MeasureTheory/Measure/GiryMonad.lean`,
  `Mathlib/MeasureTheory/Measure/MeasureSpaceDef.lean`, `Mathlib/MeasureTheory/Measure/Trim.lean`,
  `Mathlib/MeasureTheory/Measure/ProbabilityMeasure.lean`, `Mathlib/Probability/Kernel/Defs.lean`,
  `Mathlib/Probability/Kernel/Basic.lean`,
  `Mathlib/Probability/Kernel/Composition/{MapComap,CompProd,MeasureCompProd}.lean`,
  `Mathlib/Probability/Kernel/IonescuTulcea/Traj.lean`): `MeasureTheory.Measure.dirac`,
  `MeasureTheory.Measure.measurable_dirac`, `MeasureTheory.toMeasurable`,
  `MeasureTheory.Measure.trim`, `MeasureTheory.trim_measurableSet_eq`,
  `MeasureTheory.ProbabilityMeasure`, `ProbabilityTheory.Kernel`,
  `ProbabilityTheory.IsMarkovKernel`, `ProbabilityTheory.Kernel.deterministic`,
  `ProbabilityTheory.Kernel.comap`, `ProbabilityTheory.Kernel.compProd`,
  `MeasureTheory.Measure.compProd`, `ProbabilityTheory.Kernel.traj`,
  `ProbabilityTheory.Kernel.trajMeasure`.
- **Banach spaces, completeness, and contractions** (`Mathlib/Analysis/Normed/Lp/lpSpace.lean`,
  `Mathlib/Topology/UniformSpace/{Cauchy,UniformEmbedding}.lean`,
  `Mathlib/Topology/MetricSpace/Contracting.lean`): `lp`, `Memℓp`, `CompleteSpace`,
  `IsClosed.completeSpace_coe`, `ContractingWith`, `ContractingWith.fixedPoint`.

### From Tau Ceti

- **PMF and probability-measure kernels** (`TauCeti/Probability/Kernel/PMF.lean`,
  `TauCeti/Probability/Kernel/ProbabilityMeasure.lean`): `ProbabilityTheory.Kernel.ofPMF`,
  `ProbabilityTheory.Kernel.probabilityMeasure`.
- **Analytic set operations and uniformization**
  (`TauCeti/MeasureTheory/Constructions/Polish/Analytic.lean`,
  `TauCeti/MeasureTheory/MeasurableSpace/Uniformization.lean`):
  `MeasureTheory.AnalyticSet.inter`, `MeasureTheory.AnalyticSet.union`,
  `MeasureTheory.AnalyticSet.exists_measurable_uniformization`.
- **Discrete Markov decision processes (verification bridge targets)**
  (`TauCeti/Probability/MDP/{Basic,Bellman,FiniteHorizon,HistoryPolicy,Return,Trajectory}.lean`):
  `TauCeti.MDP`, `TauCeti.HistoryPolicy`, `TauCeti.HistoryPolicy.trajLaw`,
  `TauCeti.MDP.finiteReturn`, `TauCeti.MDP.expectedReturn`, `TauCeti.MDP.bellman`,
  `TauCeti.MDP.optimalValue`, `TauCeti.MDP.finiteReturn_zero`.

## References

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete-Time Case*,
  Mathematics in Science and Engineering, vol. 139, Academic Press, New York, 1978 (reprinted by
  Athena Scientific, Belmont, MA, 1996). Used: Chs. 3–6 (positive and negative dynamic programming
  foundations); Ch. 7 (Prop. 7.37, §7.6, Prop. 7.46, Lem. 7.30, Props. 7.47–7.48, Prop. 7.50);
  Ch. 8 — §8.1 (model, policies, cost functionals, Prop. 8.1), §8.2 (Props. 8.2–8.5, Cor. 8.3.1),
  §8.3 (Props. 8.6–8.7); Ch. 9 — §§9.1–9.3 (infinite-horizon models `(P)`, `(N)`, `(D)`, Prop. 9.1,
  strategic measures Props. 9.3–9.5), §9.4 (Props. 9.8, 9.10–9.13, Cor. 9.12.1), §9.5 (Props. 9.14,
  9.17, value-iteration counterexample), §9.6 (Props. 9.19–9.20).
- D. Blackwell, *Discounted dynamic programming*, Annals of Mathematical Statistics **36** (1965),
  no. 1, 226–235. Used: §2 and Example 2, pp. 227–233 (non-Borel optimal value, non-existence of
  Borel `ε`-optimal policies, and constant-value uniformization equivalence).
- E. A. Feinberg, P. O. Kasyanov, and N. V. Zadoianchuk, *Average cost Markov decision processes
  with weakly continuous transition probabilities*, Mathematics of Operations Research **37**
  (2012), no. 4, 591–607. Used: Thm. 2.1, pp. 594–595 (`K`-inf-compactness and Borel selectors).
- O. Hernández-Lerma and J. B. Lasserre, *Further Topics on Discrete-Time Markov Control Processes*,
  Applications of Mathematics, vol. 42, Springer-Verlag, New York, 1999. Used: §8.3, pp. 45–53
  (weighted-norm contracting discounted Borel models).
- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics, vol. 156,
  Springer-Verlag, New York, 1995. Used: Thm. 14.2, p. 85 (universal analytic set and non-Borel
  projection of a closed set in `(ℕ → ℕ)²`); Cor. 18.7 and Thm. 18.17, pp. 122–127 (measure-section
  uniformization and Borel sets without Borel uniformization); §22.B (inseparable disjoint
  coanalytic sets).
- D. Ornstein, *On the existence of stationary optimal strategies*, Proceedings of the American
  Mathematical Society **20** (1969), no. 2, 563–569. Used: pp. 563–569 (non-existence of additive
  `ε`-optimal deterministic stationary strategies in unbounded negative-cost models).
- S. E. Shreve and D. P. Bertsekas, *Universally measurable policies in dynamic programming*,
  Mathematics of Operations Research **4** (1979), no. 1, 15–30. Used: §§3–5, pp. 18–29 (infinite-
  horizon universally measurable dynamic programming).
- R. E. Strauch, *Negative dynamic programming*, Annals of Mathematical Statistics **37** (1966),
  no. 4, 871–890. Used: §§4–8, Thms. 7.1 and 8.1 (positive/negative models, semi-Markov and
  `p`-Markov policies, and failure of value iteration without compactness).
- M. Suslin, *Sur une définition des ensembles mesurables B sans nombres transfinis*, Comptes
  Rendus Hebdomadaires des Séances de l'Académie des Sciences **164** (1917), 88–91. Used:
  existence of an analytic non-Borel set.
- J. Wessels, *Markov programming by successive approximations with respect to weighted supremum
  norms*, Journal of Mathematical Analysis and Applications **58** (1977), no. 2, 326–335. Used:
  Thms. 2.1–2.3, pp. 328–332 (weighted-norm contraction for discounted models).
