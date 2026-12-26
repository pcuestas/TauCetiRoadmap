# Roadmap: essential supremum, L⁰ lattice completeness, and infinite-horizon Snell envelopes

**Summary.** Given an arbitrary—possibly uncountable—family of measurable functions on a
σ-finite measure space, the pointwise supremum can fail to be measurable and depends on the choice
of representatives within almost-everywhere equivalence classes. The *essential supremum* resolves
both obstructions: it is the least almost-everywhere measurable upper bound in the
almost-everywhere pointwise order, unique up to a null set, and always attained almost everywhere
by a countable subfamily. This construction makes the space of equivalence classes of measurable
functions into a complete lattice for extended-real and extended-nonnegative values, and a
Dedekind-complete (conditionally complete) lattice for real values and for every Lebesgue space
Lᵖ (0 ≤ p ≤ ∞), including L^∞. When a family is upward-directed—or closed under measurable
pasting along a sub-σ-algebra—the essential supremum is realized as the almost-everywhere limit of
a monotone sequence drawn from the family, which yields monotone convergence, uncountable-net
Fatou and dominated convergence, exact commutation with conditional expectation, the dynamic
programming tower law, and the infinite-horizon discrete-time Snell envelope and optimal stopping
theorems. Headline theorems:

- *Existence, countable realization, and sub-σ-algebra measurability.* On a σ-finite measure space,
  every family of almost-everywhere measurable functions valued in a second-countable complete
  linear order (such as [0, ∞] or [−∞, ∞]), and every nonempty almost-everywhere bounded-above
  family in a second-countable conditionally complete linear order (such as ℝ), admits a
  measurable essential supremum that agrees almost everywhere with the pointwise supremum of a
  countable subfamily. When every member is measurable with respect to a sub-σ-algebra, the
  canonical representative preserves sub-σ-algebra measurability unconditionally. Replacing the
  reference measure by an absolutely continuous σ-finite measure preserves the family essential
  supremum almost everywhere, and its scalar essential supremum equals the supremum of the scalar
  essential suprema of its members.
- *Complete and Dedekind-complete lattices on L⁰ and Lᵖ (0 ≤ p ≤ ∞).* On a σ-finite measure
  space, the almost-everywhere quotient spaces of [0, ∞]- and [−∞, ∞]-valued random variables
  are complete lattices with the countable supremum property and frame/coframe distributivity (while
  failing complete distributivity on atomless spaces). The real random-variable quotient and every
  real Lebesgue space Lᵖ (0 ≤ p ≤ ∞, including L^∞) are Dedekind-complete lattices in which
  every nonempty order-bounded subset attains its supremum on a countable subset; in L^∞, the
  norm of the supremum of a nonnegative order-bounded family equals the supremum of the norms. On a
  finite measure space, monotone order-bounded sequences converge in the metric of convergence in
  measure to their lattice supremum.
- *Directed families, measurable pasting, and net convergence.* Every upward-directed family admits
  an almost-everywhere nondecreasing sequence converging almost everywhere (and in measure on a
  finite measure space) to its essential supremum. Closure under measurable pasting along a
  sub-σ-algebra turns sub-σ-algebra-measurable families into lattice-closed directed families;
  closing a family under binary pasting trees or finite suprema leaves the essential supremum
  unchanged. Lower Lebesgue integrals and Bochner integrals commute with essential suprema of
  upward-directed families, and essential limit infima and suprema along arbitrary filters satisfy
  Fatou's lemma and L¹/Bochner dominated convergence for uncountable nets.
- *Commutation with conditional expectation and dynamic programming.* Conditional expectation is
  super-additive under arbitrary essential suprema and commutes exactly with essential suprema of
  upward-directed families—for extended-nonnegative conditional expectations, regular conditional
  probability kernels on standard Borel spaces, Bochner conditional expectations, and relative
  conditional expectations on σ-integrable families (including L^∞ on infinite σ-finite spaces).
  If a family is closed under pasting along a finer sub-σ-algebra, its conditional expectations are
  upward-directed and satisfy the dynamic programming tower law for iterated essential suprema.
- *Infinite-horizon discrete-time Snell envelopes and optimal stopping.* For an adapted integrable
  real reward process on a discrete filtration, the essential supremum over bounded stopping times
  from time n onward is the least supermartingale dominating the reward, satisfies the
  Wald–Bellman equation, and is the monotone almost-everywhere and L¹ limit of finite-horizon
  Snell envelopes as the horizon tends to infinity. Its Doob compensator is flat before the first
  meeting time, yielding the stopped martingale property, almost-sure finiteness of ε-optimal
  hitting times, inheritance of class (D), and ε-optimality. Under class (D) and upper
  semicontinuity at infinity, the first meeting time is optimal over extended stopping times; an
  almost-surely finite optimal stopping time exists if and only if the first meeting time is almost
  surely finite (in which case it is least), and optimality is characterized by hitting the reward
  while keeping the stopped envelope a martingale. Under an integrable upper majorant and
  almost-sure decay to −∞, the first meeting time is almost surely finite and optimal over all
  integrable almost-surely finite stopping times.

Mathlib provides σ-finite measure spaces, single-function scalar essential suprema, the
almost-everywhere function quotient and Lᵖ lattices, nonnegative and Bochner conditional
expectations, regular conditional kernels, discrete filtrations, hitting times, and Doob
decomposition. Tau Ceti builds the metric random-variable space L⁰, order lemmas on Lᵖ,
relative conditional expectations with sequential conditional convergence, class (D) over bounded
stopping times, supermartingale optional sampling, and finite-horizon optimal stopping.
[OptimalStopping](../OptimalStopping/README.md) supplies the finite-horizon backward-induction
Snell envelope that this roadmap approximates monotonically as the horizon tends to infinity, while
[DiscreteTimeFinance](../DiscreteTimeFinance/README.md),
[GeneralTheoryOfProcesses](../GeneralTheoryOfProcesses/README.md),
[SemimartingaleIntegration](../SemimartingaleIntegration/README.md),
[RiskMeasures](../RiskMeasures/README.md), and [BochnerSpaces](../BochnerSpaces/README.md) are
cleanly separated neighbors or downstream consumers of order completeness and dynamic programming.

Layer 1 builds the polymorphic function-level essential supremum and infimum, countable realization,
sub-σ-algebra measurability preservation, scalar interchange, and algebraic/casting laws. Layer 2
lifts these to complete and Dedekind-complete lattice instances on the almost-everywhere function
quotient, L⁰, and Lᵖ (0 ≤ p ≤ ∞, including L^∞). Layer 3 develops monotone realizing sequences,
measurable pasting, directed monotone convergence, and uncountable-net Fatou and dominated
convergence. Layer 4 establishes conditional expectation inequalities, exact directed commutation,
pasting stability, and the dynamic programming tower law. Layer 5 applies the preceding layers to
construct and analyze the infinite-horizon discrete-time Snell envelopes and prove Neveu's and
Ferguson's optimal stopping theorems.

## Conventions

- **Measure space and σ-finiteness.** `(α, m0, μ)` is a measurable space with `[SigmaFinite μ]`.
  When a sub-σ-algebra `m : MeasurableSpace α` appears alongside `m0`, `m` is bound before
  `[m0 : MeasurableSpace α]` so typeclass synthesis resolves `Measure α` against `m0` and
  `μ.trim hm` against `m` for `hm : m ≤ m0`.
- **Order codomains.** Function-level constructions work over a second-countable order-topological
  Borel space `β` carrying `[ConditionallyCompleteLinearOrder β]` (covering `ℝ`, `ℝ≥0`) or
  `[CompleteLinearOrder β]` (covering `ℝ≥0∞`, `EReal`). For bounded-above families in a
  conditionally complete order, countable suprema are formed as `sSup ((X · ω) '' J)` with
  `J.Nonempty` rather than `⨆ j ∈ J, X j ω`, avoiding `ℝ`'s `sSup ∅ = 0` clamp on negative values.
- **Quotient carriers and scoped instances.** Mathlib's `α →ₘ[μ] β` (`MeasureTheory.AEEqFun`),
  Tau Ceti's wrapper `TauCeti.L0 E μ`, and `MeasureTheory.Lp ℝ p μ` (`p : ℝ≥0∞`) already carry
  `Lattice` instances. All `CompleteLattice` and `ConditionallyCompleteLattice` instances in
  Layer 2 are declared as `scoped instance`s extending those existing `Lattice` instances
  definitionally (zero binary `⊔`/`⊓` diamonds, zero global `[SigmaFinite μ]` typeclass search
  overhead on non-σ-finite spaces), with uniform `0` junk value on empty or unbounded subsets of
  real spaces.
- **Conditional expectations.** `μ⁻[X | m]` denotes Mathlib's `MeasureTheory.condLExp` (`ℝ≥0∞`),
  `μ[X | m]` denotes Bochner `MeasureTheory.condExp` (`ℝ`, returning `0` on non-integrable inputs),
  `ProbabilityTheory.condExpKernel μ m` is the regular conditional kernel on standard Borel finite
  measure spaces, and `TauCeti.IsRelativeCondExp hm μ f g` handles `m`-`σ`-integrable families
  (including `Lp ℝ ∞ μ` on infinite σ-finite spaces).
- **Discrete filtrations and stopping times.** Layer 5 works on a filtration
  `𝓕 : Filtration ℕ m0` with `[SigmaFinite μ] [SigmaFiniteFiltration μ 𝓕]` for structural results
  and `[IsFiniteMeasure μ]` for uniform integrability, class `(D)`, and optimal stopping. Stopping
  times are `τ : Ω → WithTop ℕ` with `IsStoppingTime 𝓕 τ`; no completeness of `𝓕` is assumed.

## Layer 1: Essential supremum and infimum of arbitrary families

### 1.1 Existence, uniqueness, and countable realizing subfamilies

Define the relational specifications `IsEssSup μ X M` and `IsEssInf μ X M` for an arbitrary family
`X : ι → α → β` valued in a measurable preorder: `M` is `μ`-a.e. measurable, bounds every `X i`
`μ`-a.e., and is the extremum among all `μ`-a.e. measurable bounds. Prove:

1. **Uniqueness, congruence, and degenerate cases**: `IsEssSup.ae_eq`, `IsEssInf.ae_eq`,
   `isEssSup_congr_ae`, `isEssInf_congr_ae`, `isEssSup_empty`, `isEssInf_empty`, and
   `isEssSup_unique`.
2. **Countable families without σ-finiteness**: `isEssSup_iSup_of_countable`,
   `isEssInf_iInf_of_countable`, and `isEssSup_ciSup_of_countable` (for nonempty bounded-above
   countable families in conditionally complete linear orders).
3. **Countable superlevel and sublevel covers on σ-finite spaces**:
   `exists_countable_superlevel_cover` and `exists_countable_sublevel_cover`: for any family
   `f : ι → α → β` of measurable functions into a second-countable Borel linear order on
   `[SigmaFinite μ]`, there exists a countable subset `J : Set ι` (nonempty when `Nonempty ι`)
   such that `{ω | u < f i ω} ≤ᵐ[μ] ⋃ j ∈ J, {ω | u < f j ω}` (resp. `{ω | f i ω < u}`) for every
   `i : ι` and every `u : β`.
4. **Existence and countable realizing subfamilies** (Neveu, Proposition VI-1-1, pp. 121–122;
   Föllmer–Schied, Theorem A.37, pp. 521–522; Dellacherie–Meyer, Vol. A, Ch. II, §39):
   - In complete linear orders: `exists_countable_isEssSup` and `exists_countable_isEssInf`, with
     explicit specializations `exists_countable_isEssSup_ennreal` (`ℝ≥0∞`) and
     `exists_countable_isEssSup_ereal` (`EReal`).
   - In conditionally complete linear orders (including `ℝ`):
     `exists_countable_isEssSup_of_bddAbove`, `exists_countable_isEssInf_of_bddBelow`, and
     `exists_countable_isEssSup_real`, producing a countable nonempty `J` with
     `M =ᵐ[μ] fun ω ↦ sSup ((fun j ↦ X j ω) '' J)` (resp. `sInf`) with no measurability hypothesis
     on the witnessing bound `Y`.
5. **Non-measurable bound elimination**: `IsEssSup.ae_le_of_forall_ae_le` and
   `IsEssSup.ae_le_of_forall_ae_le_real`: on `[SigmaFinite μ]`, an essential supremum lies `μ`-a.e.
   below every upper bound `Z`, even when `Z` is not measurable.

**Route.** Let `D` be a countable dense subset of `β` union the endpoints of any adjacent order
gaps (`TopologicalSpace.exists_countable_dense` together with the countable set of jumps of a
second-countable linear order), so `u < v` implies `∃ d ∈ D, u ≤ d ∧ d < v` or `u < d ∧ d ≤ v`.
For each `d ∈ D`, apply `MeasureTheory.Measure.exists_ae_subset_biUnion_countable` to the family of
measurable superlevel sets `{ω | d < f i ω}` (and `{ω | d ≤ f i ω}` at jump points), obtaining a
countable index set `J_d`. Taking `J := ⋃ d ∈ D, J_d` (adding one arbitrary index if `Nonempty ι`)
yields `exists_countable_superlevel_cover`. Measurability of `M ω := sSup ((f · ω) '' J)` follows
from `Measurable.sSup`; `X i ≤ᵐ[μ] M` follows from the superlevel cover; and for any (possibly
non-measurable) `Z` with `∀ i, X i ≤ᵐ[μ] Z`, countable intersection over `j ∈ J` yields
`M ≤ᵐ[μ] Z`, giving both `IsEssSup` and `IsEssSup.ae_le_of_forall_ae_le`. Dualize via `OrderDual`.

*Needs:* Mathlib `MeasureTheory.Measure.exists_ae_subset_biUnion_countable`, `Measurable.sSup`,
`Measurable.sInf`, `TopologicalSpace.exists_countable_dense`, `AEMeasurable`, `SigmaFinite`.

**Checks.**
- σ-finiteness is necessary: on an uncountable set `α` with counting measure `Measure.count` and
  `X_a = {a}.indicator 1`, every countable subfamily vanishes outside a countable set, whereas
  `1` is a measurable upper bound, so no countable realizing subfamily exists.
- `AEMeasurable (X i) μ` is necessary: if `V ⊆ [0, 1]` is non-measurable with inner Lebesgue
  measure `0` and outer measure `> 0`, `1_V` has no measurable minorant realizing its essential
  supremum in the `L⁰` order.
- On `ℝ` with `X i ≡ -1` and `J ⊂ Set.univ` nonempty, `sSup ((X · ω) '' J) = -1`, whereas
  `⨆ j ∈ J, X j ω` would evaluate to `max (-1) (sSup ∅) = 0`.

### 1.2 Measurable representatives, sub-σ-algebra preservation, and scalar essSup comparison

Construct canonical measurable representatives that preserve exact sub-σ-algebra measurability:

- `measurableRepSup μ f` and `measurableRepInf μ f` leave `f` untouched if `Measurable f`, choose
  `h.mk f` if `h : AEMeasurable f μ`, and default to `sSup ∅` / `sInf ∅` otherwise, with
  `measurable_measurableRepSup` and `measurable_measurableRepInf`.
- `iEssSup μ X` and `iEssInf μ X` apply `sSup ((measurableRepSup μ (X j) ·) '' J)` (resp. `sInf`)
  along the countable cover `J` of §1.1 when `SigmaFinite μ`, and `sSup ∅` / `sInf ∅` otherwise.

Prove:
1. **Unconditional and sub-σ-algebra measurability**: `measurable_iEssSup`, `measurable_iEssInf`,
   `stronglyMeasurable_iEssSup`, `stronglyMeasurable_iEssInf`, `measurable_iEssSup_of_le`,
   `stronglyMeasurable_iEssSup_of_le`, and `measurable_iEssInf_of_le`. In particular, if `m ≤ m0`
   and `∀ i, Measurable[m] (X i)`, then `Measurable[m] (iEssSup μ X)` with **no**
   `[SigmaFinite (μ.trim hm)]` hypothesis.
2. **Specification and universal bounds**: `isEssSup_iEssSup`, `isEssInf_iEssInf`, `le_iEssSup_ae`,
   `iEssSup_ae_le`, `iEssInf_le_ae`, `ae_le_iEssInf`, and their conditionally complete bounded
   counterparts `isEssSup_iEssSup_of_bddAbove`, `isEssInf_iEssInf_of_bddBelow`,
   `le_iEssSup_ae_of_bddAbove`, `iEssSup_ae_le_of_bddAbove`, `iEssInf_le_ae_of_bddBelow`,
   `ae_le_iEssInf_of_bddBelow`.
3. **Stability, reindexing, measure restriction, and absolute continuity**: `iEssSup_congr_ae`,
   `iEssSup_mono_ae`, `Equiv.iEssSup_comp`, `iEssSup_restrict_ae_eq`, and
   `iEssSup_ae_eq_of_absolutelyContinuous` (`iEssSup ν X =ᵐ[ν] iEssSup μ X` whenever `ν ≪ μ` with
   `[SigmaFinite μ] [SigmaFinite ν]`).
4. **Compatibility with countable, finite, and binary suprema**: `iEssSup_ae_eq_iSup`,
   `iEssSup_finset_ae_eq_sup'`, and `iEssSup_bool_ae_eq_sup`.
5. **Interchange with Mathlib's single-function scalar `MeasureTheory.essSup` / `essInf`**:
   `essSup_iEssSup_eq_iSup_essSup` (`essSup (iEssSup μ X) μ = ⨆ i, essSup (X i) μ`) and
   `essInf_iEssInf_eq_iInf_essInf`.

**Route.** Because `measurableRepSup` checks `Measurable[m0] (X i)` first and every `m`-measurable
function is `m0`-measurable via `hm : m ≤ m0`, `f i = X i` identically, so
`Measurable.sSup` with respect to `m` proves `measurable_iEssSup_of_le` directly without trimming
`μ`. For `iEssSup_ae_eq_of_absolutelyContinuous`, take a countable realizing `J` under `μ` from §1.1
and push both `∀ i, X i ≤ᵐ[μ] iEssSup μ X` and `iEssSup μ X =ᵐ[μ] ⨆ j ∈ J, X j` across `ν ≪ μ` to
verify `IsEssSup ν X (iEssSup μ X)`. For `essSup_iEssSup_eq_iSup_essSup`, `X i ≤ᵐ[μ] essSup (X i) μ`
gives `iEssSup μ X ≤ᵐ[μ] fun _ ↦ ⨆ i, essSup (X i) μ` by `iEssSup_ae_le`, and `le_iEssSup_ae`
gives the reverse inequality by `essSup_mono_ae`.

*Needs:* §1.1; Mathlib `Measurable.sSup`, `Measurable.sInf`, `MeasureTheory.essSup`,
`MeasureTheory.essInf`, `ae_le_essSup`, `essSup_mono_ae`, `Measure.AbsolutelyContinuous`.

**Checks.**
- Family `iEssSup` vs scalar `MeasureTheory.essSup` under `ν ≪ μ`: for `μ = volume + Measure.dirac 0`
  and `ν = volume` on `ℝ` with `f = {0}.indicator (1 : ℝ → ℝ≥0∞)`, scalar `essSup f ν = 0 < 1 =
  essSup f μ` is strict, whereas for a family `X`, `iEssSup ν X =ᵐ[ν] iEssSup μ X` holds with
  `ν`-a.e. equality because the `μ`-null sets on which `iEssSup μ X` dominates `X` are `ν`-null and
  the countable realizing set `J` for `μ` still realizes `iEssSup μ X` `ν`-a.e.
- Sub-σ-algebra preservation requires no `SigmaFinite (μ.trim hm)`: on `(ℝ, volume)` with trivial
  `m = ⊥`, `volume.trim bot_le` is not σ-finite, yet `iEssSup volume` of constant functions is
  still `⊥`-measurable.

### 1.3 Algebraic, order-isomorphism, and casting laws

Prove order-isomorphism, negation, translation, scaling, and cross-codomain casting laws for
`iEssSup` and `iEssInf` on `[SigmaFinite μ]`:

1. **Order-isomorphism commutation**: `OrderIso.comp_iEssSup_ae_eq` (`φ (iEssSup μ X ω) =ᵐ[μ]
   iEssSup μ (fun i ω ↦ φ (X i ω))` for any `φ : β ≃o γ` between second-countable complete linear
   orders).
2. **Negation duality**: `iEssSup_neg_ereal` and `iEssSup_neg_real` (for nonempty bounded-below
   real families).
3. **Real arithmetic laws**: `iEssSup_add_const_real`, `iEssSup_add_le_real` (subadditivity),
   `iEssSup_const_smul_of_nonneg` (`c ≥ 0`), and `iEssSup_const_smul_of_nonpos` (`c ≤ 0`, turning
   `iEssSup` into `iEssInf`).
4. **Extended-nonnegative arithmetic laws**: `iEssSup_add_const_ennreal` (under `[Nonempty ι]`),
   `iEssSup_const_mul_ennreal` (all `c : ℝ≥0∞`, including `0` and `∞`), and
   `iEssInf_const_mul_ennreal` (`[Nonempty ι]` and `c ≠ ∞`).
5. **Casting across `ℝ`, `ℝ≥0∞`, and `EReal`**: `ofReal_iEssSup_ae_eq`, `coe_ereal_iEssSup_ae_eq`,
   and `toReal_iEssSup_ennreal_ae_eq` (when bounded above by a `μ`-a.e. finite `Y : α → ℝ≥0∞`).

**Route.** Every identity reduces via §1.1–§1.2 to a countable realizing subfamily `J` (or directly
to the universal property `isEssSup_iEssSup` / `isEssSup_iEssSup_of_bddAbove`) plus the
corresponding pointwise identity for countable suprema/infima in `ℝ`, `ℝ≥0∞`, and `EReal`
(`ENNReal.mul_iSup`, `ENNReal.iSup_add`, and order-continuity/monotonicity of `ENNReal.ofReal`,
`(↑) : ℝ → EReal`, and `ENNReal.toReal`).

*Needs:* §1.1, §1.2; Mathlib `OrderIso`, `ENNReal.mul_iSup`, `ENNReal.mul_iInf`, `ENNReal.ofReal`,
`ENNReal.toReal`, `EReal`.

**Checks.**
- `[Nonempty ι]` is essential in `iEssSup_add_const_ennreal`: for `ι = Empty` and `Z = 1`,
  `iEssSup μ (fun i ↦ X i + Z) = 0 ≠ 1 = iEssSup μ X + Z` on `[NeZero μ]`.
- `c ≠ ∞` is essential in `iEssInf_const_mul_ennreal`: for `X n = fun _ ↦ (n + 1 : ℝ≥0∞)⁻¹`,
  `iEssInf μ X = 0` so `∞ * iEssInf μ X = 0`, whereas `∞ * X n = ∞` for every `n`, giving
  `iEssInf μ (∞ * X) = ∞`.
- The a.e. finite upper bound `Y ω ≠ ∞` is essential in `toReal_iEssSup_ennreal_ae_eq`: for
  `X n = fun _ ↦ (n : ℝ≥0∞)`, `(iEssSup μ X).toReal = ∞.toReal = 0`, whereas
  `iEssSup μ (fun n ↦ (X n).toReal)` is unbounded in `ℝ`.

## Layer 2: Complete and conditionally complete lattice structures on L⁰ and Lᵖ

### 2.1 Complete lattices on ℝ≥0∞- and EReal-valued AEEqFun and TauCeti.L0

Lift Layer 1 to Mathlib's quotient `α →ₘ[μ] β` and Tau Ceti's wrapper `TauCeti.L0 β μ` on a
σ-finite measure space (Fremlin, Vol. 2, 241G, p. 142; Meyer-Nieberg, §1.1):

1. Define the scoped instances `instCompleteLatticeAEEqFunENNReal : CompleteLattice (α →ₘ[μ] ℝ≥0∞)`
   and `instCompleteLatticeAEEqFunEReal : CompleteLattice (α →ₘ[μ] EReal)`, extending
   `AEEqFun.instLattice` definitionally (zero `⊔`/`⊓` diamonds), with `sSup` and `sInf` defined via
   `iEssSup` and `iEssInf`.
2. Define the diamond-free order-isomorphism transport `completeLatticeOfOrderIso`, the wrapper
   order isomorphism `orderIsoL0AEEqFun : TauCeti.L0 E μ ≃o (α →ₘ[μ] E)` via
   `TauCeti.L0.equivAEEqFun` and `TauCeti.L0.le_def`, and the scoped instances
   `instCompleteLatticeL0ENNReal : CompleteLattice (TauCeti.L0 ℝ≥0∞ μ)` and
   `instCompleteLatticeL0EReal : CompleteLattice (TauCeti.L0 EReal μ)` extending
   `TauCeti.L0.instLattice` definitionally.
3. Prove representative and order-separability laws: `coeFn_iSup_aeEqFun_ennreal`,
   `coeFn_iSup_aeEqFun_ereal`, `exists_countable_sSup_eq_biSup_ennreal`,
   `exists_countable_sSup_eq_biSup_ereal`, `toAEEqFun_iSup_l0_ennreal`, and
   `coeFn_iSup_indicator_one` (identifying the measure-algebra supremum of null-measurable set
   indicators).
4. Prove frame and coframe distributivity (`inf_sSup_and_sup_sInf_aeEqFun_ennreal`):
   `f ⊓ sSup s = ⨆ g ∈ s, f ⊓ g` and `f ⊔ sInf s = ⨅ g ∈ s, f ⊔ g`.

**Route.** `isLUB_sSup` and `isGLB_sInf` follow directly from §1.2 and `AEEqFun.coeFn_le` /
`AEEqFun.coeFn_mk`. Order-separability (`exists_countable_sSup_eq_biSup_ennreal`) lifts the
countable realizing subfamily of §1.1; frame and coframe distributivity follow by passing to a
countable realizing subset `t ⊆ s` and applying the complete-linear-order identity
`x ⊓ ⨆ y ∈ t, y = ⨆ y ∈ t, x ⊓ y` pointwise on a conull set.

*Needs:* §1.1, §1.2; Mathlib `AEEqFun`, `AEEqFun.instLattice`, `AEEqFun.coeFn_le`,
`AEEqFun.coeFn_mk`, `CompleteLattice`, `OrderIso`; Tau Ceti `TauCeti.L0`,
`TauCeti.L0.equivAEEqFun`, `TauCeti.L0.instLattice`, `TauCeti.L0.le_def`.

**Checks.**
- `α →ₘ[μ] ℝ≥0∞` is a frame and coframe, but is *not* a `CompleteDistribLattice` on an atomless
  measure space: on `([0, 1], volume)`, let `A_n` be the event that the `n`-th binary digit is `1`
  and set `f_{n, 0} = 1_{A_n}`, `f_{n, 1} = 1_{A_nᶜ}`; then `⨅ n, (f_{n, 0} ⊔ f_{n, 1}) = 1`,
  whereas for every `c : ℕ → Fin 2`, `⨅ n, f_{n, c n} = 0` a.e., so
  `⨆ c, ⨅ n, f_{n, c n} = 0 ≠ 1`.
- On a finite discrete space `Fin k` with counting measure, `Fin k →ₘ[Measure.count] ℝ≥0∞` is
  order-isomorphic to the pointwise complete lattice `Fin k → ℝ≥0∞`.

### 2.2 Conditionally complete lattice on real AEEqFun and TauCeti.L0, and metric convergence

Construct the Dedekind-complete lattice structures on real random variables over `[SigmaFinite μ]`
(Aliprantis–Burkinshaw, Theorem 1.13; Fremlin, Vol. 2, 241G):

1. Define the scoped instance
   `instConditionallyCompleteLatticeAEEqFunReal : ConditionallyCompleteLattice (α →ₘ[μ] ℝ)`,
   extending `AEEqFun.instLattice` definitionally and setting
   `sSup s := if s.Nonempty ∧ BddAbove s then AEEqFun.mk (iEssSup μ ...) ... else 0` (and dually
   for `sInf`), matching `Real`'s `0` convention on empty or unbounded subsets.
2. Define the diamond-free transport `conditionallyCompleteLatticeOfOrderIso` and instantiate the
   scoped instance
   `instConditionallyCompleteLatticeL0Real : ConditionallyCompleteLattice (TauCeti.L0 ℝ μ)` via
   `orderIsoL0AEEqFun`, extending `TauCeti.L0.instLattice` definitionally.
3. Prove characterization, junk-value, and countable realization laws:
   `bddAbove_aeEqFun_real_iff`, `coeFn_sSup_aeEqFun_real`, `csSup_empty_aeEqFun_real`,
   `csSup_of_not_bddAbove_aeEqFun_real`, `exists_countable_sSup_eq_aeEqFun_real`, and
   `toAEEqFun_sSup_l0_real`.
4. Prove order-metric compatibility on finite measure spaces (`tendsto_l0_iSup_of_monotone`):
   every monotone bounded-above sequence `f : ℕ → TauCeti.L0 ℝ μ` converges in `TauCeti.L0`'s
   bounded-integral metric to `⨆ n, f n`.

**Route.** `isLUB_csSup` and `isGLB_csInf` follow from §1.2 (`isEssSup_iEssSup_of_bddAbove`,
`isEssInf_iEssInf_of_bddBelow`) and `AEEqFun.coeFn_le`. In `bddAbove_aeEqFun_real_iff`, if
`∀ f ∈ s, (f : α → ℝ) ≤ᵐ[μ] Y` (with possibly non-measurable `Y`), then either `s = ∅` (bounded by
`0`) or `iEssSup μ` over `s` gives a measurable upper bound in `α →ₘ[μ] ℝ`. For
`tendsto_l0_iSup_of_monotone`, representatives converge `μ`-a.e. to `⨆ n, f n` via
`tendsto_atTop_ciSup`, and `TauCeti.L0.tendsto_of_tendsto_ae` (from
`TauCeti.MeasureTheory.Function.L0.Convergence`) converts a.e. convergence on `[IsFiniteMeasure μ]`
to convergence in the `L⁰` metric.

*Needs:* §1.2, §2.1; Mathlib `ConditionallyCompleteLattice`, `OrderIso`, `tendsto_atTop_ciSup`;
Tau Ceti `TauCeti.L0.instLattice`, `TauCeti.L0.tendsto_of_tendsto_ae`.

**Checks.**
- Global junk-value consistency: if `s ⊆ α →ₘ[μ] ℝ` is unbounded on `[0, 1/2]` and identically `5`
  on `(1/2, 1]`, `¬ BddAbove s` holds and `csSup_of_not_bddAbove_aeEqFun_real` gives `sSup s = 0`
  uniformly across `AEEqFun`, `TauCeti.L0`, and `Lp` (unlike pointwise `EReal.toReal` projection,
  which would return `5 · 1_{(1/2, 1]}`).
- When `μ ≠ 0`, `α →ₘ[μ] ℝ` is not a `CompleteLattice` (`{AEEqFun.const α (n : ℝ) | n : ℕ}` has no
  upper bound); when `μ = 0`, `α →ₘ[0] ℝ` and `TauCeti.L0 ℝ 0` are subsingletons.

### 2.3 Order-completeness (Dedekind completeness) of Lp ℝ p μ and Lp ℝ ∞ μ

Prove that every real Lebesgue space `MeasureTheory.Lp ℝ p μ` (`p : ℝ≥0∞`, including `p = ∞`,
`Lp ℝ ∞ μ`) over `[SigmaFinite μ]` is a Dedekind-complete sublattice of `α →ₘ[μ] ℝ`
(Meyer-Nieberg, Proposition 2.6.1, p. 111; Aliprantis–Burkinshaw, Theorem 4.9; Fremlin, Vol. 2,
243G, p. 157, and Vol. 3, §364):

1. Define the scoped instance
   `instConditionallyCompleteLatticeLpReal [SigmaFinite μ] {p : ℝ≥0∞} : ConditionallyCompleteLattice (Lp ℝ p μ)`,
   extending `MeasureTheory.Lp.instLattice` definitionally and assigning `0` to empty or unbounded
   subsets.
2. Prove order-closed sublattice compatibility and countable realization:
   `coe_sSup_Lp_eq_sSup_image`, `coe_sInf_Lp_eq_sInf_image`, `coeFn_sSup_Lp`, and
   `exists_countable_sSup_Lp`.
3. Prove the `L^∞` characterizations (`p = ∞`): `bddAbove_Lp_top_iff` (`BddAbove s` iff uniformly
   bounded above `μ`-a.e. by a real constant `C`) and `norm_sSup_Lp_top_of_nonneg`
   (`‖sSup s‖ = ⨆ f : s, ‖f.1‖` for nonempty order-bounded `s` of nonnegative elements, showing
   `Lp ℝ ∞ μ` is an abstract `M`-space).

**Route.** Given nonempty `s ⊆ Lp ℝ p μ` bounded above by `g ∈ Lp ℝ p μ`, pick `f₀ ∈ s`. The
`AEEqFun`-supremum `M := sSup (Subtype.val '' s)` satisfies `f₀ ≤ᵐ[μ] M ≤ᵐ[μ] g`, hence
`‖M x‖ ≤ ‖f₀ x‖ + ‖g x‖` `μ`-a.e., so `MemLp.mono'` yields `MemLp M p μ` for every `p : ℝ≥0∞`
(including `p = ∞` and `0 ≤ p < 1`). `bddAbove_Lp_top_iff` uses `memLp_top_const` and
`Lp.coeFn_le`; `norm_sSup_Lp_top_of_nonneg` combines `Lp.norm_def`, `eLpNorm_exponent_top`,
`coeFn_sSup_Lp`, and `essSup_iEssSup_eq_iSup_essSup` (§1.2).

*Needs:* §1.2, §2.2; Mathlib `MeasureTheory.Lp`, `MeasureTheory.Lp.instLattice`, `MemLp.mono'`,
`Lp.mem_Lp_iff_memLp`, `memLp_top_const`, `Lp.norm_def`, `eLpNorm_exponent_top`; Tau Ceti
`MeasureTheory.Lp.exists_isLUB_mem_closure_of_directedOn`.

**Checks.**
- Norm-boundedness does *not* imply `BddAbove` in `Lp ℝ 1 μ`: on `([0, 1], volume)`,
  `f_n = n · 1_{(0, 1/n]}` has `‖f_n‖₁ = 1` for all `n`, yet `iEssSup f ≥ 1 / (2x)` on `(0, 1]`,
  which is not in `L¹`.
- By contrast, in `Lp ℝ ∞ μ`, every norm-bounded set `{f ∈ s | ‖f‖ ≤ C}` satisfies `-C ≤ f ≤ C`
  a.e. (`bddAbove_Lp_top_iff`), so norm-boundedness and order-boundedness coincide in `L^∞`.

## Layer 3: Directed families, measurable pasting, and limit theorems

### 3.1 Monotone realizing sequences for directed families

Prove that every directed family admits a monotone realizing sequence converging almost everywhere
and in measure to its essential extremum (Neveu, Proposition VI-1-1, p. 122; Föllmer–Schied,
Theorem A.37, p. 522):

1. **Complete linear orders**: `exists_seq_monotone_ae_tendsto_iEssSup` (upward-directed
   `Directed (· ≤ᵐ[μ] ·) X`) and `exists_seq_antitone_ae_tendsto_iEssInf` (downward-directed).
2. **Conditionally complete linear orders (including `ℝ`)**:
   `exists_seq_monotone_ae_tendsto_iEssSup_of_bddAbove` (bounded-above upward-directed) and
   `exists_seq_antitone_ae_tendsto_iEssInf_of_bddBelow` (bounded-below downward-directed).
3. **Convergence in measure and in `TauCeti.L0`**: on `[IsFiniteMeasure μ]`,
   `exists_seq_monotone_tendstoInMeasure_iEssSup` (for a bounded-above upward-directed family
   `X : ι → α → ℝ`) and `exists_seq_monotone_tendsto_l0_sSup` (for a nonempty bounded-above
   `DirectedOn (· ≤ ·) s` in `TauCeti.L0 ℝ μ`, yielding a monotone sequence `f : ℕ → TauCeti.L0 ℝ μ`
   in `s` converging in the `L⁰` metric to `sSup s`).

**Route.** Extract a nonempty countable realizing subfamily `J` from §1.1 and enumerate it as
`j : ℕ → ι`. Define `u : ℕ → ι` recursively: `u 0 := j 0`, and given `u n`, choose `u (n + 1)` via
directedness above both `u n` and `j (n + 1)`. Then `X (u n)` is `μ`-a.e. nondecreasing and
sandwiched between `X (j n)` and `iEssSup μ X`, so `tendsto_atTop_iSup` / `tendsto_atTop_ciSup`
gives `μ`-a.e. convergence to `iEssSup μ X`. On `[IsFiniteMeasure μ]`,
`tendstoInMeasure_of_tendsto_ae` and `TauCeti.L0.tendsto_of_tendsto_ae` upgrade this to convergence
in measure and in `TauCeti.L0 ℝ μ`.

*Needs:* §1.1, §1.2, §2.2; Mathlib `Directed`, `DirectedOn`, `Set.Countable.exists_eq_range`,
`tendsto_atTop_iSup`, `tendsto_atTop_ciSup`, `tendstoInMeasure_of_tendsto_ae`; Tau Ceti
`TauCeti.L0.tendsto_of_tendsto_ae`, `TauCeti.MeasureTheory.Function.ConvergenceInMeasure`.

**Checks.**
- Directedness is indispensable: on a two-point space `{0, 1}` with uniform probability,
  `X 0 = (1, 0)` and `X 1 = (0, 1)` have `iEssSup = (1, 1)`, which is not attained by any sequence
  drawn from `{X 0, X 1}`.
- `[Nonempty ι]` is indispensable: there is no sequence `u : ℕ → Empty`.

### 3.2 m-measurable pasting (IsPasteClosedAE), pasting hull (PasteTree), and finite suprema

Define pasting closure and directed hulls without requiring additive structure on `β` (Neveu,
p. 122; Karatzas–Shreve, *Methods of Mathematical Finance*, Appendix D, Definition D.1):

- `IsPasteClosedAE m μ X : Prop`: for every `i, j : ι` and `A` with `MeasurableSet[m] A`, there
  exists `k : ι` with `X k =ᵐ[μ] A.piecewise (X i) (X j)`.
- `PasteTree m ι` (with `instNonemptyPasteTree`) and `PasteTree.eval X`: formal binary decision
  trees over `m`-measurable sets evaluated by iterated `A.piecewise`.
- `finsetSupClosure X`: closure of `X` under nonempty finite pointwise suprema `F.1.sup' F.2`.

Prove:
1. **Indicator-sum equivalence**: `isPasteClosedAE_iff_indicator_add` on any `[AddZeroClass β]`
   (covering `ℝ`, `ℝ≥0∞`, and `EReal`), relating `A.piecewise (X i) (X j)` to
   `A.indicator (X i) + Aᶜ.indicator (X j)`.
2. **Measurability of `PasteTree.eval`**: `PasteTree.measurable_eval` and
   `PasteTree.aemeasurable_eval`.
3. **Lattice and directedness closure from pasting**: `IsPasteClosedAE.exists_ae_eq_sup`,
   `IsPasteClosedAE.exists_ae_eq_inf`, `IsPasteClosedAE.directed_le`, and
   `IsPasteClosedAE.directed_ge` for `m`-a.e. measurable families (`AEMeasurable (X i) (μ.trim hm)`).
4. **Invariance of `iEssSup` under pasting and finite-supremum hulls**:
   `isPasteClosedAE_pasteTree_eval`, `directed_le_pasteTree_eval`, `iEssSup_pasteTree_eval_ae_eq`,
   `iEssSup_pasteTree_eval_real_ae_eq`, `directed_le_finsetSupClosure`,
   `iEssSup_finsetSupClosure_ae_eq`, and `iEssSup_finsetSupClosure_real_ae_eq`.

**Route.** `isPasteClosedAE_iff_indicator_add` follows pointwise from
`Set.indicator_add_compl_eq_piecewise` (which directly identifies
`A.indicator (X i) + Aᶜ.indicator (X j)` with `A.piecewise (X i) (X j)`). Structural induction on
`PasteTree` using `Measurable.piecewise` / `AEMeasurable.piecewise` gives measurability of
`PasteTree.eval` without `[MeasurableAdd₂ β]`. For `IsPasteClosedAE.exists_ae_eq_sup`, replace
`X i, X j` by `m`-measurable representatives `f, g` (`μ.trim hm`-a.e. equal to `X i, X j`), set
`A := {ω | g ω ≤ f ω}` (`MeasurableSet[m] A` by `measurableSet_le`), and apply `hpaste i j hA` to
obtain `X k =ᵐ[μ] A.piecewise (X i) (X j) =ᵐ[μ] X i ⊔ X j`. Invariance of `iEssSup` under
`PasteTree.eval` and `finsetSupClosure` follows because every leaf/singleton lies in the hull and
every pasted or finite-supremum combination lies `μ`-a.e. below `iEssSup μ X`.

*Needs:* §1.2; Mathlib `Set.piecewise`, `Set.indicator_add_compl_eq_piecewise`,
`Measurable.piecewise`, `AEMeasurable.piecewise`, `measurableSet_le`, `Finset.sup'`.

**Checks.**
- `m`-measurability of `X` is essential in `IsPasteClosedAE.directed_le`: if `m = ⊥` (trivial
  σ-algebra), every family `X` is vacuously `IsPasteClosedAE ⊥ μ`, yet non-constant families are
  not upward-directed.
- Defining `IsPasteClosedAE` and `PasteTree.eval` via `Set.piecewise` covers `EReal` directly,
  avoiding `∞ + (-∞) = 0` hazards of additive indicator formulas.

### 3.3 Monotone convergence, uncountable directed-net Fatou, and dominated convergence

Define the filter-indexed essential limit inferior and limit superior for an arbitrary family
`X : ι → α → β` along any filter `l : Filter ι`:

- `essLiminf μ l X := iEssSup μ (fun s : {s : Set ι // s ∈ l} ↦ iEssInf μ (fun i : s.1 ↦ X i.1))`;
- `essLimsup μ l X := iEssInf μ (fun s : {s : Set ι // s ∈ l} ↦ iEssSup μ (fun i : s.1 ↦ X i.1))`.

Prove (Neveu, Proposition VI-1-1, p. 122; Dellacherie–Meyer, Vol. A, Ch. II, §40):
1. **Pointwise agreement on countable indices with countably generated filters**:
   `essLiminf_ae_eq_liminf_of_countable` and `essLimsup_ae_eq_limsup_of_countable` under
   `[Countable ι]` and `[l.IsCountablyGenerated]` (covering `ι = ℕ`, `l = atTop`).
2. **Lebesgue monotone convergence for directed `ℝ≥0∞` families**:
   `lintegral_iEssSup_eq_iSup_lintegral`, `lintegral_iEssInf_le_iInf_lintegral`, and
   `lintegral_iEssInf_eq_iInf_lintegral` (downward-directed with one finite-integral member).
3. **Fatou and reverse Fatou for arbitrary nets**:
   `lintegral_essLiminf_le_liminf_lintegral` and `limsup_lintegral_le_lintegral_essLimsup` (under
   an integrable `ℝ≥0∞` dominating function).
4. **Bochner Beppo Levi for directed real families**:
   `integrable_and_integral_iEssSup_of_directed` (deducing a.e. upper boundedness, integrability of
   `iEssSup μ X`, and `∫ iEssSup μ X ∂μ = ⨆ i, ∫ X i ∂μ`) and the dual
   `integrable_and_integral_iEssInf_of_directed`.
5. **Dominated convergence for uncountable nets in `L¹` and Bochner integrals**:
   `tendsto_eLpNorm_one_of_essLimsup_enorm_sub_ae_eq_zero` and
   `tendsto_integral_of_essLimsup_enorm_sub_ae_eq_zero`.

**Route.** For `lintegral_iEssSup_eq_iSup_lintegral`, take a monotone realizing sequence `u` from
§3.1 and apply `lintegral_iSup_ae`; downward convergence subtracts from `X i₀`. Because the tail
essential infima `s ↦ iEssInf μ (X ∘ Subtype.val)` are upward-directed as `s ∈ l` shrinks (for
`s₁, s₂ ∈ l`, `s₁ ∩ s₂ ∈ l` dominates both), `lintegral_iEssSup_eq_iSup_lintegral` yields
`lintegral_essLiminf_le_liminf_lintegral` for arbitrary filters `l` (and dually reverse Fatou).
For `integrable_and_integral_iEssSup_of_directed`, shift by `X (u 0)` to reduce to nonnegative
monotone convergence (`lintegral_iSup_ae`), proving `∫⁻ (iEssSup - X (u 0)) < ∞` and hence a.e.
finiteness, integrability, and integral commutation. Net dominated convergence applies reverse Fatou
to `‖X i - X_lim‖ₑ ≤ 2 * ‖G‖ₑ`.

*Needs:* §1.2, §1.3, §3.1; Mathlib `lintegral_iSup_ae`, `Filter.IsCountablyGenerated`,
`Filter.liminf`, `Filter.limsup`, `integral_tendsto_of_tendsto_of_monotone`, `eLpNorm`.

**Checks.**
- `[l.IsCountablyGenerated]` is essential in `essLiminf_ae_eq_liminf_of_countable`: on `([0, 1],
  volume)` with `X n = 1_{A_n}` (independent fair binary digits) and `l` a non-principal
  ultrafilter on `ℕ`, every `s ∈ l` is infinite so `iEssInf_{n ∈ s} X n = 0` a.e. and
  `essLiminf μ l X =ᵐ 0`, whereas `Filter.liminf X l ∈ {0, 1}` is symmetric under bit-flip
  `x ↦ 1 - x` and therefore cannot be `0` a.e.
- A finite-integral member is required in `lintegral_iEssInf_eq_iInf_lintegral`: for
  `X n = Set.Ici (n : ℝ).indicator 1` on `(ℝ, volume)`, `∫⁻ X n = ∞` for all `n` while
  `iEssInf volume X = 0`.

## Layer 4: Commutation and dynamic programming with conditional expectations

### 4.1 condLExp sequential/indicator foundations and general inequalities

Establish the missing sequential and indicator primitives for `MeasureTheory.condLExp` (complementing
`TauCeti.MeasureTheory.condLExp_mul_of_measurable_left` and `condLExp_condLExp_of_le`, while
Bochner sequential conditional convergence is already supplied by
`TauCeti.IsRelativeCondExp.ae_monotone_and_tendsto_of_monotone`), together with the general
essential-supremum inequalities for arbitrary families:

1. **`condLExp` sequential and indicator foundations**: `condLExp_iSup_of_monotone`
   (`μ⁻[⨆ n, f n | m] =ᵐ[μ] ⨆ n, μ⁻[f n | m]`), `condLExp_liminf_le` (conditional Fatou for
   `condLExp`), and `condLExp_indicator` (`μ⁻[A.indicator f | m] =ᵐ[μ] A.indicator (μ⁻[f | m])`).
2. **General `condLExp` inequalities**: `iEssSup_condLExp_le_condLExp_iEssSup` and
   `condLExp_iEssInf_le_iEssInf_condLExp`.
3. **General Bochner `condExp` inequalities**: `iEssSup_condExp_le_condExp_iEssSup` and
   `condExp_iEssInf_le_iEssInf_condExp` (assuming integrability of both members and the extremum).
4. **General relative conditional expectation inequality**: `iEssSup_le_of_isRelativeCondExp` for
   `m`-`σ`-integrable families (`TauCeti.SigmaIntegrable`, `TauCeti.IsRelativeCondExp`), covering
   `Lp ℝ ∞ μ` on infinite σ-finite spaces.

**Route.** For `condLExp_iSup_of_monotone`, verify the defining integral identity `ae_eq_condLExp`
on every `m`-measurable set `s` using `setLIntegral_condLExp` and `lintegral_iSup_ae` on both
sides; `condLExp_liminf_le` applies `condLExp_iSup_of_monotone` to the tail infima `⨅ k, f (n + k)`.
`condLExp_indicator` follows directly from `ae_eq_condLExp` (or as the `G = A.indicator 1` case of
`TauCeti.MeasureTheory.condLExp_mul_of_measurable_left`). Each general `iEssSup` inequality applies
monotonicity (`condLExp_mono`, `condExp_mono`, `TauCeti.IsRelativeCondExp.ae_le`) to
`X i ≤ᵐ[μ] iEssSup μ X` and concludes by `iEssSup_ae_le` / `iEssSup_ae_le_of_bddAbove`.

*Needs:* §1.2; Mathlib `MeasureTheory.condLExp`, `ae_eq_condLExp`, `setLIntegral_condLExp`,
`lintegral_iSup_ae`, `MeasureTheory.condExp`, `condExp_mono`; Tau Ceti
`TauCeti.SigmaIntegrable`, `TauCeti.IsRelativeCondExp`, `TauCeti.IsRelativeCondExp.ae_le`,
`TauCeti.MeasureTheory.condLExp_mul_of_measurable_left`.

**Checks.**
- Integrability of `iEssSup μ X` cannot be dropped in `iEssSup_condExp_le_condExp_iEssSup`: if
  `X i ≥ 0` are integrable with `∫ iEssSup μ X = ∞`, then `MeasureTheory.condExp` returns its junk
  value `0`, violating `iEssSup μ (fun i ↦ μ[X i | m]) ≤ᵐ[μ] 0`.
- General inequalities can be strict for non-directed families: for `m = ⊥` on a fair coin flip
  with `X 0 = 1_H`, `X 1 = 1_T`, `iEssSup (μ[X i | ⊥]) = 1/2 < 1 = μ[iEssSup X | ⊥]`.

### 4.2 Exact commutation for directed families (condLExp, condExpKernel, condExp, IsRelativeCondExp)

Prove exact commutation between conditional expectations and `iEssSup` / `iEssInf` for directed
families across all four conditional expectation interfaces:

1. **Extended-nonnegative `condLExp`**: `condLExp_iEssSup_ae_eq` (upward-directed) and
   `condLExp_iEssInf_ae_eq` (downward-directed under `∃ i₀, ∀ᵐ ω ∂μ, μ⁻[X i₀ | m] ω ≠ ∞`).
2. **Regular conditional probability kernel (`ProbabilityTheory.condExpKernel`)**: on
   `[StandardBorelSpace α] [IsFiniteMeasure μ]`, the bridge `condLExp_ae_eq_lintegral_condExpKernel`
   and the kernel commutation theorem `lintegral_condExpKernel_iEssSup_ae_eq`.
3. **Bochner `condExp` (non-redundant split)**:
   - `condExp_iEssSup_ae_eq_of_bddAbove_integral`: assumes `hint : ∀ i, Integrable (X i) μ`,
     `hdir`, and `hbddInt : BddAbove (Set.range fun i ↦ ∫ X i ∂μ)`, deducing
     `Integrable (iEssSup μ X) μ` and commutation.
   - `condExp_iEssSup_ae_eq_of_l1_lowerBound`: assumes only `hX : ∀ i, AEMeasurable (X i) μ`,
     `hdir`, an `L¹` lower bound `W ≤ᵐ[μ] X i`, an upper bound `Y`, and
     `Integrable (iEssSup μ X) μ`, deducing `∀ i, Integrable (X i) μ` and commutation.
   - `condExp_iEssInf_ae_eq_of_bddBelow_integral`: dual for downward-directed integrable families
     with bounded-below integrals.
4. **Relative conditional expectation**: `isRelativeCondExp_iEssSup`, proving
   `TauCeti.IsRelativeCondExp hm μ (iEssSup μ X) (iEssSup μ g)` for upward-directed
   `m`-`σ`-integrable families (covering order-bounded upward-directed families in `Lp ℝ ∞ μ` on
   infinite σ-finite measure spaces).

**Route.** Take a monotone realizing sequence `u` from §3.1. For `condLExp_iEssSup_ae_eq`,
`condLExp_iSup_of_monotone` (§4.1) yields `μ⁻[iEssSup μ X | m] =ᵐ[μ] ⨆ n, μ⁻[X (u n) | m] ≤ᵐ[μ]
iEssSup μ (fun i ↦ μ⁻[X i | m])`, matching §4.1's reverse inequality; `condLExp_iEssInf_ae_eq`
applies `condLExp_add_left` to `X i₀ = (X i₀ - X i) + X i` and cancels `μ⁻[X i₀ | m]` on the
conull set where `μ⁻[X i₀ | m] < ∞`. For `condLExp_ae_eq_lintegral_condExpKernel`, test `ae_eq_condLExp` using
`compProd_trim_condExpKernel` and `lintegral_compProd`. For Bochner `condExp`, §3.3 yields
`Integrable (iEssSup μ X) μ` (or `integrable_of_le_of_le` yields `∀ i, Integrable (X i) μ` from
the sandwich `W ≤ᵐ X i ≤ᵐ iEssSup μ X`), and `TauCeti.IsRelativeCondExp.ae_monotone_and_tendsto_of_monotone`
(specialized via `Integrable.isRelativeCondExp_condExp`) gives `μ[X (u n) | m] ↑ μ[iEssSup μ X | m]`
a.e., proving both Bochner commutation and `isRelativeCondExp_iEssSup` directly.

*Needs:* §3.1, §3.3, §4.1; Mathlib `ProbabilityTheory.condExpKernel`,
`compProd_trim_condExpKernel`, `integrable_of_le_of_le`; Tau Ceti
`TauCeti.IsRelativeCondExp.ae_monotone_and_tendsto_of_monotone`,
`MeasureTheory.Integrable.isRelativeCondExp_condExp`.

**Checks.**
- In `condLExp_iEssInf_ae_eq`, the a.e. finiteness hypothesis `μ⁻[X i₀ | m] ≠ ∞` is strictly
  weaker than `∫⁻ X i₀ ∂μ ≠ ∞` (e.g. `m = m0` on `(ℝ, volume)` with `X_n ≡ 1 / (n + 1)` has
  `∫⁻ X_n = ∞` yet `μ⁻[X_n | m0] = X_n < ∞` everywhere) and cannot be dropped (`X_n = ∞ · 1_{A_n}`
  with `A_n ↓ ∅` gives `μ⁻[iEssInf X | ⊥] = 0 ≠ ∞ = iEssInf μ⁻[X | ⊥]`).
- Neither Bochner theorem implies the other: `condExp_iEssSup_ae_eq_of_bddAbove_integral` does not
  assume `Integrable (iEssSup μ X) μ`, while `condExp_iEssSup_ae_eq_of_l1_lowerBound` does not
  assume `∀ i, Integrable (X i) μ`.

### 4.3 Pasting stability of conditional expectations and dynamic programming (tower law)

Prove that conditional expectations preserve `m`-measurable pasting, turn non-`m`-measurable
paste-closed families into upward-directed families, and satisfy the dynamic programming tower law
(Neveu, §VI-1, p. 122; Karatzas–Shreve, *Methods of Mathematical Finance*, Appendix D):

1. **Pasting stability and directedness**: `IsPasteClosedAE.condLExp`,
   `IsPasteClosedAE.directed_condLExp_le`, `IsPasteClosedAE.condExp`, and
   `IsPasteClosedAE.directed_condExp_le`.
2. **Commutation with `PasteTree.eval`**: `condLExp_pasteTree_eval_ae_eq` and
   `condExp_pasteTree_eval_ae_eq`.
3. **Dynamic programming principle (iterated tower law for `iEssSup`)**: for `m₁ ≤ m₂ ≤ m0` and
   `IsPasteClosedAE m₂ μ X`,
   - `condLExp_iEssSup_condLExp_ae_eq`:
     `μ⁻[iEssSup μ (fun i ↦ μ⁻[X i | m₂]) | m₁] =ᵐ[μ] iEssSup μ (fun i ↦ μ⁻[X i | m₁])`.
   - `condExp_iEssSup_condExp_ae_eq`: under `hint : ∀ i, Integrable (X i) μ` and bounded-above
     expectations `hbddInt`, `iEssSup μ (fun i ↦ μ[X i | m₂])` is integrable and
     `μ[iEssSup μ (fun i ↦ μ[X i | m₂]) | m₁] =ᵐ[μ] iEssSup μ (fun i ↦ μ[X i | m₁])`.

**Route.** Using `isPasteClosedAE_iff_indicator_add` (§3.2), `condLExp_indicator` (§4.1) and
`condLExp_add_left` (resp. `condExp_indicator` and `condExp_add`) pull `A` and `Aᶜ` outside
`condLExp` and `condExp`, yielding `IsPasteClosedAE.condLExp` / `IsPasteClosedAE.condExp` and structural
induction on `PasteTree` for `condLExp_pasteTree_eval_ae_eq` / `condExp_pasteTree_eval_ae_eq`.
Because `μ⁻[X i | m]` and `μ[X i | m]` are `m`-measurable, `IsPasteClosedAE.directed_le` (§3.2)
makes the conditioned family upward-directed. For dynamic programming, apply §4.2
(`condLExp_iEssSup_ae_eq` or `condExp_iEssSup_ae_eq_of_bddAbove_integral`, noting
`∫ μ[X i | m₂] = ∫ X i` by `integral_condExp`), then collapse the nested conditional expectations
via `TauCeti.MeasureTheory.condLExp_condLExp_of_le` or Mathlib's `condExp_condExp_of_le` and
`iEssSup_congr_ae`.

*Needs:* §1.2, §3.2, §4.1, §4.2; Mathlib `condExp_indicator`, `condExp_add`,
`condExp_condExp_of_le`, `integral_condExp`; Tau Ceti
`TauCeti.MeasureTheory.condLExp_condLExp_of_le`.

**Checks.**
- `m₂`-pasting closure of `X` is essential for dynamic programming: with `m₁ = ⊥`, `m₂ = σ(ξ)` for
  a fair coin `ξ ∈ {±1}`, and `X_0 = ξ`, `X_1 = -ξ`, `{X_0, X_1}` is not `m₂`-paste-closed;
  `iEssSup (μ[X_i | m₂]) = |ξ| = 1` has `m₁`-expectation `1`, whereas
  `iEssSup (μ[X_i | m₁]) = max(0, 0) = 0 ≠ 1`.

## Layer 5: Infinite-horizon discrete-time Snell envelope and optimal stopping

### 5.1 Stopping-time families, infinite-horizon Snell envelopes, and Bellman equation

Define the stopping-time index classes and the two infinite-horizon Snell envelopes for a discrete
filtration `𝓕 : Filtration ℕ m0` and reward `Y : ℕ → Ω → ℝ`:

- `BoundedStoppingTimeFrom 𝓕 n` (with `BoundedStoppingTimeFrom.const`,
  `instNonemptyBoundedStoppingTimeFrom`, `BoundedStoppingTimeFrom.toFiniteHorizonStoppingTime` into
  `TauCeti.FiniteHorizonStoppingTime 𝓕`, and `BoundedStoppingTimeFrom.paste` built via
  `MeasureTheory.IsStoppingTime.piecewise`);
- `AFiniteStoppingTimeFrom 𝓕 μ n` (with `BoundedStoppingTimeFrom.toAFinite` and
  `instNonemptyAFiniteStoppingTimeFrom`) and `IntegrableStoppingTimeFrom 𝓕 μ Y n` (with
  `BoundedStoppingTimeFrom.toIntegrable`);
- `snellEnvelopeInf μ 𝓕 Y n := iEssSup μ (fun τ : BoundedStoppingTimeFrom 𝓕 n ↦ μ[stoppedValue Y τ.1 | 𝓕 n])`
  (Neveu §VI-1) and
  `snellEnvelopeFin μ 𝓕 Y n := iEssSup μ (fun τ : IntegrableStoppingTimeFrom 𝓕 μ Y n ↦ μ[stoppedValue Y τ.1 | 𝓕 n])`
  (Ferguson Ch. 3).

Prove (Neveu, Propositions VI-1-1 and VI-1-2, pp. 121–123; Föllmer–Schied, §§6.1–6.2):
1. **Unconditional adaptedness and pasting**: `stronglyAdapted_snellEnvelopeInf`,
   `stronglyAdapted_snellEnvelopeFin`, `stoppedValue_boundedStoppingTimeFrom_paste`,
   `isPasteClosedAE_stoppedValue_boundedStoppingTimeFrom`, and
   `directed_condExp_boundedStoppingTimeFrom`.
2. **Integrability, supermartingale minimality, and Bellman equation**:
   `integrable_and_integral_snellEnvelopeInf`, `le_snellEnvelopeInf_ae`,
   `supermartingale_snellEnvelopeInf`, `snellEnvelopeInf_le_of_supermartingale` (assuming
   `Y k ≤ᵐ[μ] V k` only for `k ≥ n`), and `snellEnvelopeInf_ae_eq_sup_condExp`
   (`Z_n =ᵐ[μ] Y_n ⊔ μ[Z_{n+1} | 𝓕_n]`).
3. **Direct bridge to Tau Ceti's finite-horizon `TauCeti.snellEnvelope`**:
   `snellEnvelope_mono_horizon`, `ae_tendsto_snellEnvelope_snellEnvelopeInf`,
   `tendsto_eLpNorm_one_snellEnvelope_snellEnvelopeInf`, and
   `snellEnvelopeInf_ae_eq_snellEnvelope_of_stationary` (exact agreement when `Y` is stationary
   from horizon `N₀`).
4. **Class `(D)` and `snellEnvelopeFin` equivalence**: `isClassD_of_ae_abs_le`,
   `IsClassD.uniformIntegrable_afiniteStoppingTimeFrom`, `snellEnvelopeInf_ae_le_snellEnvelopeFin`,
   `snellEnvelopeFin_ae_eq_snellEnvelopeInf_of_isClassD`, and
   `snellEnvelopeFin_ae_eq_snellEnvelopeInf_of_l1_lowerBound`.

**Route.** `stronglyMeasurable_iEssSup_of_le` (§1.2) yields `StronglyAdapted 𝓕` unconditionally.
`stoppedValue_boundedStoppingTimeFrom_paste` and §4.3 give upward-directedness of
`τ ↦ μ[stoppedValue Y τ.1 | 𝓕 n]`, so §3.3 gives `integrable_and_integral_snellEnvelopeInf`.
For `snellEnvelopeInf_le_of_supermartingale`, `MeasureTheory.Supermartingale.condExp_stoppedValue_ae_le`
gives `μ[Y_τ | 𝓕_n] ≤ᵐ[μ] μ[V_τ | 𝓕_n] ≤ᵐ[μ] V_n` for every `τ ∈ BoundedStoppingTimeFrom 𝓕 n`
(using only `k ≥ n`). For the Bellman equation, every `τ ∈ BoundedStoppingTimeFrom 𝓕 n` decomposes
along `{τ = n} ∈ 𝓕 n` into `n` and `max τ (n + 1) ∈ BoundedStoppingTimeFrom 𝓕 (n + 1)`, so §4.3
dynamic programming yields `μ[Z_{n+1} | 𝓕_n] =ᵐ[μ] iEssSup_{τ ≥ n+1} μ[Y_τ | 𝓕_n]` and hence
`Z_n =ᵐ[μ] Y_n ⊔ μ[Z_{n+1} | 𝓕_n]`. `TauCeti.snellEnvelope μ 𝓕 Y N n` equals the conditional
essential supremum over stopping times in `[n, N]` (`TauCeti.condExp_stoppedValue_le_snellEnvelope`
and `TauCeti.condExp_stoppedValue_optimalStoppingTime`), so it increases to `Z_n` a.e. and in `L¹`
by dominated/monotone convergence. For `IsClassD.uniformIntegrable_afiniteStoppingTimeFrom`,
truncate `σ ∈ AFiniteStoppingTimeFrom 𝓕 μ n` at `σ ⊓ N`: since `stoppedValue Y (σ ⊓ N) =
stoppedValue Y σ` eventually a.e., Fatou transfers uniform `L¹` tails from
`TauCeti.FiniteHorizonStoppingTime 𝓕` to `AFiniteStoppingTimeFrom 𝓕 μ n`, and `L¹` convergence
(or Fatou under an `L¹` lower bound `W ≤ᵐ Y_k`) identifies `snellEnvelopeFin` with
`snellEnvelopeInf`.

*Needs:* §1.2, §3.2, §3.3, §4.3; Mathlib `IsStoppingTime`, `stoppedValue`, `integrable_stoppedValue`,
`Supermartingale`, `UniformIntegrable`; Tau Ceti `MeasureTheory.IsStoppingTime.piecewise`,
`TauCeti.snellEnvelope`, `TauCeti.condExp_stoppedValue_le_snellEnvelope`,
`TauCeti.condExp_stoppedValue_optimalStoppingTime`, `TauCeti.IsClassD`,
`TauCeti.FiniteHorizonStoppingTime`, `MeasureTheory.Supermartingale.condExp_stoppedValue_ae_le`.

**Checks.**
- Without class `(D)` or an `L¹` lower bound, `snellEnvelopeInf` and `snellEnvelopeFin` can
  strictly diverge: for a symmetric simple random walk `S` (`S_0 = 0`) stopped upon hitting `1` at
  `τ₁`, setting `Y_k = S_k` for `k ≤ τ₁` and `Y_k = 1 - (k - τ₁)` for `k > τ₁` (i.e.
  `Y_k = S_{k ∧ τ₁} - max(0, k - τ₁)`) defines a supermartingale with `Y_0 = 0`, so `E[Y_τ] ≤ 0`
  for all bounded `τ` (`snellEnvelopeInf 0 = 0`), whereas `τ₁` is integrable a.s.-finite with
  `Y_{τ₁} = 1` (`snellEnvelopeFin 0 = 1`).
- No completeness of `𝓕` is required for `StronglyAdapted 𝓕 (snellEnvelopeInf μ 𝓕 Y)`.

### 5.2 Doob decomposition, stopped martingale property, and ε-optimal stopping times

Define the Doob decomposition of `snellEnvelopeInf μ 𝓕 Y` and the infinite-horizon hitting times:

- `snellCompensator μ 𝓕 Y := predictablePart (-snellEnvelopeInf μ 𝓕 Y) 𝓕 μ` and
  `snellMartingale μ 𝓕 Y := snellEnvelopeInf μ 𝓕 Y + snellCompensator μ 𝓕 Y`;
- `epsOptimalStoppingTime μ 𝓕 Y ε n := hittingAfter (snellEnvelopeInf μ 𝓕 Y - Y) (Set.Iic ε) n`,
  `optimalStoppingTimeInf μ 𝓕 Y n := hittingAfter (snellEnvelopeInf μ 𝓕 Y - Y) (Set.Iic 0) n`,
  and `optimalStoppingTimeFin μ 𝓕 Y n := hittingAfter (snellEnvelopeFin μ 𝓕 Y - Y) (Set.Iic 0) n`.

Prove (Neveu, Propositions VI-1-3 and VI-1-4, pp. 123–126; Shiryaev, Ch. 2, §2.2):
1. **Stopping-time measurability and monotonicity**: `isStoppingTime_epsOptimalStoppingTime`,
   `isStoppingTime_optimalStoppingTimeInf`, `isStoppingTime_optimalStoppingTimeFin`,
   `optimalStoppingTimeInf_ae_eq_hittingAfter_zero`, and `epsOptimalStoppingTime_anti`.
2. **Doob decomposition and complementary slackness**: `doob_decomposition_snellEnvelopeInf`
   (`A_0 = 0`, strongly predictable, a.e. nondecreasing, `M` a martingale, `Z = M - A`) and
   `snellCompensator_succ_ae_eq_of_lt_optimalStoppingTimeInf` (`A_{k+1} = A_k` a.e. on
   `{k < τ_n^*}`).
3. **Stopped martingale property**: `condExp_stoppedProcess_snellEnvelopeInf_optimalStoppingTimeInf`
   and `condExp_stoppedProcess_snellEnvelopeInf_epsOptimalStoppingTime` (`ε ≥ 0`).
4. **Almost-sure finiteness of `τ_n^ε` without class `(D)`**: `epsOptimalStoppingTime_ae_lt_top`
   (for `ε > 0` on `[IsFiniteMeasure μ]`).
5. **Class `(D)` inheritance and `ε`-optimality**: `IsClassD.snellEnvelopeInf` and
   `sub_eps_le_condExp_stoppedValue_epsOptimalStoppingTime` (`Z_n - ε ≤ᵐ[μ] μ[Y_{τ_n^ε} | 𝓕_n]`).

**Route.** `Adapted.isStoppingTime_hittingAfter` gives the stopping-time properties using closed
`Set.Iic ε` (without completing `𝓕`); `optimalStoppingTimeInf_ae_eq_hittingAfter_zero` follows from
`le_snellEnvelopeInf_ae`. Doob decomposition applies `martingale_martingalePart` and
`Submartingale.monotone_predictablePart` to the submartingale `-Z`. On `{k < τ_n^*}`, `Z_k > Y_k`,
so Bellman's equation (§5.1) gives `Z_k = μ[Z_{k+1} | 𝓕_k]`, forcing `ΔA_{k+1} = 0` a.e. and hence
the stopped martingale property for `Z^{τ_n^*}` and `Z^{τ_n^ε}` (since `τ_n^ε ≤ τ_n^*`). For
`epsOptimalStoppingTime_ae_lt_top`, let `B := {τ_n^ε = ⊤} ∈ ⨆ k, 𝓕 k`; then
`V_k := Z_k - ε · μ[B.indicator 1 | 𝓕_k]` is a supermartingale on `ℕ`. For every `k ≥ n`, on
`{τ_n^ε > k} ⊇ B` we have `Y_k < Z_k - ε ≤ V_k`, while on `{τ_n^ε ≤ k}` we have
`{τ_n^ε ≤ k} ∩ B = ∅` so `μ[B.indicator 1 | 𝓕_k] = 0` a.e. and `Y_k ≤ Z_k = V_k`; thus
`Y_k ≤ᵐ[μ] V_k` for all `k ≥ n`. By the strengthened `snellEnvelopeInf_le_of_supermartingale` (§5.1),
`Z_n ≤ᵐ[μ] V_n = Z_n - ε · μ[B.indicator 1 | 𝓕_n]`, forcing `μ B = 0`. For
`IsClassD.snellEnvelopeInf`, `Z_τ⁻ ≤ Y_τ⁻` is uniformly integrable, while `∫_{Z_τ > c} Z_τ` is
controlled by pasting maximizing bounded stopping times `σ_m ≥ τ` and using uniform integrability
of `Y` (`hD`). Finally, `Z_n = μ[Z_{N ∧ τ_n^ε} | 𝓕_n]` passes to `N → ∞` in `L¹` by
`IsClassD.snellEnvelopeInf`, giving `Z_n =ᵐ[μ] μ[Z_{τ_n^ε} | 𝓕_n] ≤ᵐ[μ] μ[Y_{τ_n^ε} + ε | 𝓕_n]`.

*Needs:* §5.1; Mathlib `MeasureTheory.hittingAfter`, `Adapted.isStoppingTime_hittingAfter`,
`MeasureTheory.predictablePart`, `MeasureTheory.martingalePart`, `martingale_martingalePart`,
`Submartingale.monotone_predictablePart`, `stoppedProcess`; Tau Ceti
`TauCeti.IsClassD`, `MeasureTheory.Supermartingale.stoppedProcess`.

**Checks.**
- Class `(D)` is necessary for `ε`-optimality: for the nonnegative doubling martingale
  `Y_n = 2^n · 1_{H_1 ∩ ⋯ ∩ H_n}` (`Y_n → 0` a.s., `E[Y_τ] = 1` for every bounded `τ`), `Z_n = Y_n`
  everywhere, so for `0 < ε < 1`, `τ_0^ε = inf {k : Z_k - Y_k ≤ ε} = 0` gives `Y_0 = 1`, whereas
  replacing `Y_n` by `Y_n' = (1 - 2^{-n}) Y_n` gives `Z_0 = 1`, `Y_n' < Z_n` until `Y_n' = 0` (at
  the first tails), so `τ_0^ε` stops at the first tails (for small `ε`) where `Y_{τ_0^ε}' = 0`,
  violating `Z_0 - ε ≤ E[Y_{τ_0^ε}']`.

### 5.3 Infinite-horizon optimal stopping theorems (Neveu class (D) & Ferguson regime)

Define the Snell limit and extended stopped rewards:

- `snellLimit μ 𝓕 Y := -𝓕.limitProcess (-snellEnvelopeInf μ 𝓕 Y) μ`;
- `stoppedValueWithTop u u_top τ ω := (τ ω).recTopCoe (u_top ω) (fun k ↦ u k ω)`;
- `extendedStoppedValue Y τ := stoppedValueWithTop Y (fun ω ↦ (Filter.limsup (fun k ↦ (Y k ω : EReal)) atTop).toReal) τ`.

Prove (Neveu, Theorem VI-2-1, Proposition VI-2-3, Proposition VI-2-6, pp. 126–130; Ferguson, §3.2,
Theorems 2 and 3, pp. 3.5–3.6; Shiryaev, Ch. 2, §2.2, Theorem 2.2):
1. **Snell limit and monotone hitting limit**: `tendsto_snellEnvelopeInf_snellLimit` (a.s. and `L¹`
   convergence under `TauCeti.IsClassD Y 𝓕 μ`) and
   `tendsto_epsOptimalStoppingTime_optimalStoppingTimeInf` (`τ_n^{ε_m} ↑ τ_n^*` as `ε_m ↓ 0`).
2. **Neveu's extended optimal stopping theorem (Theorem VI-2-1)**:
   `condExp_stoppedValueWithTop_optimalStoppingTimeInf` and `isGreatest_integral_stoppedValueWithTop`
   under `TauCeti.IsClassD Y 𝓕 μ` and an integrable `⨆ k, 𝓕 k`-strongly measurable terminal payoff
   `Y_top` satisfying `limsup (Y k : EReal) ≤ Y_top` a.e. and `Y_top ≤ᵐ[μ] snellLimit μ 𝓕 Y`, plus
   the canonical `L¹`-dominated specialization
   `tendsto_snellEnvelopeInf_and_optimal_extendedStoppedValue` via `extendedStoppedValue`.
3. **Neveu's finite-time optimality criteria (Propositions VI-2-6 and VI-2-3)**:
   `isOptimal_afiniteStoppingTime_iff` (`∫ Y_τ = ∫ Z_0 ↔ Y_τ =ᵐ[μ] Z_τ ∧ Martingale (stoppedProcess Z τ) 𝓕 μ`)
   and `exists_afinite_optimal_iff_optimalStoppingTimeInf` (an a.s.-finite optimal stopping time
   from `n` exists iff `optimalStoppingTimeInf μ 𝓕 Y n < ⊤` a.s., in which case it attains `Z_n`
   and satisfies `optimalStoppingTimeInf μ 𝓕 Y n ≤ᵐ[μ] σ.1` for every optimal `σ`).
4. **Ferguson's integrable-upper-majorant and decay regime (Assumptions A1 + A2)**:
   `supermartingale_and_bellman_snellEnvelopeFin_of_upperBound` (under `Y_k ≤ᵐ[μ] W ∈ L¹`) and,
   adding `Y_k → -∞` a.s., `optimalStoppingTimeFin_optimal_of_upperBound_tendsto_atBot` and
   `isGreatest_integral_stoppedValue_of_upperBound_tendsto_atBot`.

**Route.** Target 1 applies `Submartingale.ae_tendsto_limitProcess` and
`Submartingale.tendsto_eLpNorm_one_limitProcess` to `-Z` (uniformly integrable by §5.2). Target 2
passes `Z_n - ε_m ≤ᵐ[μ] μ[Y_{τ_n^{ε_m}} | 𝓕_n]` along `ε_m = (m + 1)⁻¹ ↓ 0`: `τ_n^{ε_m} ↑ τ_n^*`,
matching `Y_{τ_n^*}` on `{τ_n^* < ⊤}` and squeezing `Z_{τ_n^{ε_m}} - ε_m ≤ Y_{τ_n^{ε_m}} ≤ Z_{τ_n^{ε_m}}`
against `Z_∞ = snellLimit` and `limsup Y ≤ Y_top ≤ Z_∞` on `{τ_n^* = ⊤}`; uniform integrability
passes to the `L¹` limit. Under `|Y_k| ≤ᵐ G ∈ L¹`, Lévy's upward theorem applied to
`U_j := (⨆ m ≥ j, (Y m : EReal)).toReal ∈ L¹` proves `Z_∞ =ᵐ[μ] (limsup Y_m).toReal`. Target 3
combines `Supermartingale.stoppedProcess`, `IsClassD.snellEnvelopeInf`, and
`condExp_stoppedProcess_snellEnvelopeInf_optimalStoppingTimeInf` (§5.2): if `σ < ⊤` a.s. attains
`Z_n`, then `Y_σ =ᵐ[μ] Z_σ` forces `τ_n^* ≤ᵐ[μ] σ < ⊤` a.s., and `L¹`-closed martingale stopping on
`Z^{τ_n^*}` gives optimality of `τ_n^*`. Target 4 (Ferguson) sets `M_k := μ[W | 𝓕_k]` so
`M_k - Z_k^f ≥ 0` (`Z^f := snellEnvelopeFin`): dynamic programming (§4.3) over
`IntegrableStoppingTimeFrom` gives Bellman's equation for `Z^f`; for any `j, K : ℕ`,
`U_{j, K} := max (⨆ m ≥ j, Y_m) (-K)` lies in `L¹(μ)` (sandwiched between `-K` and `W`) and
dominates `Y_τ` for all `τ ≥ k ≥ j`, so `Z_k^f ≤ᵐ[μ] μ[U_{j, K} | 𝓕_k] → U_{j, K}` a.s. by Lévy's
upward theorem (`Integrable.tendsto_ae_condExp`), forcing `Z_k^f → -∞` a.s. as `j, K → ∞`.
Meanwhile `(M - Z^f)^{τ_n^f}` is a nonnegative martingale from `n` onward, which converges finitely
a.s. by Doob's convergence theorem—contradicting `Z_k^f → -∞` on `{τ_n^f = ⊤}` and proving
`τ_n^f < ⊤` a.s. Finally, conditional Fatou (`TauCeti.IsRelativeCondExp.ae_ofReal_le_liminf`)
applied to `M_{N ∧ τ_n^f} - Z^f_{N ∧ τ_n^f} ≥ 0` yields `Integrable (Y_{τ_n^f}) μ` and
`Z_n^f ≤ᵐ[μ] μ[Y_{τ_n^f} | 𝓕_n]`.

*Needs:* §4.3, §5.1, §5.2; Mathlib `Filtration.limitProcess`,
`Submartingale.ae_tendsto_limitProcess`, `Submartingale.tendsto_eLpNorm_one_limitProcess`,
`Integrable.tendsto_ae_condExp`, `IsGreatest`; Tau Ceti `TauCeti.IsClassD`,
`TauCeti.IsRelativeCondExp.ae_ofReal_le_liminf`, `MeasureTheory.Supermartingale.stoppedProcess`.

**Checks.**
- Non-vacuity and separation of Neveu vs Ferguson: `TauCeti.IsClassD Y 𝓕 μ` bounds
  `sup_k ‖Y_k‖₁ < ∞` and is *incompatible* with `Y_k → -∞` a.s. on `[NeZero μ]`. Target 2 covers
  discounted bounded payoffs `Y_k = β^k g(X_k)` (`0 < β < 1`, `Y_top = 0`) and `|Y_k| ≤ᵐ G ∈ L¹`,
  whereas Target 4 covers `Y_k = max(X_1, …, X_k) - c k` for i.i.d. `X_i ∈ L¹`, `c > 0`, which
  fails class `(D)` yet satisfies Ferguson's A1 + A2.

## Downstream consumers

- **[DiscreteTimeFinance](../DiscreteTimeFinance/README.md)** and infinite-horizon / perpetual
  American option pricing: consume the infinite-horizon Snell envelope, Bellman equation, Doob
  decomposition, and Neveu/Ferguson optimal stopping theorems of Layer 5.
- **[RiskMeasures](../RiskMeasures/README.md)** (dynamic and infinite-dimensional coherent/convex
  risk measures on `L^∞` and `L^p`): consume `L^∞` Dedekind completeness (§2.3), pasting stability,
  and dynamic programming for essential suprema (§4.3).
- **[GeneralTheoryOfProcesses](../GeneralTheoryOfProcesses/README.md)** and
  **[SemimartingaleIntegration](../SemimartingaleIntegration/README.md)**: consume `iEssSup`,
  `CompleteLattice` / `ConditionallyCompleteLattice` on `AEEqFun` and `TauCeti.L0` (Layers 1–2),
  and directed-family commutation with conditional expectation (Layer 4) for continuous-time Snell
  envelopes, stochastic control, and optimal stopping extensions.
- **Banach-lattice and vector-measure theory** ([BochnerSpaces](../BochnerSpaces/README.md)):
  consumes super Dedekind completeness of `Lp ℝ p μ` and the `M`-space norm identity on `Lp ℝ ∞ μ`
  (§2.3).

## Scope and ownership

- **Owned here.** Polymorphic indexed essential supremum and infimum (`IsEssSup`, `IsEssInf`,
  `iEssSup`, `iEssInf`) of arbitrary families on σ-finite measure spaces, countable realization,
  sub-σ-algebra measurability preservation, and algebraic/casting laws (Layer 1); scoped
  `CompleteLattice` instances on `α →ₘ[μ] ℝ≥0∞`, `α →ₘ[μ] EReal`, `TauCeti.L0 ℝ≥0∞ μ`, and
  `TauCeti.L0 EReal μ`, and scoped `ConditionallyCompleteLattice` instances on `α →ₘ[μ] ℝ`,
  `TauCeti.L0 ℝ μ`, and `Lp ℝ p μ` (`p : ℝ≥0∞`, including `Lp ℝ ∞ μ`) (Layer 2); monotone realizing
  sequences, `m`-measurable pasting (`IsPasteClosedAE`, `PasteTree`, `finsetSupClosure`), directed
  monotone convergence, and filter-indexed net Fatou/dominated convergence (`essLiminf`,
  `essLimsup`) (Layer 3); `condLExp` sequential/indicator foundations, general inequalities, exact
  directed commutation across `condLExp`, `condExpKernel`, `condExp`, and `TauCeti.IsRelativeCondExp`,
  pasting stability, and dynamic programming tower laws (Layer 4); and discrete-time (`ℕ`-indexed)
  infinite-horizon Snell envelopes (`snellEnvelopeInf`, `snellEnvelopeFin`), Doob decomposition,
  `ε`-optimal stopping times, and Neveu's and Ferguson's optimal stopping theorems (Layer 5).
- **Single-function scalar `essSup` (Mathlib and `TauCeti.MeasureTheory.Function.EssSup.Basic`).**
  Mathlib's `MeasureTheory.essSup` / `essInf` and Tau Ceti's `TauCeti.essSup_eq_iSup_support`,
  `TauCeti.essSup_sub_essInf_mono_measure`, and `TauCeti.ae_le_csSup_of_bddAbove` treat the scalar
  essential extremum of a *single* function. This roadmap treats the function-valued essential
  extremum of an *arbitrary indexed family* and proves the exact interchange laws with scalar
  `essSup`/`essInf` (§1.2).
- **[OptimalStopping](../OptimalStopping/README.md) (and `TauCeti.Probability.OptimalStopping`).**
  Owns finite-horizon backward induction (`TauCeti.snellEnvelope`, `TauCeti.optimalStoppingTime`),
  the secretary problem, and prophet inequalities, and explicitly excludes infinite-horizon
  stopping over unbounded stopping times. Layer 5 imports `TauCeti.snellEnvelope` directly and
  proves its monotone convergence to `snellEnvelopeInf`.
- **[GeneralTheoryOfProcesses](../GeneralTheoryOfProcesses/README.md) and
  [SemimartingaleIntegration](../SemimartingaleIntegration/README.md).** Own continuous- and
  general-time optional/predictable σ-algebras, section theorems, continuous-time Doob–Meyer
  decompositions, compensators, and stochastic integration; continuous-time Snell envelopes over
  `[0, ∞)` lie outside the `ℕ`-indexed Layer 5 here.
- **Sequential conditional convergence for Bochner/relative conditional expectations.** Owned by
  `TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative`
  (`TauCeti.IsRelativeCondExp.ae_monotone_and_tendsto_of_monotone`, `ae_ofReal_le_liminf`,
  `ae_tendsto_of_dominated_convergence`), which Layers 4 and 5 consume directly without duplication.

## Exact supplier contracts

### From Mathlib

- `MeasureTheory.Measure.exists_ae_subset_biUnion_countable`
  (`Mathlib/MeasureTheory/Measure/Typeclasses/SFinite.lean`): countable measurable union extraction
  on `[SFinite μ]` (hence `[SigmaFinite μ]`).
- `Measurable.sSup`, `Measurable.sInf`, `Measurable.piecewise`, `AEMeasurable.piecewise`
  (`Mathlib/MeasureTheory/Constructions/BorelSpace/Order.lean`,
  `Mathlib/MeasureTheory/MeasurableSpace/Basic.lean`): Borel measurability of countable suprema,
  infima, and measurable piecewise pasting.
- `MeasureTheory.essSup`, `MeasureTheory.essInf`, `ae_le_essSup`, `essSup_mono_ae`
  (`Mathlib/MeasureTheory/Function/EssSup.lean`): single-function scalar essential supremum/infimum.
- `MeasureTheory.AEEqFun`, `AEEqFun.instPartialOrder`, `AEEqFun.instLattice`, `AEEqFun.coeFn_le`,
  `AEEqFun.coeFn_mk` (`Mathlib/MeasureTheory/Function/AEEqFun.lean`) and `MeasureTheory.Lp`,
  `Lp.instLattice`, `MemLp.mono'`, `Lp.mem_Lp_iff_memLp`, `memLp_top_const`, `Lp.norm_def`,
  `eLpNorm_exponent_top` (`Mathlib/MeasureTheory/Function/LpOrder.lean`,
  `Mathlib/MeasureTheory/Function/LpSpace/Basic.lean`).
- `Set.piecewise`, `Set.indicator_add_compl_eq_piecewise`
  (`Mathlib/Algebra/Group/Indicator.lean`, `Mathlib/Data/Set/Piecewise.lean`).
- `MeasureTheory.condLExp` (notation `μ⁻[X | m]`), `measurable_condLExp`, `setLIntegral_condLExp`,
  `ae_eq_condLExp` (`Mathlib/MeasureTheory/Function/ConditionalLExpectation.lean`);
  `MeasureTheory.condExp` (notation `μ[X | m]`), `condExp_mono`, `condExp_add`,
  `condExp_indicator`, `condExp_condExp_of_le`, `integral_condExp`,
  `Integrable.tendsto_ae_condExp`
  (`Mathlib/MeasureTheory/Function/ConditionalExpectation/{Basic,Indicator}.lean`,
  `Mathlib/Probability/Martingale/Convergence.lean`); and `ProbabilityTheory.condExpKernel`,
  `compProd_trim_condExpKernel` (`Mathlib/Probability/Kernel/Condexp.lean`).
- `MeasureTheory.IsStoppingTime`, `MeasureTheory.stoppedProcess`, `MeasureTheory.stoppedValue`,
  `MeasureTheory.integrable_stoppedValue` (`Mathlib/Probability/Process/Stopping.lean`);
  `MeasureTheory.hittingAfter`, `MeasureTheory.Adapted.isStoppingTime_hittingAfter`
  (`Mathlib/Probability/Process/HittingTime.lean`); `MeasureTheory.predictablePart`,
  `MeasureTheory.martingalePart`, `MeasureTheory.martingale_martingalePart`,
  `MeasureTheory.Submartingale.monotone_predictablePart`
  (`Mathlib/Probability/Martingale/Centering.lean`); and `MeasureTheory.Filtration.limitProcess`,
  `MeasureTheory.Submartingale.ae_tendsto_limitProcess`,
  `MeasureTheory.Submartingale.tendsto_eLpNorm_one_limitProcess`
  (`Mathlib/Probability/Martingale/Convergence.lean`).

### From Tau Ceti

- `TauCeti.L0`, `TauCeti.L0.equivAEEqFun`, `TauCeti.L0.ofLp`, `TauCeti.L0.instLattice`,
  `TauCeti.L0.le_def`, `TauCeti.L0.tendsto_of_tendsto_ae`, `TauCeti.L0.tendsto_iff_tendstoInMeasure`,
  `TauCeti.L0.indicatorConst`
  (`TauCeti/MeasureTheory/Function/L0/{Basic,Order,Convergence,Complete,Indicator}.lean`) and
  `TauCeti/MeasureTheory/Function/ConvergenceInMeasure.lean`.
- `TauCeti.essSup_eq_iSup_support`, `TauCeti.essSup_sub_essInf_mono_measure`,
  `TauCeti.ae_le_csSup_of_bddAbove` (`TauCeti/MeasureTheory/Function/EssSup/Basic.lean`).
- `MeasureTheory.Lp.exists_isLUB_mem_closure_of_directedOn`
  (`TauCeti/MeasureTheory/Function/Lp/Order.lean`) and `BddBelow.monotone_ciInf_add`,
  `BddAbove.antitone_ciSup_add` (`TauCeti/Order/ConditionallyCompleteLattice/Indexed.lean`).
- `TauCeti.SigmaIntegrable`, `TauCeti.IsRelativeCondExp`,
  `TauCeti.SigmaIntegrable.exists_isRelativeCondExp`, `TauCeti.IsRelativeCondExp.ae_le`,
  `TauCeti.IsRelativeCondExp.ae_monotone_and_tendsto_of_monotone`,
  `TauCeti.IsRelativeCondExp.ae_ofReal_le_liminf`,
  `TauCeti.IsRelativeCondExp.ae_tendsto_of_dominated_convergence`,
  `TauCeti.IsRelativeCondExp.isRelativeCondExp_of_le`,
  `MeasureTheory.Integrable.isRelativeCondExp_condExp`
  (`TauCeti/MeasureTheory/Function/ConditionalExpectation/Relative.lean`);
  `TauCeti.MeasureTheory.condLExp_condLExp_of_le`,
  `TauCeti.MeasureTheory.condLExp_mul_of_measurable_left`
  (`TauCeti/MeasureTheory/Function/ConditionalLExpectation.lean`);
  `TauCeti.condExpLinftyCLM`
  (`TauCeti/MeasureTheory/Function/ConditionalExpectation/Linfty/Basic.lean`); and
  `TauCeti.Probability.ae_ae_condExpKernel`
  (`TauCeti/Probability/Kernel/ConditionalExpectation.lean`).
- `TauCeti.BoundedStoppingTime`, `TauCeti.FiniteHorizonStoppingTime`, `TauCeti.IsClassD`,
  `TauCeti.IsClassDL` (`TauCeti/Probability/Martingale/ClassD.lean`);
  `MeasureTheory.IsStoppingTime.piecewise` (`TauCeti/Probability/Process/Stopping.lean`);
  `MeasureTheory.Supermartingale.stoppedProcess`,
  `MeasureTheory.Supermartingale.condExp_stoppedValue_ae_le`
  (`TauCeti/Probability/Martingale/OptionalSampling.lean`); and `TauCeti.snellEnvelope`,
  `TauCeti.condExp_stoppedValue_le_snellEnvelope`, `TauCeti.optimalStoppingTime`,
  `TauCeti.condExp_stoppedValue_optimalStoppingTime`
  (`TauCeti/Probability/OptimalStopping/{SnellEnvelope,Optimality}.lean`).

## References

- J. Neveu, *Discrete-Parameter Martingales*, North-Holland Mathematical Library, Vol. 10, 1975,
  Chapter VI (*Optimization Problems*): essential supremum of arbitrary and directed families,
  Proposition VI-1-1 (pp. 121–122); infinite-horizon Snell envelope, monotone finite-horizon
  approximation, Doob compensator slackness, `ε`-optimal stopping times, and class `(D)`
  inheritance, Propositions VI-1-2, VI-1-3, and VI-1-4 (pp. 122–126); extended infinite-horizon
  optimal stopping under class `(D)` and upper semicontinuity at `∞`, existence/minimality, and
  martingale characterization, Theorem VI-2-1, Proposition VI-2-3, and Proposition VI-2-6
  (pp. 126–130).
- H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*, fourth edition,
  de Gruyter, 2016, Appendix A.5 (*Essential Supremum*), Definition A.36 and Theorem A.37
  (pp. 521–522), and Chapter 6, §§6.1–6.2 (Snell envelopes, pp. 307–318).
- I. Karatzas and S. E. Shreve, *Methods of Mathematical Finance*, Applications of Mathematics,
  Vol. 39, Springer, 1998, Appendix D (*Optimal Stopping*), Definition D.1 and Propositions
  D.1–D.3 (essential supremum, lattice/pasting property, and discrete-time Snell envelope,
  pp. 399–401).
- T. S. Ferguson, *Optimal Stopping and Applications*, Electronic Text, UCLA Mathematics Department,
  2006, Chapter 3 (*General Stopping Rule Problems*), §3.1 (admissible integrable stopping rules,
  pp. 3.1–3.3) and §3.2 (Theorems 1, 2, and 3 under Assumptions A1 and A2, pp. 3.3–3.6).
- A. N. Shiryaev, *Optimal Stopping Rules*, Applications of Mathematics, Vol. 8, Springer, 1978,
  Chapter 2, §2.2 (infinite-horizon discrete-time Snell envelope, `ε`-optimal and optimal stopping
  times, Theorem 2.2, pp. 42–48).
- D. H. Fremlin, *Measure Theory*, Torres Fremlin, 2001–2004, Volume 2, §§241 and 243 (241G, p. 142;
  243G, p. 157: `L⁰` and `L^p` as super Dedekind-complete Riesz spaces) and Volume 3, §364 (`L⁰` and
  `L^∞` order completeness over measure algebras).
- P. Meyer-Nieberg, *Banach Lattices*, Universitext, Springer, 1991, §1.1 (order completeness and
  distributivity) and Proposition 2.6.1, p. 111 (Dedekind completeness of `L^p` and `L^∞`).
- C. D. Aliprantis and O. Burkinshaw, *Positive Operators*, Springer, 2006, Theorem 1.13 (p. 11)
  and Theorem 4.9 (p. 201).
- C. Dellacherie and P.-A. Meyer, *Probabilities and Potential* (Vol. A, Chapters I–IV),
  North-Holland, 1978, Chapter II, §§39–41 (essential supremum of arbitrary families and commutation
  with integration and conditional expectation).
