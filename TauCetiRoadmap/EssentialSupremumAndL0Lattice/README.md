# Roadmap: essential supremum, L⁰ lattice completeness, and infinite-horizon Snell envelopes

**Summary.** The pointwise supremum of an uncountable family of measurable functions need not be
measurable, and it changes when representatives are altered on null sets. On an s-finite measure
space the essential supremum repairs both defects for any family of almost-everywhere measurable
functions: it is the least measurable almost-everywhere upper bound, unique up to a null set, and
realized almost everywhere as the supremum of a countable subfamily. This roadmap develops the
essential supremum and its consequences, culminating in discrete-time optimal stopping over an
infinite horizon.

Layer 1 constructs essential suprema and infima of almost-everywhere measurable families valued in a
second-countable complete linear order (and nonempty order-bounded families in a conditionally
complete linear order), with a canonical representative measurable for every sub-σ-algebra for which
every family member is measurable. Layer 2 deduces that almost-everywhere classes form a complete
lattice, that Boolean-valued classes form the complete measure algebra, and that every real Lᵖ space
is super Dedekind complete (on arbitrary measure spaces for 0 < p < ∞), with order-continuous norm
for 1 ≤ p < ∞ and M-space norm on L^∞. Layer 3 treats directed families: monotone realizing
sequences, finite and countable measurable pasting, and monotone, Fatou, and dominated convergence
along arbitrary nets. Layer 4 commutes conditional expectation with directed essential suprema and
proves the dynamic programming tower law. Layer 5 builds the infinite-horizon Snell envelope of an
adapted integrable reward with bounded stopping-time expectations—the least dominating
supermartingale, satisfying the Bellman equation and arising as the limit of finite-horizon
envelopes—and derives the optimal stopping theorems of Neveu under class (D), of Ferguson under an
integrable majorant with decay to −∞, and the one-step look-ahead rule in the monotone case.

[OptimalStopping](../OptimalStopping/README.md) supplies the finite-horizon Snell envelope;
[DiscreteTimeFinance](../DiscreteTimeFinance/README.md) uses Layer 5 to price perpetual American
claims; [RiskMeasures](../RiskMeasures/README.md) uses Dedekind completeness of L^∞ and dynamic
programming; and [GeneralTheoryOfProcesses](../GeneralTheoryOfProcesses/README.md) and
[BochnerSpaces](../BochnerSpaces/README.md) use order completeness and order continuity of L⁰ and
Lᵖ.

## Conventions

- **Measure spaces.** `(α, m0, μ)` is a measurable space. Layers 1–3 assume `[SFinite μ]`;
  arbitrary-measure `Lp ℝ p μ` (`0 < p < ∞`) theorems in §2.3 need no finiteness on `μ`.
  Sub-σ-algebras `m` are bound before `[m0 : MeasurableSpace α]` so `Measure α` resolves against
  `m0` and `μ.trim hm` against `m` (`hm : m ≤ m0`). Where `[SigmaFinite (μ.trim hm)]` holds,
  `SigmaFinite.of_trim hm` supplies `[SigmaFinite μ]`.
- **Order codomains.** `β` is a second-countable order-topological Borel `[CompleteLinearOrder β]`
  (`ℝ≥0∞`, `EReal`, `WithTop ℕ`, `Set.Icc (0 : ℝ) 1`) or `[ConditionallyCompleteLinearOrder β]`
  (`ℝ`, `ℝ≥0`). Countable suprema in the latter use `sSup ((X · ω) '' J)` with `J.Nonempty`,
  avoiding `ℝ`'s `sSup ∅ = 0` clamp on negative values.
- **Scoped lattice instances.** Layer 2 supplies polymorphic `scoped instance`s for
  `CompleteLattice` on `α →ₘ[μ] β` and `TauCeti.L0 β μ` (`[OrderTopology β]`), a
  `CompleteBooleanAlgebra (α →ₘ[μ] Bool)` extending `instCompleteLatticeAEEqFun` via a local
  `OrderTopology Bool`, concrete `ConditionallyCompleteLattice` instances at `ℝ` and `ℝ≥0`, and one
  `ConditionallyCompleteLattice (Lp ℝ p μ)` on `[SFinite μ]` beside an explicit arbitrary-measure
  builder for `0 < p < ∞`. All extend existing `Lattice`/`PartialOrder` instances definitionally
  with zero diamonds even under local `[OrderTopology Bool]` or `[TopologicalLattice Bool]`.
- **Conditional expectations & filtrations.** `μ⁻[X | m]` is `MeasureTheory.condLExp`, `μ[X | m]`
  is Bochner `MeasureTheory.condExp`, `ProbabilityTheory.condExpKernel μ m` is the regular kernel
  on standard Borel finite measure spaces, and `TauCeti.IsRelativeCondExp hm μ f g` handles
  `m`-`σ`-integrable families. Layer 5 uses `𝓕 : Filtration ℕ m0` with `[SigmaFiniteFiltration μ 𝓕]`
  or `[IsFiniteMeasure μ]` and `WithTop ℕ`-valued stopping times.
- **Bochner integrals.** Following Mathlib (`tendsto_integral_of_dominated_convergence`),
  vector-valued Bochner integral targets omit `[CompleteSpace E]`, where Mathlib's Bochner integral
  is identically `0` on incomplete spaces.

## Layer 1: Essential supremum and infimum of arbitrary families

### 1.1 Existence, uniqueness, and countable realizing subfamilies

**Definitions.**
- `IsEssSup` (`IsEssSup μ X M`) and `IsEssInf` (`IsEssInf μ X M`): `M` is `μ`-a.e. measurable,
  bounds every `X i` `μ`-a.e., and is extremal among `μ`-a.e. measurable bounds (Neveu Prop.
  VI-1-1; El Karoui App. A.1).

**Targets.** For `X : ι → α → β` valued in a second-countable order-topological Borel linear order
`β` (assuming `∀ i, AEMeasurable (X i) μ` in Targets 2, 4, and 5, and `∀ i, Measurable (f i)` in
Target 3):
1. **Uniqueness, congruence, and degenerate indices.** Essential extrema are unique up to `=ᵐ[μ]`,
   respect `=ᵐ[μ]` changes, and evaluate on empty or singleton (`AEMeasurable (X default) μ`) index
   types (`IsEssSup.ae_eq`, `IsEssInf.ae_eq`, `isEssSup_congr_ae`, `isEssInf_congr_ae`,
   `isEssSup_empty`, `isEssInf_empty`, `isEssSup_unique`).
2. **Countable families (general `μ`).** For `[Countable ι]` and `μ`-a.e. measurable `X`, pointwise
   `⨆`/`⨅` realizes the essential extremum in complete orders (`isEssSup_iSup_of_countable`,
   `isEssInf_iInf_of_countable`), and likewise `⨆` for nonempty `μ`-a.e. bounded-above families in
   conditionally complete orders (`isEssSup_ciSup_of_countable`).
3. **Countable superlevel and sublevel covers.** On `[SFinite μ]`, for every measurable family `f`,
   there exists a countable `J : Set ι` (nonempty when `Nonempty ι`) such that for every `i : ι` and
   `u : β`, `{ω | u < f i ω} ≤ᵐ[μ] ⋃ j ∈ J, {ω | u < f j ω}` (resp.
   `{ω | f i ω < u} ≤ᵐ[μ] ⋃ j ∈ J, {ω | f j ω < u}`) (`exists_countable_superlevel_cover`,
   `exists_countable_sublevel_cover`).
4. **Existence and countable realization** (Neveu Prop. VI-1-1; Föllmer–Schied Thm. A.37; El Karoui
   App. A.1). On `[SFinite μ]`, every `μ`-a.e. measurable family in a complete linear order admits
   a measurable essential extremum realized `μ`-a.e. as the supremum/infimum of a countable
   subfamily (`exists_countable_isEssSup`, `exists_countable_isEssInf`,
   `exists_countable_isEssSup_ennreal`, `exists_countable_isEssSup_ereal`), and likewise for
   nonempty `μ`-a.e. bounded-above/below families in a conditionally complete linear order
   (`exists_countable_isEssSup_of_bddAbove`, `exists_countable_isEssInf_of_bddBelow`,
   `exists_countable_isEssSup_real`).
5. **Non-measurable bound elimination.** On `[SFinite μ]`, for a `μ`-a.e. measurable family `X` in
   a complete linear order (or a nonempty `ℝ`-valued family), an essential supremum lies `μ`-a.e.
   below every upper bound `Z`, measurable or not (`IsEssSup.ae_le_of_forall_ae_le`,
   `IsEssSup.ae_le_of_forall_ae_le_real`).

**Route.** Take a countable dense subset `D ⊆ β` (`TopologicalSpace.exists_countable_dense`)
together with the countable jump endpoints. Apply
`MeasureTheory.Measure.exists_ae_subset_biUnion_countable` at each `d ∈ D` to `{ω | d < f i ω}`
(and `{ω | d ≤ f i ω}` at jumps), set `J := ⋃ d ∈ D, J_d`, and adjoin one arbitrary seed `i₀ : ι`
when `Nonempty ι` so `J.Nonempty` holds even if all superlevel sets are null. Then
`M ω := sSup ((f · ω) '' J)` is measurable (`Measurable.sSup`), and countable intersection over `J`
bounds `M ≤ᵐ Z` for any `Z`. Dualize via `OrderDual`.

*Needs:* Mathlib `MeasureTheory.Measure.exists_ae_subset_biUnion_countable`, `Measurable.sSup`,
`Measurable.sInf`, `TopologicalSpace.exists_countable_dense`.

**Checks.**
- `SFinite μ` strictly weakens `SigmaFinite μ` (e.g. `∞ • Measure.dirac 0`), yet cannot be dropped:
  on uncountable `α` with `Measure.count` and `X_a = {a}.indicator 1`, every countable subfamily
  vanishes off a countable set while `1` bounds `X`.
- `AEMeasurable (X i) μ` is required: for non-measurable `V ⊆ [0, 1]` with inner measure `0` and
  positive outer measure, `1_{toMeasurable volume V}` is `IsEssSup` for `{1_V}` yet exceeds `1_V` on
  a positive-outer-measure set.
- For `X i ≡ -1` in `ℝ` and nonempty `J ⊂ Set.univ`, `sSup ((X · ω) '' J) = -1` whereas
  `⨆ j ∈ J, X j ω = 0`.

### 1.2 Measurable representatives, sub-σ-algebra preservation, and scalar essSup comparison

**Definitions.**
- `measurableRepSup` (`measurableRepSup μ f`) and `measurableRepInf` (`measurableRepInf μ f`): keep
  `f` unchanged when `Measurable f`, choose `h.mk f` when `h : AEMeasurable f μ`, and default to
  `sSup ∅`/`sInf ∅` otherwise (`measurable_measurableRepSup`, `measurable_measurableRepInf`).
- `iEssSup` and `iEssInf`: evaluate `sSup`/`sInf` of `measurableRepSup`/`measurableRepInf` along
  the countable cover `J` of §1.1 when `SFinite μ`, and `sSup ∅`/`sInf ∅` otherwise (Neveu Prop.
  VI-1-1; Föllmer–Schied Thm. A.37).

**Targets.** On `[SFinite μ]` (except Target 1, which holds for general `μ` and any `X`; Targets
2–5 assume `∀ i, AEMeasurable (X i) μ`, plus nonempty `μ`-a.e. bounded-above/below families in
conditionally complete orders):
1. **Measurability and sub-σ-algebra preservation.** `iEssSup μ X` and `iEssInf μ X` are Borel and
   strongly measurable unconditionally (`measurable_iEssSup`, `measurable_iEssInf`,
   `stronglyMeasurable_iEssSup`, `stronglyMeasurable_iEssInf`), and preserve
   `Measurable[m]`/`StronglyMeasurable[m]` for `m ≤ m0` whenever every `X i` is `m`-measurable
   (`measurable_iEssSup_of_le`, `stronglyMeasurable_iEssSup_of_le`, `measurable_iEssInf_of_le`).
2. **Universal specification** (Neveu Prop. VI-1-1; Föllmer–Schied Thm. A.37). For `μ`-a.e.
   measurable `X`, `iEssSup` and `iEssInf` satisfy `IsEssSup`/`IsEssInf` and their bound rules in
   complete (`isEssSup_iEssSup`, `isEssInf_iEssInf`, `le_iEssSup_ae`, `iEssSup_ae_le`,
   `iEssInf_le_ae`, `ae_le_iEssInf`) and nonempty `μ`-a.e. bounded-above/below conditionally
   complete orders (`isEssSup_iEssSup_of_bddAbove`, `isEssInf_iEssInf_of_bddBelow`,
   `le_iEssSup_ae_of_bddAbove`, `iEssSup_ae_le_of_bddAbove`, `iEssInf_le_ae_of_bddBelow`,
   `ae_le_iEssInf_of_bddBelow`).
3. **Stability, restriction, and absolute continuity.** On complete orders with `μ`-a.e. measurable
   families, `iEssSup` respects a.e. congruence, order, reindexing, restriction, and `ν ≪ μ` for
   `[SFinite ν]` (`iEssSup_congr_ae`, `iEssSup_mono_ae`, `Equiv.iEssSup_comp`,
   `iEssSup_restrict_ae_eq`, `iEssSup_ae_eq_of_absolutelyContinuous`).
4. **Countable, finite, and binary compatibility.** For `μ`-a.e. measurable families, `iEssSup`
   agrees `μ`-a.e. with `⨆` (countable complete), `s.sup'` (nonempty `Finset`), and `⊔` (`Bool`)
   (`iEssSup_ae_eq_iSup`, `iEssSup_finset_ae_eq_sup'`, `iEssSup_bool_ae_eq_sup`).
5. **Scalar `essSup`/`essInf` interchange.** On complete orders with `μ`-a.e. measurable `X`,
   `essSup (iEssSup μ X) μ = ⨆ i, essSup (X i) μ` and dually (`essSup_iEssSup_eq_iSup_essSup`,
   `essInf_iEssInf_eq_iInf_essInf`).

**Route.** Checking `Measurable[m0] (X i)` first inside `measurableRepSup` leaves `m`-measurable
functions untouched (since `m ≤ m0`), so `Measurable.sSup` preserves `Measurable[m]` with no
trimming of `μ`. Pushing a `μ`-realizing countable `J` across `ν ≪ μ` verifies `IsEssSup ν X`.
Scalar interchange combines `ae_le_essSup` with `essSup_mono_ae`.

*Needs:* §1.1; Mathlib `Measurable.sSup`, `Measurable.sInf`, `essSup`, `essInf`, `ae_le_essSup`,
`essSup_mono_ae`.

**Checks.**
- For `μ = volume + Measure.dirac 0`, `ν = volume`, and `f = {0}.indicator (1 : ℝ → ℝ≥0∞)`, scalar
  `essSup f ν = 0 < 1 = essSup f μ`, whereas family `iEssSup ν X =ᵐ[ν] iEssSup μ X`.
- On `(ℝ, volume)` with `m = ⊥`, `volume.trim bot_le` is not σ-finite, yet `iEssSup volume` of
  constants remains `⊥`-measurable.

### 1.3 Algebraic, order-isomorphism, and casting laws

Elementary corollaries of countable realization on `[SFinite μ]` (Föllmer–Schied App. A.5):

**Targets.** On `[SFinite μ]`, assuming all functions (`X i`, `Y i`, `Z`) are `μ`-a.e. measurable:
1. **Order-isomorphism commutation.** Any `φ : β ≃o γ` between second-countable complete linear
   orders commutes `μ`-a.e. with `iEssSup` (`OrderIso.comp_iEssSup_ae_eq`).
2. **Negation duality.** Negation swaps `iEssSup` and `iEssInf` on `EReal` and on nonempty
   `μ`-a.e. bounded-below `ℝ` families (`iEssSup_neg_ereal`, `iEssSup_neg_real`).
3. **Real arithmetic.** For nonempty `ℝ` families: translation (`iEssSup_add_const_real`),
   subadditivity (`iEssSup_add_le_real`), and nonnegative scaling (`iEssSup_const_smul_of_nonneg`)
   under `μ`-a.e. upper bounds, and nonpositive scaling (`iEssSup_const_smul_of_nonpos`) under a
   `μ`-a.e. lower bound.
4. **`ℝ≥0∞` arithmetic.** Translation (`[Nonempty ι]`, `iEssSup_add_const_ennreal`), constant
   multiplication by any `c : ℝ≥0∞` for `iEssSup` (`iEssSup_const_mul_ennreal`), and by `c ≠ ∞`
   with `[Nonempty ι]` for `iEssInf` (`iEssInf_const_mul_ennreal`).
5. **Cross-codomain casts.** For nonempty families: `ENNReal.ofReal` and `(↑) : ℝ → EReal` under a
   `μ`-a.e. real upper bound (`ofReal_iEssSup_ae_eq`, `coe_ereal_iEssSup_ae_eq`), and
   `ENNReal.toReal` under a `μ`-a.e. finite upper bound (`toReal_iEssSup_ennreal_ae_eq`), commute
   `μ`-a.e. with `iEssSup`.

**Route.** Pass to a countable realizing subfamily `J` (§1.1–§1.2) and apply the pointwise
countable-supremum identities (`ENNReal.mul_iSup`, `ENNReal.mul_iInf`, `ENNReal.iSup_add`, and
order-continuity of the casts).

*Needs:* §1.1, §1.2; Mathlib `ENNReal.mul_iSup`, `ENNReal.mul_iInf`, `ENNReal.ofReal`,
`ENNReal.toReal`.

**Checks.**
- `[Nonempty ι]` is needed in `iEssSup_add_const_ennreal`: for `ι = Empty`, `Z = 1`, and
  `[NeZero μ]`, `iEssSup (X + Z) = 0 ≠ 1 = iEssSup X + Z`.
- Both `[Nonempty ι]` and `c ≠ ∞` are needed in `iEssInf_const_mul_ennreal`: for `ι = Empty` and
  `c = 0`, `iEssInf (0 * X) = ∞ ≠ 0 = 0 * iEssInf X`; for `X n = (n + 1 : ℝ≥0∞)⁻¹`,
  `∞ * iEssInf X = 0` while `iEssInf (∞ * X) = ∞`.
- A `μ`-a.e. finite bound is needed in `toReal_iEssSup_ennreal_ae_eq`: for `X 0 ≡ 1`, `X 1 ≡ ∞` on
  `[NeZero μ]`, `(iEssSup X).toReal = 0 ≠ 1 = iEssSup (X.toReal)`.

## Layer 2: Complete and conditionally complete lattice structures on L⁰ and Lᵖ

### 2.1 Complete lattices on AEEqFun and TauCeti.L0, and the measure Boolean algebra

**Definitions.** On `[SFinite μ]` for a second-countable pseudometrizable order-topological Borel
complete linear order `β`:
- `instCompleteLatticeAEEqFun` (`CompleteLattice (α →ₘ[μ] β)`), `completeLatticeOfOrderIso`,
  `orderIsoL0AEEqFun` (`TauCeti.L0 E μ ≃o (α →ₘ[μ] E)`), and `instCompleteLatticeL0`
  (`CompleteLattice (TauCeti.L0 β μ)`): scoped complete lattices extending `AEEqFun.instLattice`
  and `TauCeti.L0.instLattice` definitionally (Fremlin 241G; Meyer-Nieberg §1.1).
- `instCompleteBooleanAlgebraAEEqFunBool` (`CompleteBooleanAlgebra (α →ₘ[μ] Bool)`): scoped
  complete Boolean measure algebra extending `instCompleteLatticeAEEqFun` via a local
  `OrderTopology Bool` (`LocallyFiniteOrder.ofFiniteIcc`), so `.toCompleteLattice` and `.toLattice`
  agree definitionally with `instCompleteLatticeAEEqFun` and `AEEqFun.instLattice` even under local
  `[OrderTopology Bool]` or `[TopologicalLattice Bool]` (Fremlin 321H).
- `toMeasureAlgebra`: indicator map `{s : Set α // NullMeasurableSet s μ} → (α →ₘ[μ] Bool)`
  (Fremlin 321H).

**Targets.** On `[SFinite μ]`:
1. **Representatives and countable suprema** (Fremlin 241G). `⨆` agrees `μ`-a.e. with `iEssSup`,
   commutes with `TauCeti.L0.toAEEqFun`, and every subset realizes `sSup` as the supremum of a
   countable subset (`coeFn_iSup_aeEqFun`, `exists_countable_sSup_eq_biSup_aeEqFun`,
   `toAEEqFun_iSup_l0`, `coeFn_iSup_indicator_one`).
2. **Frame and coframe distributivity** (Meyer-Nieberg §1.1). `f ⊓ sSup s = ⨆ g ∈ s, f ⊓ g` and
   `f ⊔ sInf s = ⨅ g ∈ s, f ⊔ g`—the `CompleteDistribLattice` distributivity laws (proved as a
   theorem rather than a separate typeclass instance) (`inf_sSup_and_sup_sInf_aeEqFun`).
3. **Measure-algebra identification** (Fremlin 321H). `toMeasureAlgebra` preserves and reflects
   `≤ᵐ[μ]` and surjects onto `α →ₘ[μ] Bool` (`toMeasureAlgebra_le_iff`,
   `exists_toMeasureAlgebra_eq`).

**Route.** `isLUB_sSup`/`isGLB_sInf` lift §1.2 via `AEEqFun.coeFn_le` and `AEEqFun.coeFn_mk`. Frame
and coframe distributivity reduce to a countable realizing subset `t ⊆ s` and pointwise linear-order
distributivity. `instCompleteBooleanAlgebraAEEqFunBool` constructs an inline local
`OrderTopology Bool` (a `Prop`, hence proof-irrelevant) and extends `instCompleteLatticeAEEqFun`
directly, adding `compl`/`sdiff`/`himp` via `AEEqFun.comp`/`comp₂` and
`continuous_of_discreteTopology`; `toMeasureAlgebra` uses `NullMeasurableSet.toMeasurable_ae_eq`.

*Needs:* §1.1, §1.2; Mathlib `AEEqFun.instLattice`, `AEEqFun.coeFn_le`, `AEEqFun.coeFn_mk`,
`CompleteBooleanAlgebra`, `NullMeasurableSet.toMeasurable_ae_eq`; Tau Ceti
`TauCeti.L0.equivAEEqFun`, `TauCeti.L0.instLattice`, `TauCeti.L0.le_def`.

**Checks.**
- `α →ₘ[μ] β` satisfies `CompleteDistribLattice` (frame/coframe), not `CompletelyDistribLattice`:
  on `([0, 1], volume)` with `A_n = {n-th binary digit = 1}`, `f_{n,0} = 1_{A_n}`,
  `f_{n,1} = 1_{A_nᶜ}` gives `⨅ n, (f_{n,0} ⊔ f_{n,1}) = 1` while `⨆ c, ⨅ n, f_{n,c n} = 0`.
- On `Fin k` with `Measure.count`, `Fin k →ₘ[Measure.count] Bool` is order-isomorphic to
  `Set (Fin k)`.

### 2.2 Conditionally complete lattices on AEEqFun and TauCeti.L0, and metric convergence

**Definitions.** On `[SFinite μ]` for a second-countable pseudometrizable order-topological Borel
conditionally complete linear order `β` (Fremlin 241G; Meyer-Nieberg Lem. 2.6.1):
- `conditionallyCompleteLatticeAEEqFun`, `conditionallyCompleteLatticeOfOrderIso`, and
  `conditionallyCompleteLatticeL0`: polymorphic `@[instance_reducible]` builders extending
  `AEEqFun.instLattice` and `TauCeti.L0.instLattice` definitionally with junk values
  `AEEqFun.const α (sSup ∅)` / `sInf ∅`.
- `instConditionallyCompleteLatticeAEEqFunReal`, `instConditionallyCompleteLatticeAEEqFunNNReal`,
  `instConditionallyCompleteLatticeL0Real`, `instConditionallyCompleteLatticeL0NNReal`: concrete
  `scoped instance`s on `ℝ` and `ℝ≥0` (non-overlapping with §2.1's `CompleteLattice`).

**Targets.** On `[SFinite μ]`:
1. **Order-boundedness, representatives, and junk values** (Fremlin 241G). `BddAbove` in `α →ₘ[μ] ℝ`
   is equivalent to a common `μ`-a.e. real upper bound; `sSup` matches `iEssSup` on nonempty bounded
   sets and `0` on empty or unbounded real sets (`bddAbove_aeEqFun_real_iff`,
   `coeFn_sSup_aeEqFun_real`, `coeFn_sSup_aeEqFun_nnreal`, `csSup_empty_aeEqFun_real`,
   `csSup_of_not_bddAbove_aeEqFun_real`).
2. **Countable realization and `L⁰` compatibility.** Every nonempty bounded-above real set realizes
   `sSup` as the supremum of a countable nonempty subset, and `TauCeti.L0.toAEEqFun` preserves
   `sSup` (`exists_countable_sSup_eq_aeEqFun_real`, `toAEEqFun_sSup_l0_real`,
   `toAEEqFun_sSup_l0_nnreal`).
3. **Order-metric convergence.** On `[IsFiniteMeasure μ]`, every monotone bounded-above sequence in
   `TauCeti.L0 ℝ μ` converges in the `L⁰` metric to `⨆ n, f n` (`tendsto_l0_iSup_of_monotone`).

**Route.** `isLUB_csSup`/`isGLB_csInf` lift §1.2; `Real.sSup_empty` gives `0` junk values on `ℝ`.
In `bddAbove_aeEqFun_real_iff`, `iEssSup` constructs a measurable upper bound from any pointwise
bound `Y`. `tendsto_l0_iSup_of_monotone` converts a.e. convergence (`tendsto_atTop_ciSup`) via
`TauCeti.L0.tendsto_of_tendsto_ae`.

*Needs:* §1.2, §2.1; Mathlib `ConditionallyCompleteLattice`, `tendsto_atTop_ciSup`,
`Real.sSup_empty`; Tau Ceti `TauCeti.L0.instLattice`, `TauCeti.L0.tendsto_of_tendsto_ae`.

**Checks.**
- For `s ⊆ α →ₘ[μ] ℝ` unbounded on `[0, 1/2]` and identically `5` on `(1/2, 1]`, `¬ BddAbove s`
  yields `sSup s = 0` uniformly across `AEEqFun`, `TauCeti.L0`, and `Lp`.
- For `μ ≠ 0`, `α →ₘ[μ] ℝ` and `α →ₘ[μ] ℝ≥0` are not `CompleteLattice`s; for `μ = 0`, both are
  subsingletons.

### 2.3 Order-completeness and Banach-lattice properties of Lp ℝ p μ (0 ≤ p ≤ ∞)

**Definitions.**
- `instConditionallyCompleteLatticeLpReal` (`[SFinite μ]`, all `p : ℝ≥0∞`): scoped
  `ConditionallyCompleteLattice (Lp ℝ p μ)` extending `Lp.instLattice` definitionally (Meyer-Nieberg
  Lem. 2.6.1; Fremlin 243H, 244L).
- `conditionallyCompleteLatticeLpRealOfPosNeTop` (general `μ`, `p ≠ 0`, `p ≠ ∞`): explicit
  `@[instance_reducible]` Dedekind-complete builder localized to the σ-finite union of supports
  (Fremlin 244L for `1 ≤ p < ∞`, extended here to `0 < p < 1`).

**Targets.**
1. **Preservation of nonempty order-bounded extrema on `[SFinite μ]` (`0 ≤ p ≤ ∞`)** (Fremlin 241G,
   243H, 244L; Meyer-Nieberg Lem. 2.6.1). Coercion into `α →ₘ[μ] ℝ` preserves nonempty
   order-bounded `sSup`/`sInf`, representatives match `iEssSup`, and `sSup` is realized as the
   supremum of a countable nonempty subset (`coe_sSup_Lp_eq_sSup_image`,
   `coe_sInf_Lp_eq_sInf_image`, `coeFn_sSup_Lp`, `exists_countable_sSup_Lp`).
2. **Arbitrary-measure super Dedekind completeness (`0 < p < ∞`)** (Fremlin 244L for `1 ≤ p < ∞`,
   extended here to `0 < p < 1`). Every nonempty bounded-above subset of `Lp ℝ p μ` has a least
   upper bound realized by a countable nonempty subset, matching scoped `sSup` on `[SFinite μ]`
   (`exists_countable_isLUB_Lp_of_bddAbove`,
   `conditionallyCompleteLatticeLpRealOfPosNeTop_sSup_eq`).
3. **Order continuity and Levi/KB property (`1 ≤ p < ∞`, general `μ`)** (Meyer-Nieberg §2.4;
   Aliprantis–Burkinshaw Thm. 4.9). Nonempty upward-directed families `s` with `IsLUB s M` converge
   in `Lᵖ` norm along the order (`tendsto_norm_sub_of_directedOn_isLUB`), and nonempty nonnegative
   upward-directed norm-bounded sets `s` admit `M` with `IsLUB s M`, `‖M‖ = ⨆ f : s, ‖f.1‖`, and
   order-filter norm convergence (`exists_isLUB_and_norm_eq_iSup_Lp_of_directedOn`).
4. **`L^∞` `M`-space structure** (Meyer-Nieberg §2.4; Fremlin 243H, §364). For general `μ`,
   `BddAbove` in `Lp ℝ ∞ μ` is equivalent to being uniformly bounded above `μ`-a.e. by a constant
   (`bddAbove_Lp_top_iff`); on `[SFinite μ]`, `‖sSup s‖ = ⨆ f : s, ‖f.1‖` for nonempty nonnegative
   order-bounded `s` (`norm_sSup_Lp_top_of_nonneg`).

**Route.** On `[SFinite μ]`, `f₀ ≤ᵐ M ≤ᵐ g` yields `MemLp.mono'`. For general `μ` and `0 < p < ∞`,
`MemLp.aefinStronglyMeasurable` and `AEFinStronglyMeasurable.exists_set_sigmaFinite` produce
σ-finite supports `t₀, t₁` for `f₀, g`; on `t := t₀ ∪ t₁`,
`t.indicator (iEssSup (μ.restrict t) ...)` gives the global `IsLUB` since `f ≤ g = 0 = f₀ ≤ u` on
`tᶜ`. Order continuity uses `Lᵖ` dominated convergence on a monotone realizing sequence; Levi/KB
combines this with `MeasureTheory.Lp.exists_isLUB_mem_closure_of_directedOn`. `L^∞` uses
`eLpNorm_exponent_top` and `essSup_iEssSup_eq_iSup_essSup` (§1.2).

*Needs:* §1.2, §2.2; Mathlib `MeasureTheory.Lp.instLattice`, `MemLp.mono'`,
`MemLp.aefinStronglyMeasurable`, `AEFinStronglyMeasurable.exists_set_sigmaFinite`,
`memLp_top_const`, `Lp.norm_def`, `eLpNorm_exponent_top`; Tau Ceti
`MeasureTheory.Lp.exists_isLUB_mem_closure_of_directedOn`.

**Checks.**
- `Lp ℝ ∞ μ` fails norm order continuity (`1_{(0, 1/n]} ↓ 0` on `[0, 1]` with `‖·‖_∞ = 1`) and
  fails Dedekind completeness on non-localizable semifinite spaces (Fremlin 211G, 216D), whereas
  `0 < p < ∞` is super Dedekind complete on every measure space.
- `f_n = n · 1_{(0, 1/n]}` on `[0, 1]` is norm-bounded in `L¹` (`‖f_n‖₁ = 1`) yet not `BddAbove`;
  in `Lp ℝ ∞ μ`, `BddAbove` is one-sided (`f_n ≡ -n` is `BddAbove` by `0` without being
  norm-bounded), whereas norm-boundedness coincides with being both `BddAbove` and `BddBelow`.

## Layer 3: Directed families, measurable pasting, and limit theorems

### 3.1 Monotone realizing sequences for directed families

**Targets.** For nonempty `μ`-a.e. measurable upward- or downward-directed families on `[SFinite μ]`
(Neveu Prop. VI-1-1; Föllmer–Schied Thm. A.37):
1. **Almost-everywhere monotone convergence.** Every directed family in a complete
   (`exists_seq_monotone_ae_tendsto_iEssSup`, `exists_seq_antitone_ae_tendsto_iEssInf`) or
   `μ`-a.e. bounded-above/below conditionally complete
   (`exists_seq_monotone_ae_tendsto_iEssSup_of_bddAbove`,
   `exists_seq_antitone_ae_tendsto_iEssInf_of_bddBelow`) linear order admits an index sequence
   `u : ℕ → ι` along which `X (u n)` converges monotonically `μ`-a.e. to `iEssSup`/`iEssInf`.
2. **Convergence in measure and in `TauCeti.L0`.** On `[IsFiniteMeasure μ]`, `μ`-a.e. bounded-above
   upward-directed real families (and nonempty bounded-above directed subsets of `TauCeti.L0 ℝ μ`)
   admit a monotone realizing sequence converging in measure and in the `L⁰` metric
   (`exists_seq_monotone_tendstoInMeasure_iEssSup`, `exists_seq_monotone_tendsto_l0_sSup`).

**Route.** Enumerate a nonempty countable realizing subfamily `J` (§1.1) as `j : ℕ → ι` and choose
`u (n + 1)` above `u n` and `j (n + 1)` by directedness, so the running finite prefix
`V_n := ⨆ k ≤ n, X (j k)` satisfies `V_n ≤ᵐ[μ] X (u n) ≤ᵐ[μ] iEssSup μ X`. Intersecting the
countably many conull comparison events and sandwiching between `V_n ↑ iEssSup μ X` and
`iEssSup μ X` gives a.e. convergence (`tendsto_atTop_iSup`/`ciSup`), upgraded on
`[IsFiniteMeasure μ]` by `tendstoInMeasure_of_tendsto_ae` and `TauCeti.L0.tendsto_of_tendsto_ae`.

*Needs:* §1.1, §1.2, §2.2; Mathlib `Set.Countable.exists_eq_range`, `tendsto_atTop_iSup`,
`tendsto_atTop_ciSup`, `tendstoInMeasure_of_tendsto_ae`; Tau Ceti
`TauCeti.L0.tendsto_of_tendsto_ae`.

**Checks.**
- On `{0, 1}` with uniform probability, `X 0 = (1, 0)` and `X 1 = (0, 1)` are not directed and no
  sequence drawn from `{X 0, X 1}` converges a.e. to `iEssSup = (1, 1)`.

### 3.2 Finite and countable m-measurable pasting, pasting hulls, and ε-approximation

**Definitions.** Without additive structure on `β` (Neveu §VI-1; Karatzas–Shreve App. A §A.1):
- `IsPasteClosedAE`: for `i, j` and `MeasurableSet[m] A`, some `X k =ᵐ[μ] A.piecewise (X i) (X j)`.
- `IsCountablyPasteClosedAE`: for any countable pairwise disjoint `m`-measurable partition `(A n)`
  of `Set.univ` and `u : ℕ → ι`, some `X k` agrees `μ`-a.e. with `X (u n)` on each `A n`.
- `PasteTree` (with `instNonemptyPasteTree`), `PasteTree.eval`, and `finsetSupClosure`: formal
  binary `m`-measurable decision trees and nonempty finite-supremum closure.

**Targets.**
1. **Basic closure and measurability.** `IsPasteClosedAE` matches indicator sums on
   `[AddZeroClass β]`, follows from `IsCountablyPasteClosedAE`, and `PasteTree.eval` preserves `m`-
   and `μ`-a.e. measurability (`isPasteClosedAE_iff_indicator_add`,
   `IsCountablyPasteClosedAE.isPasteClosedAE`, `PasteTree.measurable_eval`,
   `PasteTree.aemeasurable_eval`).
2. **Lattice and directedness closure** (Neveu §VI-1; Karatzas–Shreve App. A §A.1). For families
   agreeing `μ`-a.e. with `m`-measurable functions (`∃ f, Measurable[m] f ∧ X i =ᵐ[μ] f`),
   `IsPasteClosedAE m μ` implies binary join/meet closure and upward/downward directedness
   (`IsPasteClosedAE.exists_ae_eq_sup`, `IsPasteClosedAE.exists_ae_eq_inf`,
   `IsPasteClosedAE.directed_le`, `IsPasteClosedAE.directed_ge`).
3. **Hull invariance on `[SFinite μ]`.** `PasteTree.eval` is always `IsPasteClosedAE m μ`
   (`isPasteClosedAE_pasteTree_eval`), is upward-directed whenever every `X i` is `Measurable[m]`
   (`directed_le_pasteTree_eval`), and preserves `iEssSup` for `μ`-a.e. measurable `X` (`m ≤ m0`,
   plus nonempty `μ`-a.e. bounded-above on `ℝ`: `iEssSup_pasteTree_eval_ae_eq`,
   `iEssSup_pasteTree_eval_real_ae_eq`); `finsetSupClosure` is upward-directed
   (`directed_le_finsetSupClosure`) and preserves `iEssSup` (`iEssSup_finsetSupClosure_ae_eq`,
   `iEssSup_finsetSupClosure_real_ae_eq`).
4. **Global and local `ε`-approximation.** For nonempty `μ`-a.e. bounded-above `m`-a.e. measurable
   real families on `[SFinite μ]`, countable pasting yields `iEssSup μ X - ε ≤ᵐ[μ] X k`
   (`exists_sub_eps_le_of_isCountablyPasteClosedAE`), while finite pasting yields `ε`-`δ`
   in-measure approximation on `[IsFiniteMeasure μ]` (`exists_measure_lt_of_isPasteClosedAE`) and
   `L¹` `ε`-approximation when every `X i` and `iEssSup μ X` are integrable
   (`exists_integral_sub_lt_of_isPasteClosedAE`).

**Route.** Indicator-sum equivalence uses `Set.indicator_add_compl_eq_piecewise`; countable pasting
specializes to `(A, Aᶜ, ∅, …)`. Given `m`-measurable `f, g` with `X i =ᵐ f`, `X j =ᵐ g`, pasting on
`{ω | g ω ≤ f ω}` yields `X i ⊔ X j` without trimming `μ`; `directed_le_pasteTree_eval` combines
this with `PasteTree.measurable_eval` (using `m`-measurability), whereas
`iEssSup_pasteTree_eval_ae_eq` needs only `AEMeasurable` and `m ≤ m0` (induction on tree height).
For global `ε`-approximation, choose `m`-measurable representatives `f i =ᵐ[μ] X i`, take the
`m`-measurable representative `M := iEssSup μ f` of `iEssSup μ X` (§1.2), and paste a monotone
realizing sequence `u` (§3.1) along the `m`-measurable partition
`disjointed (fun n ↦ {ω | M ω - ε ≤ f (u n) ω})`, absorbing the null complement into cell `0`.

*Needs:* §1.2, §3.1; Mathlib `Set.indicator_add_compl_eq_piecewise`, `Measurable.piecewise`,
`measurableSet_le`, `Finset.sup'`, `disjointed`.

**Checks.**
- `m`-measurability is required in `IsPasteClosedAE.directed_le`: for `m = ⊥`, `{1_A, 1_{Aᶜ}}`
  (`0 < μ A < μ Set.univ`) is vacuously `IsPasteClosedAE ⊥ μ` yet not directed.
- Finite pasting does not yield global `ε`-approximation: on `[0, 1]` with Borel pasting, the finite
  Borel-pasting hull of `X_n = (Set.Ioi (1 / (n + 1) : ℝ)).indicator 1` is finitely paste-closed
  with `iEssSup = 1`, yet every member uses finitely many thresholds and vanishes on some `(0, δ]`,
  so none satisfies `1 - 1/2 ≤ᵐ X_k`.

### 3.3 Monotone convergence, uncountable directed-net Fatou, and dominated convergence

**Definitions.** For a filter `l : Filter ι` and a second-countable order-topological Borel
`[CompleteLinearOrder β]`:
- `essLiminf` (`essLiminf μ l X := iEssSup μ (fun s : {s // s ∈ l} ↦ iEssInf μ (X ∘ Subtype.val))`)
  and `essLimsup` (dual).

**Targets.** On `[SFinite μ]` (Neveu Prop. VI-1-1; El Karoui App. A.1–A.2), assuming `μ`-a.e.
measurability (`AEStronglyMeasurable` in Target 5):
1. **Pointwise agreement on countable bases.** For `[Countable ι]` and `[l.IsCountablyGenerated]`
   in a complete linear order `β`, `essLiminf`/`essLimsup` agree `μ`-a.e. with pointwise
   `Filter.liminf`/`Filter.limsup` (`essLiminf_ae_eq_liminf_of_countable`,
   `essLimsup_ae_eq_limsup_of_countable`).
2. **Lebesgue monotone convergence for directed `ℝ≥0∞` families.** `∫⁻` commutes with upward
   `iEssSup` (`lintegral_iEssSup_eq_iSup_lintegral`), satisfies `∫⁻ iEssInf μ X ≤ ⨅ i, ∫⁻ X i` in
   general (`lintegral_iEssInf_le_iInf_lintegral`), and commutes with nonempty downward `iEssInf`
   given a finite-integral member (`lintegral_iEssInf_eq_iInf_lintegral`).
3. **Net Fatou and reverse Fatou.** For any filter `l`, `∫⁻ (essLiminf μ l X) ≤ liminf_l ∫⁻ X i`
   (`lintegral_essLiminf_le_liminf_lintegral`); for `[l.NeBot]` and a `μ`-a.e. measurable
   `G : α → ℝ≥0∞` with `∫⁻ G ≠ ∞` eventually bounding `X i ≤ᵐ[μ] G` along `l`,
   `limsup_l ∫⁻ X i ≤ ∫⁻ (essLimsup μ l X)` (`limsup_lintegral_le_lintegral_essLimsup`).
4. **Bochner Beppo Levi.** Nonempty upward-directed (resp. downward-directed) integrable real
   families with bounded-above (resp. bounded-below) integrals admit a `μ`-a.e. real bound, have
   integrable extremum, and commute with `∫` (`integrable_and_integral_iEssSup_of_directed`,
   `integrable_and_integral_iEssInf_of_directed`).
5. **Net dominated convergence.** For `[l.NeBot]`, `E`-valued nets eventually dominated `μ`-a.e. by
   `G ∈ L¹` with `essLimsup μ l ‖X i - X_lim‖ₑ =ᵐ 0` converge in `L¹` and Bochner integral (using
   Mathlib's zero-integral convention when `E` is incomplete)
   (`tendsto_eLpNorm_one_of_essLimsup_enorm_sub_ae_eq_zero`,
   `tendsto_integral_of_essLimsup_enorm_sub_ae_eq_zero`).

**Route.** Directed `lintegral` convergence extracts a monotone realizing sequence (§3.1) and
applies `lintegral_iSup_ae` (subtracting from `X i₀` downward). Tail essential infima over `s ∈ l`
are upward-directed (via `s₁ ∩ s₂ ∈ l`), yielding net Fatou and reverse Fatou (`[l.NeBot]` ensures
nonempty tails for downward `lintegral` convergence under `G`). For Bochner Beppo Levi, pick
`i₀ : ι` and set `Y_i := (X_i - X_{i₀})⁺`; directedness bounds `∫ Y_i ≤ ∫ X_k - ∫ X_{i₀}`
uniformly, so `ℝ≥0∞` directed monotone convergence gives `∫⁻ (iEssSup ofReal Y_i) < ∞` and hence a
`μ`-a.e. finite real bound `X_{i₀} + (iEssSup ofReal Y_i).toReal`, after which §3.1 supplies a
monotone realizing sequence and `integral_tendsto_of_tendsto_of_monotone` finishes. For net
dominated convergence, `‖X_lim‖ₑ - ‖G‖ₑ` is bounded on each late tail `s ∈ l` by
`iEssSup_{i ∈ s} ‖X i - X_lim‖ₑ`, giving `‖X_lim‖ ≤ G` a.e. via `essLimsup =ᵐ 0` before applying
reverse Fatou to `‖X i - X_lim‖ₑ ≤ 2 * ‖G‖ₑ`.

*Needs:* §1.2, §1.3, §3.1; Mathlib `lintegral_iSup_ae`, `Filter.IsCountablyGenerated`,
`integral_tendsto_of_tendsto_of_monotone`, `eLpNorm`.

**Checks.**
- `[l.IsCountablyGenerated]` is needed in `essLiminf_ae_eq_liminf_of_countable`: for binary-digit
  indicators `1_{A_n}` on `[0, 1]` and a non-principal ultrafilter `l`, `essLiminf =ᵐ 0`, whereas
  off the countable dyadic rationals `x ↦ 1 - x` complements every digit and hence complements
  `Filter.liminf X l`; a conull zero set and its reflection would intersect, contradicting
  complementation.
- A finite-integral member is needed in `lintegral_iEssInf_eq_iInf_lintegral`:
  `X n = (Set.Ici (n : ℝ)).indicator 1` on `(ℝ, volume)` has `∫⁻ X n = ∞` while `iEssInf = 0`.

## Layer 4: Commutation and dynamic programming with conditional expectations

### 4.1 condLExp sequential/indicator foundations and general inequalities

**Targets.** For `hm : m ≤ m0` (Neveu §VI-1; El Karoui I.1.14):
1. **`condLExp` primitives.** On `[SigmaFinite (μ.trim hm)]`, for `μ`-a.e. measurable `ℝ≥0∞`
   sequences/functions and `MeasurableSet[m] A`, `condLExp` satisfies sequential monotone
   convergence, sequential Fatou, and `m`-measurable indicator extraction
   (`condLExp_iSup_of_monotone`, `condLExp_liminf_le`, `condLExp_indicator`).
2. **General `condLExp` and Bochner `condExp` inequalities.** On `[SigmaFinite (μ.trim hm)]`,
   `iEssSup` of conditional expectations lies `μ`-a.e. below the conditional expectation of
   `iEssSup` (and dually for `iEssInf`) for `μ`-a.e. measurable `ℝ≥0∞` families
   (`iEssSup_condLExp_le_condLExp_iEssSup`, `condLExp_iEssInf_le_iEssInf_condLExp`), and for
   nonempty integrable real families admitting a common `μ`-a.e. upper (resp. lower) bound with
   `Integrable (iEssSup μ X) μ` (resp. `Integrable (iEssInf μ X) μ`)
   (`iEssSup_condExp_le_condExp_iEssSup`, `condExp_iEssInf_le_iEssInf_condExp`).
3. **Relative conditional expectation inequality.** On `[SFinite μ]`, for a nonempty
   `m`-`σ`-integrable family `X` with a common `μ`-a.e. upper bound, `m`-`σ`-integrable
   `iEssSup μ X`, and supplied witnesses `IsRelativeCondExp hm μ (X i) (g i)` and
   `IsRelativeCondExp hm μ (iEssSup μ X) gSup`, `iEssSup μ g ≤ᵐ[μ] gSup`
   (`iEssSup_le_of_isRelativeCondExp`).

**Route.** `condLExp_iSup_of_monotone` tests `ae_eq_condLExp` via `setLIntegral_condLExp` and
`lintegral_iSup_ae`; `condLExp_liminf_le` applies it to tail infima; `condLExp_indicator` uses
`ae_eq_condLExp` (or `TauCeti.MeasureTheory.condLExp_mul_of_measurable_left`). Each `iEssSup`
inequality applies monotonicity (`condLExp_mono`, `condExp_mono`, `TauCeti.IsRelativeCondExp.ae_le`)
with `SigmaFinite.of_trim hm` where trimmed σ-finiteness is in scope.

*Needs:* §1.2; Mathlib `ae_eq_condLExp`, `setLIntegral_condLExp`, `lintegral_iSup_ae`,
`condExp_mono`, `SigmaFinite.of_trim`; Tau Ceti `TauCeti.IsRelativeCondExp.ae_le`,
`TauCeti.MeasureTheory.condLExp_mul_of_measurable_left`.

**Checks.**
- Integrability of `iEssSup μ X` is required in `iEssSup_condExp_le_condExp_iEssSup`: on
  `((0, 1], volume)` with `m = ⊥`, `X_n = n · 1_{(0, 1/n]}` has `μ[X_n | ⊥] = 1`, whereas
  `∫⁻ (iEssSup μ X)⁺ = ∞`, so `iEssSup μ X` is nonintegrable and Bochner `condExp` returns `0`.
- Inequalities can be strict without directedness: for a fair coin with `m = ⊥`, `X 0 = 1_H`,
  `X 1 = 1_T`, `iEssSup μ[X i | ⊥] = 1/2 < 1 = μ[iEssSup X | ⊥]`.

### 4.2 Commutation for directed families (condLExp, condExpKernel, condExp, IsRelativeCondExp)

**Targets.** For `hm : m ≤ m0` and nonempty directed families (Neveu Prop. VI-1-1; El Karoui
App. A.2; Karatzas–Shreve App. A §A.1):
1. **`condLExp` commutation and net conditional Fatou.** On `[SigmaFinite (μ.trim hm)]`, for
   `μ`-a.e. measurable `ℝ≥0∞` families, `condLExp` commutes with upward `iEssSup`, commutes with
   downward `iEssInf` when some `μ⁻[X i₀ | m] ≠ ∞` a.e., and satisfies net conditional Fatou along
   any filter `l` (`condLExp_iEssSup_ae_eq`, `condLExp_iEssInf_ae_eq`, `condLExp_essLiminf_le`).
2. **Regular conditional probability kernel.** On `[StandardBorelSpace α] [IsFiniteMeasure μ]`,
   `condLExp` equals integration against `ProbabilityTheory.condExpKernel` for `μ`-a.e. measurable
   `ℝ≥0∞` functions, and kernel integration commutes with upward `iEssSup`
   (`condLExp_ae_eq_lintegral_condExpKernel`, `lintegral_condExpKernel_iEssSup_ae_eq`).
3. **Bochner `condExp` commutation.** On `[SigmaFinite (μ.trim hm)]`, `condExp` commutes with
   upward `iEssSup` for integrable families with bounded-above integrals
   (`condExp_iEssSup_ae_eq_of_bddAbove_integral`) or `μ`-a.e. measurable families with an `L¹` lower
   bound, a common `μ`-a.e. upper bound, and `Integrable (iEssSup μ X) μ`
   (`condExp_iEssSup_ae_eq_of_l1_lowerBound`, deducing `∀ i, Integrable (X i) μ`), and with downward
   `iEssInf` for integrable families with bounded-below integrals
   (`condExp_iEssInf_ae_eq_of_bddBelow_integral`).
4. **Relative conditional expectation commutation.** On `[SFinite μ]`, for a nonempty upward
   `m`-`σ`-integrable family `X` with a common `μ`-a.e. upper bound, `m`-`σ`-integrable
   `iEssSup μ X`, and supplied witnesses `IsRelativeCondExp hm μ (X i) (g i)`, `iEssSup μ g` is a
   relative conditional expectation of `iEssSup μ X` (`isRelativeCondExp_iEssSup`).

**Route.** Extract a monotone realizing sequence `u` (§3.1). `condLExp_iSup_of_monotone` (§4.1)
gives `condLExp` commutation, and applying it to tail infima over `s ∈ l` yields net conditional
Fatou; downward commutation subtracts from `X i₀` via `condLExp_add_left`. The kernel bridge tests
`ae_eq_condLExp` via `compProd_trim_condExpKernel` and `lintegral_compProd`. Bochner commutation
under bounded integrals combines §3.3 with
`TauCeti.IsRelativeCondExp.ae_monotone_and_tendsto_of_monotone`; the `L¹`-lower-bound theorem
sandwiches `W ≤ᵐ X i ≤ᵐ iEssSup μ X` via `integrable_of_le_of_le` to deduce `∀ i, Integrable (X i)`
and `∫ X i ≤ ∫ iEssSup μ X`, reducing directly to the bounded-integral theorem. For
`isRelativeCondExp_iEssSup`, a common disjoint `m`-measurable integrability cover `(A_k)` for
`X (u 0)` and `iEssSup μ X` makes `g (u n)` increase on each `A_k` to an integrable limit `G` whose
support lies in the union of the σ-finite supports of `g (u n)`, yielding
`IsRelativeCondExp hm μ (iEssSup μ X) G` and `G =ᵐ[μ] iEssSup μ g` by `IsRelativeCondExp.ae_le`.

*Needs:* §3.1, §3.3, §4.1; Mathlib `compProd_trim_condExpKernel`,
`MeasureTheory.Measure.lintegral_compProd`, `integrable_of_le_of_le`, `SigmaFinite.of_trim`;
Tau Ceti `TauCeti.IsRelativeCondExp.ae_monotone_and_tendsto_of_monotone`,
`MeasureTheory.Integrable.isRelativeCondExp_condExp`.

**Checks.**
- `μ⁻[X i₀ | m] ≠ ∞` a.e. in `condLExp_iEssInf_ae_eq` is strictly weaker than `∫⁻ X i₀ ≠ ∞` (take
  `m = m0`, `X_n ≡ 1 / (n + 1)` on `(ℝ, volume)`) and cannot be dropped: on `((0, 1], volume)` with
  `m = ⊥` (so `μ.trim bot_le` is finite, hence σ-finite), `X_n = ∞ · 1_{(0, 1/(n+1)]}` has
  `μ⁻[X_n | ⊥] ≡ ∞` while `iEssInf = 0` a.e.
- The hypotheses of `condExp_iEssSup_ae_eq_of_l1_lowerBound` strictly imply those of
  `condExp_iEssSup_ae_eq_of_bddAbove_integral` (via `W ≤ᵐ X i ≤ᵐ iEssSup μ X` and
  `sup_i ∫ X i ≤ ∫ iEssSup μ X`); the converse fails on a probability space for `X_n ≡ -n`, which
  has bounded-above integrals yet no `L¹` lower bound.

### 4.3 Pasting stability of conditional expectations and dynamic programming (tower law)

**Targets.** For `m ≤ m0` and `m₁ ≤ m₂ ≤ m0` (Neveu §VI-1; El Karoui I.1.14; Karatzas–Shreve App. A
§A.1):
1. **Pasting stability and directedness.** `IsPasteClosedAE m μ` transfers to `condLExp`
   (`AEMeasurable`) and `condExp` (`Integrable`) on `[SigmaFinite (μ.trim hm)]`, and to supplied
   witnesses `IsRelativeCondExp hm μ (X i) (g i)` of `m`-`σ`-integrable families on general `μ`,
   making each conditioned family upward-directed (`IsPasteClosedAE.condLExp`,
   `IsPasteClosedAE.directed_condLExp_le`, `IsPasteClosedAE.condExp`,
   `IsPasteClosedAE.directed_condExp_le`, `IsPasteClosedAE.isRelativeCondExp`).
2. **`PasteTree.eval` commutation.** On `[SigmaFinite (μ.trim hm)]`, `condLExp` (`AEMeasurable`)
   and `condExp` (`Integrable`) commute `μ`-a.e. with `PasteTree.eval`
   (`condLExp_pasteTree_eval_ae_eq`, `condExp_pasteTree_eval_ae_eq`).
3. **Dynamic programming tower law.** For nonempty `m₂`-paste-closed `X`, iterated conditional
   essential suprema collapse to `m₁`: under `[SigmaFinite (μ.trim (hm₁₂.trans hm₂))]` for
   `μ`-a.e. measurable `ℝ≥0∞` families (`condLExp_iEssSup_condLExp_ae_eq`) and integrable real
   families with `BddAbove (Set.range (∫ X · ∂μ))` (`condExp_iEssSup_condExp_ae_eq`), and on
   `[SFinite μ]` for `m₁`-`σ`-integrable families with supplied witnesses `g₂`, `g₁`, a common
   `μ`-a.e. upper bound on `g₂`, and `m₁`-`σ`-integrable `iEssSup μ g₂`
   (`isRelativeCondExp_iEssSup_tower`).

**Route.** Indicator-sum equivalence (§3.2) with `condLExp_indicator`/`condLExp_add_left`,
`condExp_indicator`/`condExp_add`, or `TauCeti.IsRelativeCondExp.indicator`/`add` gives pasting
stability and `PasteTree` commutation; `IsPasteClosedAE.directed_le` (§3.2) then gives
upward-directedness. Applying §4.2 and collapsing nested conditional expectations
(`TauCeti.MeasureTheory.condLExp_condLExp_of_le`, `condExp_condExp_of_le`, or
`TauCeti.IsRelativeCondExp.isRelativeCondExp_of_le`) yields the tower laws.

*Needs:* §1.2, §3.2, §4.1, §4.2; Mathlib `condExp_indicator`, `condExp_add`,
`condExp_condExp_of_le`, `integral_condExp`, `SigmaFinite.of_trim`; Tau Ceti
`TauCeti.MeasureTheory.condLExp_condLExp_of_le`, `TauCeti.IsRelativeCondExp.indicator`,
`TauCeti.IsRelativeCondExp.add`, `TauCeti.IsRelativeCondExp.isRelativeCondExp_of_le`.

**Checks.**
- `m₂`-pasting closure is required: for `m₁ = ⊥`, `m₂ = σ(ξ)` (fair coin `ξ ∈ {±1}`), and
  `X = {ξ, -ξ}`, `iEssSup μ[X_i | m₂] = 1` has `m₁`-expectation `1 ≠ 0 = iEssSup μ[X_i | m₁]`.

## Layer 5: Infinite-horizon discrete-time Snell envelope and optimal stopping

### 5.1 Stopping-time families, infinite-horizon Snell envelopes, and Bellman equation

**Definitions.** For `𝓕 : Filtration ℕ m0`:
- `BoundedStoppingTimeFrom` (`BoundedStoppingTimeFrom.const`,
  `instNonemptyBoundedStoppingTimeFrom`, `BoundedStoppingTimeFrom.toFiniteHorizonStoppingTime`,
  `BoundedStoppingTimeFrom.paste`), `AFiniteStoppingTimeFrom` (`BoundedStoppingTimeFrom.toAFinite`,
  `instNonemptyAFiniteStoppingTimeFrom`), `IntegrableStoppingTimeFrom`
  (`BoundedStoppingTimeFrom.toIntegrable`, Ferguson §3.1: `μ`-a.s. finite stopping times `τ ≥ n`
  with integrable stopped payoff `stoppedValue Y τ`).
- `snellEnvelopeInf` (bounded `τ ≥ n`, Neveu §VI-1), `snellEnvelopeFin` (a.s.-finite `τ ≥ n` with
  integrable stopped payoff, Ferguson §3.1), `snellEnvelopeENNReal` (`ℝ≥0∞` `condLExp` over bounded
  `τ ≥ n`).

**Targets.** On `[SigmaFiniteFiltration μ 𝓕]` (or `[IsFiniteMeasure μ]` / `[SFinite μ]` as noted):
1. **Adaptedness & `ℝ≥0∞` envelope** (El Karoui I.1.15–1.19; D&M B App. I.22). All three envelopes
   are adapted unconditionally (`stronglyAdapted_snellEnvelopeInf`,
   `stronglyAdapted_snellEnvelopeFin`, `measurable_snellEnvelopeENNReal`); for `𝓕`-adapted `ℝ≥0∞`
   rewards `Y`, `snellEnvelopeENNReal` solves Bellman's equation, is the least dominating
   `condLExp`-supermartingale, and matches a.s.-finite stopping times
   (`snellEnvelopeENNReal_bellman`, `snellEnvelopeENNReal_le_of_condLExp_supermartingale`,
   `snellEnvelopeENNReal_ae_eq_iEssSup_afinite`).
2. **Pasting, supermartingale minimality, & Bellman** (Neveu Prop. VI-1-1; Föllmer–Schied
   §§6.1–6.2; D&M B App. I.22–23). Bounded stopped payoffs are `𝓕 n`-paste-closed
   (`stoppedValue_boundedStoppingTimeFrom_paste`,
   `isPasteClosedAE_stoppedValue_boundedStoppingTimeFrom`), with upward-directed conditional
   expectations when `∀ k, Integrable (Y k) μ` (`directed_condExp_boundedStoppingTimeFrom`). Under
   `∀ k, Integrable (Y k) μ` and `BddAbove (Set.range (∫ stoppedValue Y · ∂μ))` over
   `BoundedStoppingTimeFrom 𝓕 0`, `snellEnvelopeInf` is integrable with integral equal to the
   supremum (`integrable_and_integral_snellEnvelopeInf`), and with `StronglyAdapted 𝓕 Y` it
   dominates `Y`, is a supermartingale, and solves `Z_n =ᵐ Y_n ⊔ μ[Z_{n+1} | 𝓕_n]`
   (`le_snellEnvelopeInf_ae`, `supermartingale_snellEnvelopeInf`,
   `snellEnvelopeInf_ae_eq_sup_condExp`); under `∀ k, Integrable (Y k) μ`, it lies below every
   dominating supermartingale from `n` (`snellEnvelopeInf_le_of_supermartingale`).
3. **Finite-horizon limit** (Neveu Prop. VI-1-2). For `StronglyAdapted 𝓕 Y` with
   `∀ k, Integrable (Y k) μ`, `TauCeti.snellEnvelope` increases in `N`
   (`snellEnvelope_mono_horizon`) and agrees when `Y` is stationary
   (`snellEnvelopeInf_ae_eq_snellEnvelope_of_stationary`); under bounded bounded-stopping
   expectations it converges to `snellEnvelopeInf` a.e. and in `L¹`
   (`ae_tendsto_snellEnvelope_snellEnvelopeInf`,
   `tendsto_eLpNorm_one_snellEnvelope_snellEnvelopeInf`).
4. **Class `(D)` & `snellEnvelopeFin`** (Neveu §VI-1; D&M B App. I.22). For `StronglyAdapted 𝓕 Y`
   on `[IsFiniteMeasure μ]`, an `L¹` majorant gives `TauCeti.IsClassD` (`isClassD_of_ae_abs_le`),
   making a.s.-finite stopped values uniformly integrable
   (`IsClassD.uniformIntegrable_afiniteStoppingTimeFrom`). On `[SFinite μ]`, under
   `∀ k, Integrable (Y k) μ` and a common `μ`-a.e. upper bound on `{μ[stoppedValue Y τ | 𝓕 n]}`
   over `IntegrableStoppingTimeFrom 𝓕 μ Y n`, `snellEnvelopeInf ≤ᵐ snellEnvelopeFin`
   (`snellEnvelopeInf_ae_le_snellEnvelopeFin`); equality holds under `TauCeti.IsClassD` on
   `[IsFiniteMeasure μ]` (`snellEnvelopeFin_ae_eq_snellEnvelopeInf_of_isClassD`) or on
   `[SigmaFiniteFiltration μ 𝓕]` under `∀ k, Integrable (Y k) μ`, an `L¹` lower bound, and bounded
   bounded-stopping expectations (`snellEnvelopeFin_ae_eq_snellEnvelopeInf_of_l1_lowerBound`).

**Route.** §1.2 gives adaptedness; for `ℝ≥0∞`, `{σ ≤ N}.indicator Y_σ ≤ Y_{σ ⊓ N}` passes via §4.1.
Splitting `τ ≥ n` on `{τ = n}` with §4.3 gives Bellman;
`Supermartingale.condExp_stoppedValue_ae_le` gives minimality; truncating `σ` at `σ ⊓ N` equates
the envelopes.

*Needs:* §1.2, §3.2, §3.3, §4.1, §4.3; Mathlib `integrable_stoppedValue`, `Supermartingale`;
Tau Ceti `IsStoppingTime.piecewise`, `TauCeti.snellEnvelope`,
`TauCeti.condExp_stoppedValue_le_snellEnvelope`, `TauCeti.condExp_stoppedValue_optimalStoppingTime`,
`TauCeti.IsClassD`, `MeasureTheory.Supermartingale.condExp_stoppedValue_ae_le`.

**Checks.**
- For a simple symmetric random walk `S` (`S_0 = 0`) hitting `1` at `τ₁`,
  `Y_k = S_{k ∧ τ₁} - max(0, k - τ₁)` has `snellEnvelopeInf 0 = 0 < 1 = snellEnvelopeFin 0` (class
  `(D)` or an `L¹` lower bound is needed).
- The common upper bound in `snellEnvelopeInf_ae_le_snellEnvelopeFin` is needed for real `iEssSup`:
  for a simple symmetric random walk starting at `1` with `𝓕_0 = ⊥`, `snellEnvelopeInf 0 = 1`,
  whereas hitting times of `K > 1` have constant payoff `K`, making the `IntegrableStoppingTimeFrom`
  family unbounded so real `iEssSup` defaults to `0 < 1`.

### 5.2 Doob decomposition, stopped martingale property, and ε-optimal stopping times

**Definitions.**
- `snellCompensator` (`predictablePart (-snellEnvelopeInf μ 𝓕 Y) 𝓕 μ`) and `snellMartingale`
  (`snellEnvelopeInf μ 𝓕 Y + snellCompensator μ 𝓕 Y`).
- `epsOptimalStoppingTime` (`hittingAfter (Z - Y) (Set.Iic ε) n`), `optimalStoppingTimeInf`
  (`ε = 0`), `optimalStoppingTimeFin` (`hittingAfter (Z^f - Y) (Set.Iic 0) n`), and
  `greatestOptimalStoppingTimeInf` (`hittingAfter (fun k ↦ A (k + 1) - A k) (Set.Ioi 0) n`,
  Peskir–Shiryaev Ch. I §1.1 Thm. 1.4).

**Targets.**
1. **Stopping times and ordering.** All four hitting times are `IsStoppingTime 𝓕` (under
   `StronglyAdapted 𝓕 Y` for the first three, unconditionally for `ν_n^*`), `τ_n^ε` is antitone in
   `ε`, and on `[SigmaFiniteFiltration μ 𝓕]` under `StronglyAdapted 𝓕 Y`, `∀ k, Integrable (Y k) μ`,
   and bounded bounded-stopping expectations, `τ_n^*` agrees `μ`-a.e. with hitting `{0}` and
   `τ_n^* ≤ᵐ[μ] ν_n^*` (`isStoppingTime_epsOptimalStoppingTime`,
   `isStoppingTime_optimalStoppingTimeInf`, `isStoppingTime_optimalStoppingTimeFin`,
   `isStoppingTime_greatestOptimalStoppingTimeInf`,
   `optimalStoppingTimeInf_ae_eq_hittingAfter_zero`, `epsOptimalStoppingTime_anti`,
   `optimalStoppingTimeInf_ae_le_greatestOptimalStoppingTimeInf`).
2. **Doob decomposition and slackness** (Neveu Prop. VI-1-3). On `[SigmaFiniteFiltration μ 𝓕]`
   under `StronglyAdapted 𝓕 Y`, `∀ k, Integrable (Y k) μ`, and bounded bounded-stopping
   expectations, `Z = M - A` with `A_0 = 0`, `A` strongly predictable and a.e. nondecreasing, `M` a
   martingale, and `A_{k+1} = A_k` a.e. on `{k < τ_n^*}` for `n ≤ k`
   (`doob_decomposition_snellEnvelopeInf`,
   `snellCompensator_succ_ae_eq_of_lt_optimalStoppingTimeInf`).
3. **Stopped martingale property** (Neveu Prop. VI-1-3). Under the same hypotheses, `Z^{τ_n^*}` and
   `Z^{τ_n^ε}` (`ε ≥ 0`) are martingales from `n` onward
   (`condExp_stoppedProcess_snellEnvelopeInf_optimalStoppingTimeInf`,
   `condExp_stoppedProcess_snellEnvelopeInf_epsOptimalStoppingTime`).
4. **A.s. finiteness of `τ_n^ε`, class `(D)`, and `ε`-optimality** (Neveu Props. VI-1-3, VI-1-4;
   D&M B App. I.22). On `[IsFiniteMeasure μ]` under `StronglyAdapted 𝓕 Y`,
   `∀ k, Integrable (Y k) μ`, and bounded bounded-stopping expectations, `τ_n^ε < ⊤` a.s. for
   `ε > 0` without class `(D)` (`epsOptimalStoppingTime_ae_lt_top`); under `StronglyAdapted 𝓕 Y`
   and `TauCeti.IsClassD`, class `(D)` passes to `snellEnvelopeInf` (`IsClassD.snellEnvelopeInf`)
   and yields `Integrable (stoppedValue Y τ_n^ε) μ` with `Z_n - ε ≤ᵐ[μ] μ[Y_{τ_n^ε} | 𝓕_n]`
   (`sub_eps_le_condExp_stoppedValue_epsOptimalStoppingTime`).

**Route.** `Adapted.isStoppingTime_hittingAfter` gives stopping-time measurability (noting
`A (k + 1) - A k = μ[-(Z (k + 1) - Z k) | 𝓕 k]` is `𝓕 k`-measurable). Bellman's equation (§5.1)
forces `ΔA_{k+1} = 0` on `{k < τ_n^*}` for `n ≤ k`, giving `τ_n^* ≤ᵐ ν_n^*` and the stopped
martingale property. For `epsOptimalStoppingTime_ae_lt_top`,
`V_k := Z_k - ε · μ[{τ_n^ε = ⊤}.indicator 1 | 𝓕_k]` is a supermartingale dominating `Y_k` for
`k ≥ n`, so `Z_n ≤ᵐ V_n` (§5.1) forces `μ {τ_n^ε = ⊤} = 0`. `IsClassD.snellEnvelopeInf` bounds
`Z_τ⁻ ≤ Y_τ⁻` and upper tails by pasting maximizing bounded stopping times `σ_m ≥ τ`, letting
`Z_n = μ[Z_{N ∧ τ_n^ε} | 𝓕_n]` pass to `N → ∞` in `L¹`.

*Needs:* §5.1; Mathlib `Adapted.isStoppingTime_hittingAfter`, `martingale_martingalePart`,
`Submartingale.monotone_predictablePart`; Tau Ceti `TauCeti.IsClassD`,
`MeasureTheory.Supermartingale.stoppedProcess`.

**Checks.**
- Class `(D)` is needed for `ε`-optimality: for the doubling martingale
  `S_n = 2^n · 1_{H_1 ∩ ⋯ ∩ H_n}` and `Y_n = (1 - 2^{-n}) S_n`, `Z_n = S_n` (`Z_0 = 1`) and
  `τ_0^ε` (`0 < ε < 1`) is the first tails, where `Y_{τ_0^ε} = 0` a.s.

### 5.3 Infinite-horizon optimal stopping theorems (Neveu, Ferguson, and OSLA)

**Definitions.**
- `snellLimit` (`-𝓕.limitProcess (-Z) μ`), `stoppedValueWithTop`, `extendedStoppedValue`
  (`limsup Y_k` on `{τ = ⊤}`).
- `IsMonotoneStoppingCase` (`{μ[Y (k + 1) | 𝓕 k] ≤ Y k}` nested a.s.), `oslaStoppingTime` (first
  `k ≥ n` with `μ[Y (k + 1) | 𝓕 k] ≤ Y k`, Ferguson §5.2; CRS §3.5).

**Targets.** On `[IsFiniteMeasure μ]` (or `[SigmaFiniteFiltration μ 𝓕]` where noted), assuming
`StronglyAdapted 𝓕 Y` (except `tendsto_epsOptimalStoppingTime_optimalStoppingTimeInf`):
1. **Limits.** Under `TauCeti.IsClassD`, `Z_k → snellLimit` a.s. and in `L¹`
   (`tendsto_snellEnvelopeInf_snellLimit`); unconditionally, `τ_n^{ε_m} ↑ τ_n^*` as `ε_m ↓ 0`
   (`tendsto_epsOptimalStoppingTime_optimalStoppingTimeInf`).
2. **Extended optimality** (Neveu Thm. VI-2-1; Peskir–Shiryaev Ch. I §1.1 Thms. 1.2, 1.4). Under
   `TauCeti.IsClassD` and integrable `⨆ k, 𝓕 k`-measurable `Y_top` with `limsup Y_k ≤ Y_top ≤ Z_∞`
   a.e., `τ_n^*` attains `Z_n` (`condExp_stoppedValueWithTop_optimalStoppingTimeInf`), `τ_0^*`
   maximizes `∫ stoppedValueWithTop` over all `WithTop ℕ` stopping times starting at `0`
   (`isGreatest_integral_stoppedValueWithTop`), and `|Y_k| ≤ᵐ G ∈ L¹` specializes to
   `extendedStoppedValue` (`tendsto_snellEnvelopeInf_and_optimal_extendedStoppedValue`); `ν_n^*` is
   optimal and greatest from `n` (`condExp_stoppedValueWithTop_greatestOptimalStoppingTimeInf`).
3. **Finite-time criteria** (Neveu Props. VI-2-3, VI-2-6). Under `TauCeti.IsClassD`, an a.s.-finite
   stopping time `τ` starting at `0` maximizes `∫ Y_τ` iff `Y_τ =ᵐ Z_τ` and `Z^τ` is a martingale
   (`isOptimal_afiniteStoppingTime_iff`); an a.s.-finite optimal time from `n` exists iff
   `τ_n^* < ⊤` a.s., in which case `τ_n^*` is the least one
   (`exists_afinite_optimal_iff_optimalStoppingTimeInf`).
4. **Ferguson A1+A2** (Ferguson §3.2 Thms. 1–3). Under `∀ k, Integrable (Y k) μ` and
   `Y_k ≤ᵐ W ∈ L¹`, `snellEnvelopeFin` is a supermartingale dominating `Y` and solves Bellman
   (`supermartingale_and_bellman_snellEnvelopeFin_of_upperBound`); adding `Y_k → -∞` a.s.,
   `optimalStoppingTimeFin` is a.s. finite, has integrable stopped payoff, and is optimal among
   `IntegrableStoppingTimeFrom` (`optimalStoppingTimeFin_optimal_of_upperBound_tendsto_atBot`,
   `isGreatest_integral_stoppedValue_of_upperBound_tendsto_atBot` at start time `0`).
5. **Monotone case / OSLA** (Ferguson §5.2; CRS §3.5). `oslaStoppingTime` is a stopping time
   (`isStoppingTime_oslaStoppingTime`); under `IsMonotoneStoppingCase`, `∀ k, Integrable (Y k) μ`,
   and `[SigmaFiniteFiltration μ 𝓕]`, `TauCeti.optimalStoppingTime` on `[n, N]` equals `τ_OSLA ∧ N`
   (`oslaStoppingTime_finiteHorizon`), `τ_OSLA` dominates every bounded stopping time in
   `BoundedStoppingTimeFrom 𝓕 n` when a.s. finite with integrable `Y_{τ_OSLA}` and
   `liminf_N ∫⁻_{N < τ_OSLA} ofReal (Y N) = 0` (`oslaStoppingTime_optimal_bounded`), and under
   `TauCeti.IsClassD` on `[IsFiniteMeasure μ]` equals `τ_n^*` a.s., attaining `snellEnvelopeInf`
   and `snellEnvelopeFin` when a.s. finite (`oslaStoppingTime_optimal_of_isClassD`).

**Route.** Target 1 uses `limitProcess`. For Target 2, combine
`0 ≤ Z_{τ_n^{ε_m}} - Y_{τ_n^{ε_m}} ≤ ε_m` on finite hits with `Z_k → Z_∞` on `{τ_n^* = ⊤}` to pass
`ε_m ↓ 0` a.s., then pass expectations via uniform integrability; for `ν_n^*`, `Z^{ν_n^*}` is a
uniformly integrable martingale, Bellman gives `Y = Z` on `{ν_n^* < ⊤}`, testing `τ_k^*` forces
`Y_top =ᵐ Z_∞`, and `A_σ = A_n` gives `σ ≤ᵐ ν_n^*`. For Target 4, replace `W` by the
`(⨆ k, 𝓕 k)`-measurable integrable majorant `W' := ⨆ k, Y k` (`Y_0 ≤ W' ≤ W`), form the nonnegative
gap `D_k := μ[W' | 𝓕 k] - Z_k^{fin}`, and combine Lévy's upward theorem
(`Integrable.tendsto_ae_condExp`) on `W'` with Fatou and stopped martingales to force finite contact
and stopped-payoff integrability. For Target 5, backward induction proves
`{Z_k^N = Y_k} =ᵐ {μ[Y (k + 1) | 𝓕 k] ≤ Y k}` for `k < N` (with terminal contact at `k = N`
automatic), giving `τ_OSLA ∧ N`, and passes `N → ∞`.

*Needs:* §4.3, §5.1, §5.2; Mathlib `Submartingale.ae_tendsto_limitProcess`,
`Submartingale.tendsto_eLpNorm_one_limitProcess`, `Integrable.tendsto_ae_condExp`; Tau Ceti
`TauCeti.IsClassD`, `TauCeti.IsRelativeCondExp.ae_ofReal_le_liminf`,
`Supermartingale.stoppedProcess`, `TauCeti.optimalStoppingTime`.

**Checks.**
- `Y_k = max(X_1, …, X_k) - c k` (i.i.d. `X_i ∈ L²`, `c > 0`) fails class `(D)` yet satisfies A1+A2.
- Stopped simple symmetric random walk `Y_k = S_{k ∧ τ₁}` (`S_0 = 0`) has `τ^* = 0` optimal on
  bounded times yet `E[Y_0] = 0 < 1 = E[Y_{τ₁}]` (`IsClassD` needed); discounted doubling
  `Y_k = (1 - 2^{-k}) · 2^k · 1_{H_1 ∩ ⋯ ∩ H_k}` (`A_k = (H_1 ∩ ⋯ ∩ H_k)ᶜ`) has `τ^* < ⊤` a.s. and
  `E[Y_{τ^*}] = 0 < 1/2 = E[Y_1]` (`sup E[Y_N] = 1`), so the positive-tail bound is needed.

## Downstream consumers

- [DiscreteTimeFinance](../DiscreteTimeFinance/README.md): perpetual American claims (Layer 5).
- [RiskMeasures](../RiskMeasures/README.md): `L^∞` Dedekind completeness (§2.3), dynamic programming
  (§4.3).
- [GeneralTheoryOfProcesses](../GeneralTheoryOfProcesses/README.md) &
  [SemimartingaleIntegration](../SemimartingaleIntegration/README.md): `iEssSup`, `L⁰` completeness
  (Layers 1–2), directed conditional-expectation commutation (Layer 4).
- [BochnerSpaces](../BochnerSpaces/README.md): `Lp ℝ p μ` order completeness/continuity & `L^∞`
  `M`-space norm (§2.3).

## Scope and ownership

This roadmap owns indexed essential extrema (`iEssSup`, `iEssInf`) on s-finite spaces, scoped
order-complete lattices on `AEEqFun`, `TauCeti.L0`, `α →ₘ[μ] Bool`, and `Lp ℝ p μ` (arbitrary `μ`
for `0 < p < ∞`), directed pasting and net convergence, conditional-expectation commutation and
dynamic programming, and `ℕ`-indexed infinite-horizon Snell envelopes and optimal stopping.

| Area | Owner | Boundary |
|---|---|---|
| Single-function scalar `essSup`/`essInf` | Mathlib & `TauCeti.MeasureTheory.Function.EssSup.Basic` | Single-function scalar extrema; §1.2 proves interchange with family `iEssSup`/`iEssInf`. |
| Metric & Maharam measure algebras (`MeasuredSets`) | [VonNeumannAlgebras](../VonNeumannAlgebras/README.md), [Forcing](../Forcing/README.md), [MarcinkiewiczSpaces](../MarcinkiewiczSpaces/README.md) | Metric completion and classification on `MeasuredSets`; §2.1 builds `CompleteBooleanAlgebra (α →ₘ[μ] Bool)` directly on `AEEqFun`. |
| Finite-horizon optimal stopping | [OptimalStopping](../OptimalStopping/README.md) & `TauCeti.Probability.OptimalStopping` | Finite-horizon backward induction, secretary, prophet; Layer 5 consumes `TauCeti.snellEnvelope`/`optimalStoppingTime` and extends to infinite horizon. |
| Continuous-time general theory & Snell envelopes | [GeneralTheoryOfProcesses](../GeneralTheoryOfProcesses/README.md), [SemimartingaleIntegration](../SemimartingaleIntegration/README.md) | `[0, ∞)`-indexed predictable/càdlàg process theory, Doob–Meyer, stochastic integration; Layer 5 is strictly `ℕ`-indexed. |
| Sequential relative conditional convergence | `TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative` | Sequential monotone/Fatou/dominated convergence for `IsRelativeCondExp`, consumed by Layers 4–5. |

## Exact supplier contracts

### From Mathlib

- `MeasureTheory.SFinite`, `MeasureTheory.SigmaFinite.of_trim`,
  `MeasureTheory.Measure.exists_ae_subset_biUnion_countable`
  (`Mathlib/MeasureTheory/Measure/Typeclasses/SFinite.lean`,
  `Mathlib/MeasureTheory/Measure/Trim.lean`).
- `Measurable.sSup`, `Measurable.sInf`, `Measurable.piecewise`,
  `NullMeasurableSet.toMeasurable_ae_eq`, `disjointed`
  (`Mathlib/MeasureTheory/Constructions/BorelSpace/Order.lean`,
  `Mathlib/MeasureTheory/MeasurableSpace/Basic.lean`,
  `Mathlib/MeasureTheory/Measure/NullMeasurable.lean`,
  `Mathlib/Order/Disjointed.lean`).
- `essSup`, `essInf`, `ae_le_essSup`, `essSup_mono_ae`
  (`Mathlib/MeasureTheory/Function/EssSup.lean`).
- `CompleteLattice`, `CompleteDistribLattice`, `CompletelyDistribLattice`, `CompleteBooleanAlgebra`,
  `ConditionallyCompleteLattice`, `Real.sSup_empty`
  (`Mathlib/Order/CompleteLattice/Defs.lean`, `Mathlib/Order/CompleteBooleanAlgebra.lean`,
  `Mathlib/Order/ConditionallyCompleteLattice/Defs.lean`,
  `Mathlib/Algebra/Order/Archimedean/Real/Basic.lean`).
- `MeasureTheory.AEEqFun`, `AEEqFun.instPartialOrder`, `AEEqFun.instLattice`, `AEEqFun.coeFn_le`,
  `AEEqFun.coeFn_mk` (`Mathlib/MeasureTheory/Function/AEEqFun.lean`); `MeasureTheory.Lp`,
  `Lp.instLattice`, `Lp.mem_Lp_iff_memLp`, `Lp.norm_def`
  (`Mathlib/MeasureTheory/Function/LpOrder.lean`,
  `Mathlib/MeasureTheory/Function/LpSpace/Basic.lean`); `MemLp.mono'`,
  `MemLp.aefinStronglyMeasurable`, `AEFinStronglyMeasurable.exists_set_sigmaFinite`,
  `memLp_top_const`, `eLpNorm_exponent_top`
  (`Mathlib/MeasureTheory/Function/LpSeminorm/{Basic,Defs}.lean`,
  `Mathlib/MeasureTheory/Function/StronglyMeasurable/Lp.lean`,
  `Mathlib/MeasureTheory/Function/StronglyMeasurable/AEStronglyMeasurable.lean`).
- `Set.piecewise`, `Set.indicator_add_compl_eq_piecewise`
  (`Mathlib/Logic/Function/Basic.lean`, `Mathlib/Data/Set/Piecewise.lean`,
  `Mathlib/Algebra/Group/Indicator.lean`).
- `MeasureTheory.condLExp`, `measurable_condLExp`, `setLIntegral_condLExp`, `ae_eq_condLExp`
  (`Mathlib/MeasureTheory/Function/ConditionalLExpectation.lean`); `MeasureTheory.condExp`,
  `condExp_mono`, `condExp_add`, `condExp_indicator`, `condExp_condExp_of_le`, `integral_condExp`,
  `Integrable.tendsto_ae_condExp`
  (`Mathlib/MeasureTheory/Function/ConditionalExpectation/{Basic,Indicator}.lean`,
  `Mathlib/Probability/Martingale/Convergence.lean`); `ProbabilityTheory.condExpKernel`,
  `compProd_trim_condExpKernel`, `MeasureTheory.Measure.lintegral_compProd`
  (`Mathlib/Probability/Kernel/Condexp.lean`,
  `Mathlib/Probability/Kernel/Composition/MeasureCompProd.lean`).
- `MeasureTheory.IsStoppingTime`, `MeasureTheory.stoppedProcess`, `MeasureTheory.stoppedValue`,
  `MeasureTheory.integrable_stoppedValue` (`Mathlib/Probability/Process/Stopping.lean`);
  `MeasureTheory.hittingAfter`, `MeasureTheory.Adapted.isStoppingTime_hittingAfter`
  (`Mathlib/Probability/Process/HittingTime.lean`); `MeasureTheory.predictablePart`,
  `MeasureTheory.martingalePart`, `MeasureTheory.martingale_martingalePart`,
  `MeasureTheory.Submartingale.monotone_predictablePart`
  (`Mathlib/Probability/Martingale/Centering.lean`); `MeasureTheory.Filtration.limitProcess`,
  `MeasureTheory.Submartingale.ae_tendsto_limitProcess`,
  `MeasureTheory.Submartingale.tendsto_eLpNorm_one_limitProcess`
  (`Mathlib/Probability/Process/LimitProcess.lean`,
  `Mathlib/Probability/Martingale/Convergence.lean`).

### From Tau Ceti

- `TauCeti.L0`, `TauCeti.L0.equivAEEqFun`, `TauCeti.L0.ofLp`, `TauCeti.L0.instLattice`,
  `TauCeti.L0.le_def`, `TauCeti.L0.tendsto_of_tendsto_ae`,
  `TauCeti.L0.tendsto_iff_tendstoInMeasure`, `TauCeti.L0.indicatorConst`
  (`TauCeti/MeasureTheory/Function/L0/{Basic,Order,Convergence,Complete,Indicator}.lean`);
  `TauCeti/MeasureTheory/Function/ConvergenceInMeasure.lean`.
- `TauCeti.essSup_eq_iSup_support`, `TauCeti.essSup_sub_essInf_mono_measure`,
  `TauCeti.ae_le_csSup_of_bddAbove` (`TauCeti/MeasureTheory/Function/EssSup/Basic.lean`).
- `MeasureTheory.Lp.exists_isLUB_mem_closure_of_directedOn`
  (`TauCeti/MeasureTheory/Function/Lp/Order.lean`); `BddBelow.monotone_ciInf_add`,
  `BddAbove.antitone_ciSup_add` (`TauCeti/Order/ConditionallyCompleteLattice/Indexed.lean`).
- `TauCeti.SigmaIntegrable`, `TauCeti.IsRelativeCondExp`,
  `TauCeti.SigmaIntegrable.exists_isRelativeCondExp`, `TauCeti.IsRelativeCondExp.ae_le`,
  `TauCeti.IsRelativeCondExp.indicator`, `TauCeti.IsRelativeCondExp.add`,
  `TauCeti.IsRelativeCondExp.ae_monotone_and_tendsto_of_monotone`,
  `TauCeti.IsRelativeCondExp.ae_ofReal_le_liminf`,
  `TauCeti.IsRelativeCondExp.ae_tendsto_of_dominated_convergence`,
  `TauCeti.IsRelativeCondExp.isRelativeCondExp_of_le`,
  `MeasureTheory.Integrable.isRelativeCondExp_condExp`
  (`TauCeti/MeasureTheory/Function/ConditionalExpectation/Relative.lean`);
  `TauCeti.MeasureTheory.condLExp_condLExp_of_le`,
  `TauCeti.MeasureTheory.condLExp_mul_of_measurable_left`
  (`TauCeti/MeasureTheory/Function/ConditionalLExpectation.lean`); `TauCeti.condExpLinftyCLM`
  (`TauCeti/MeasureTheory/Function/ConditionalExpectation/Linfty/Basic.lean`);
  `TauCeti.Probability.ae_ae_condExpKernel`
  (`TauCeti/Probability/Kernel/ConditionalExpectation.lean`).
- `TauCeti.BoundedStoppingTime`, `TauCeti.FiniteHorizonStoppingTime`, `TauCeti.IsClassD`,
  `TauCeti.IsClassDL` (`TauCeti/Probability/Martingale/ClassD.lean`);
  `MeasureTheory.IsStoppingTime.piecewise` (`TauCeti/Probability/Process/Stopping.lean`);
  `MeasureTheory.Supermartingale.stoppedProcess`,
  `MeasureTheory.Supermartingale.condExp_stoppedValue_ae_le`
  (`TauCeti/Probability/Martingale/OptionalSampling.lean`); `TauCeti.snellEnvelope`,
  `TauCeti.condExp_stoppedValue_le_snellEnvelope`, `TauCeti.optimalStoppingTime`,
  `TauCeti.condExp_stoppedValue_optimalStoppingTime`
  (`TauCeti/Probability/OptimalStopping/{SnellEnvelope,Optimality}.lean`).

## References

- **[Aliprantis–Burkinshaw]** C. D. Aliprantis and O. Burkinshaw, *Positive Operators*, Springer,
  2006. Ch. 4 (Thm. 4.9, order-continuous norms).
- **[CRS]** Y. S. Chow, H. Robbins, and D. Siegmund, *Great Expectations: The Theory of Optimal
  Stopping*, Houghton Mifflin, 1971. Ch. 3 (§3.5, monotone case and one-step look-ahead).
- **[D&M B]** C. Dellacherie and P.-A. Meyer, *Probabilities and Potential, B: Theory of
  Martingales* (Chs. V–VIII), North-Holland, 1982. Appendix I (nos. 22–23, Snell envelope, directed
  stopping-time essential suprema, and class `(D)`).
- **[El Karoui]** N. El Karoui, *Les aspects probabilistes du contrôle stochastique*, in *École
  d'Été de Probabilités de Saint-Flour IX—1979*, Lecture Notes in Mathematics **876**, Springer,
  1981. Ch. I (§§1.12–1.19: Lem. 1.14, Thm. 1.17), Appendix (Thm. A.1, Prop. A.2).
- **[Ferguson]** T. S. Ferguson, *Optimal Stopping and Applications*, UCLA, 2006. Ch. 3 (*The
  Existence of Optimal Rules*, §§3.1–3.2, Thms. 1–3), Ch. 5 (§5.2, monotone case).
- **[Föllmer–Schied]** H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete
  Time*, 4th ed., de Gruyter, 2016. Ch. 6 (§§6.1–6.2), Appendix A.5 (Def. A.36, Thm. A.37).
- **[Fremlin]** D. H. Fremlin, *Measure Theory*, Vols. 2–3, Torres Fremlin, 2001–2002. Vol. 2
  (211G, 216D, 241G, 243H, 244L); Vol. 3 (321H, §364).
- **[Karatzas–Shreve]** I. Karatzas and S. E. Shreve, *Methods of Mathematical Finance*, Springer,
  1998. Appendix A (§A.1, essential supremum and lattice pasting).
- **[Meyer-Nieberg]** P. Meyer-Nieberg, *Banach Lattices*, Universitext, Springer, 1991. §1.1,
  §2.4 (order continuity, KB-spaces, M-spaces), §2.6 (Lem. 2.6.1).
- **[Neveu]** J. Neveu, *Discrete-Parameter Martingales*, North-Holland, 1975. Ch. VI (Props.
  VI-1-1 to VI-1-4; Thm. VI-2-1; Props. VI-2-3, VI-2-6).
- **[Peskir–Shiryaev]** G. Peskir and A. Shiryaev, *Optimal Stopping and Free-Boundary Problems*,
  Birkhäuser, 2006. Ch. I (§1.1, Martingale approach: Thms. 1.2, 1.4).
