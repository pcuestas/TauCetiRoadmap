# Roadmap: Polish spaces of probability measures, universal measurability, and semianalytic selection

**Summary.** The Borel probability measures on a Polish space form a Polish space, and those on a
standard Borel space form a standard Borel space. On this foundation the roadmap builds the measure
theory of discrete-time stochastic control on Borel and Suslin spaces: universally measurable sets,
maps and kernels, lower semianalytic functions, and measurable selection.

Layer 1 proves that the Lévy–Prokhorov metric is complete, so that probability and finite Borel
measures on a Polish space form Polish spaces; it adds weak embeddings with Gδ ranges, the Giry
barycenter, regular conditional probabilities as measurable maps into the space of probability
measures, and joint measurability and semicontinuity of (x, P) ↦ ∫ f(x, y) P(dy) under the
convention ∞ − ∞ = +∞. Layer 2 constructs the universal σ-algebra, closed under Souslin's operation
and, on a product of uncountable Polish spaces, strictly larger than the product of the universal
σ-algebras; s-finite universally measurable kernels compose, satisfy Fubini–Tonelli, and generate
trajectory laws by the Ionescu–Tulcea theorem. Layer 3 shows that lower and upper semianalytic
functions are stable under partial infima over analytic domains and under integration against
s-finite Borel kernels. Layer 4 derives the selection theorems: ε-optimal universally measurable
selectors that are exact wherever the infimum is attained, yielding one step of the Bellman
recursion; exact Borel minimizers under inf-compactness; the measurable maximum theorem and
Filippov's lemma; and the theorems of Sainte-Beuve, Aumann, and Castaing–Valadier over an arbitrary
measurable base. Layer 5 classifies Lusin, Suslin, and Blackwell spaces, proving their permanence
properties, Blackwell's sub-σ-algebra theorem, quotient factorization, and the Borel graph theorem.

The roadmap supplies Polish spaces of measures and universally measurable selection of transport
plans to [OptimalTransport](../OptimalTransport/README.md), the unfiltered descriptive foundation to
[GeneralTheoryOfProcesses](../GeneralTheoryOfProcesses/README.md), and Bellman preservation and
policy selection to [MarkovDecisionProcesses](../MarkovDecisionProcesses/README.md); it shares
analytic-set infrastructure with [BorelEquivalenceRelations](../BorelEquivalenceRelations/README.md)
and [InvariantDescriptiveSetTheory](../InvariantDescriptiveSetTheory/README.md).

## Conventions

- **Polish, Suslin, and standard Borel spaces.** A *Polish Borel space* carries
  `[TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]`. A *topological Suslin
  space* (`IsSuslinTopSpace X`) is a Hausdorff continuous image of `ℕ → ℕ` (or empty), and a
  *topological Lusin space* (`IsLusinTopSpace X`) is a Hausdorff coarsening of a Polish topology. On
  `[StandardBorelSpace X]`, `upgradeStandardBorel X` supplies a compatible Polish topology.
- **Measure spaces.** `ProbabilityMeasure X` and `FiniteMeasure X` carry Mathlib's weak topology
  under `[OpensMeasurableSpace X]` and the Giry σ-algebra for any `[MeasurableSpace X]`; on Polish
  Borel spaces, Tau Ceti identifies Giry with weak Borel.
- **Extended-real arithmetic.** Objectives take values in `EReal`. Because Mathlib's `+` gives
  `⊤ + ⊥ = ⊥`, §1.3 defines `erealUpperAdd a b := -((-a) + (-b))` (`⊤ ⊕ ⊥ = ⊤`) and
  `erealIntegral μ f` with `∞ − ∞ = +∞` when `∫⁻ f⁺ = ∞` (B&S §7.4.4).
- **Universal vs. analytic σ-algebras.** `universallyMeasurableSpace m` is the infimum of
  `NullMeasurableSpace P` over all `P : ProbabilityMeasure X`, and
  `analyticSigmaAlgebra X := MeasurableSpace.generateFrom {s | AnalyticSet s}`. Because universal
  measurability fails to commute with products on uncountable Polish spaces (§2.1), multi-stage
  kernels in §§2.2–2.3 use `universallyMeasurableSpace` on the joint prefix product.
- **Descriptive semianalyticity.** `IsLowerSemianalytic` and `IsUpperSemianalytic` (B&S Def. 7.21)
  are descriptive-set-theoretic notions unrelated to Bierstone–Milman real-analytic geometry
  (`TauCeti.IsSemianalytic`).
- **Partial infima and total selectors.** `partialInf D f x = ⊤` and `partialSup D f x = ⊥` when
  `D_x = ∅`. Total selectors `X → Y` assume `[Nonempty Y]`. All target signatures live in
  `TauCetiRoadmap.PolishProbabilityMeasuresAndSemianalyticSelection`.

## Layer 1: Polish and standard Borel spaces of probability measures, measure-valued disintegration, and integration functionals

### 1.1 Lévy–Prokhorov completeness, Polish and standard Borel measure spaces, and Giry barycenters

**Definitions.**

- `barycenter` (Giry; Kechris §17.E): Giry multiplication
  `M ↦ (M : Measure (ProbabilityMeasure X)).bind Subtype.val`.

**Targets.**

1. **Weak embeddings and `Gδ` concentration** (Billingsley Thm. 2.1; Bogachev II Thm. 8.2.3; B&S
   Lem. 7.21, Props. 7.20, 7.23; Kechris Thms. 17.20, 17.23). Pushforward along a topological
   embedding from Borel `X` into Borel `[HasOuterApproxClosed Y]` is a weak embedding
   (`isEmbedding_probabilityMeasure_map`). For `Gδ` `s ⊆ Y` under
   `[HasOuterApproxClosed Y] [OpensMeasurableSpace Y]`, `{P | P s = 1}` is `Gδ`
   (`isGδ_setOf_probabilityMeasure_apply_eq_one_of_isGδ`). Between Polish Borel spaces,
   `P ↦ P.map e` embeds onto `{Q | Q (Set.range e) = 1}`, which is `Gδ`
   (`isEmbedding_and_isGδ_range_map_probabilityMeasure`).
2. **Lévy–Prokhorov completeness** (B&S Prop. 7.20; Billingsley Thm. 6.8; Bogachev II Thm. 8.9.4).
   On complete separable metric Borel `X`, `LevyProkhorov (ProbabilityMeasure X)` and
   `LevyProkhorov (FiniteMeasure X)` are complete (`completeSpace_levyProkhorov_probabilityMeasure`,
   `instCompleteSpaceLevyProkhorovProbabilityMeasure`, `completeSpace_levyProkhorov_finiteMeasure`,
   `instCompleteSpaceLevyProkhorovFiniteMeasure`).
3. **Polish and standard Borel structure** (B&S Prop. 7.23; Kechris Thm. 17.23; Bogachev II Thm.
   8.9.4; Cohn §8.4). For Polish Borel `X`, `ProbabilityMeasure X` is completely metrizable and
   Polish (`isCompletelyMetrizableSpace_probabilityMeasure`, `polishSpace_probabilityMeasure`,
   `instPolishSpaceProbabilityMeasure`) and `FiniteMeasure X` is Polish
   (`polishSpace_finiteMeasure`, `instPolishSpaceFiniteMeasure`). For `[StandardBorelSpace X]`, both
   are standard Borel (`standardBorelSpace_probabilityMeasure`,
   `instStandardBorelSpaceProbabilityMeasure`, `standardBorelSpace_finiteMeasure`,
   `instStandardBorelSpaceFiniteMeasure`).
4. **Convex mixtures and Giry barycenter** (Giry; Kechris §17.E). `ProbabilityMeasure.convexComb` is
   jointly continuous under `[OpensMeasurableSpace X]` (`continuous_convexComb`). `barycenter` is
   Giry measurable (`measurable_barycenter`), satisfies the unit (`barycenter_diracProba`) and
   associativity (`barycenter_map_barycenter`) laws, disintegrates `lintegral`
   (`lintegral_barycenter`) and bounded-continuous Bochner integrals (`integral_barycenter`), and is
   weakly continuous under
   `[HasOuterApproxClosed X] [BorelSpace X] [HereditarilyLindelofSpace (ProbabilityMeasure X)]`
   (`continuous_barycenter`).

**Route.**

For reverse net convergence in target 1, approximate `∫ g dμ_i` (`0 ≤ g ≤ 1`) to error `1 / k` by
`(1 / k) ∑_{j=1}^k μ_i({g ≥ j / k})` and apply closed-set portmanteau. For Lévy–Prokhorov
completeness, singleton tightness and the Cauchy property give concentric `2⁻ᵐ`-balls of uniform
mass `> 1 - ε · 2⁻⁽ᵐ⁺¹⁾`, so Prokhorov compactness extracts a limit; normalizing nonzero mass
handles `FiniteMeasure X`. Polishness transports completeness via `probabilityMeasureHomeomorph` and
Tau Ceti second countability, while `FiniteMeasure X` splits into `{0}` and
`Ioi (0 : ℝ≥0) × ProbabilityMeasure X`. Standard Borel uses `upgradeStandardBorel X`; Giry laws
follow from `Measure.bind`.

*Needs:* Mathlib `LevyProkhorov.probabilityMeasureHomeomorph`,
`isCompact_closure_of_isTightMeasureSet`, `isTightMeasureSet_singleton`,
`TopologicalSpace.upgradeIsCompletelyMetrizable`, `upgradeStandardBorel`,
`ProbabilityMeasure.limsup_measure_closed_le_of_tendsto`,
`ProbabilityMeasure.le_liminf_measure_open_of_tendsto`,
`ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`, `FiniteMeasure.continuous_mass`,
`FiniteMeasure.tendsto_zero_of_tendsto_zero_mass`, `isProbabilityMeasure_bind`; Tau Ceti
`MeasureTheory.ProbabilityMeasure.convexComb`,
`MeasureTheory.ProbabilityMeasure.instSecondCountableTopology`,
`TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace`.

**Checks.**

- For empty `X`, `ProbabilityMeasure X = ∅` and `FiniteMeasure X = {0}`, both Polish and standard
  Borel.
- `[HasOuterApproxClosed Y]` is sharp: on `[0, ω₁]`, the Dieudonné measure `P` has `P([0, ω₁)) = 1`
  and `P({ω₁}) = 0` yet `∫ f dP = f(ω₁)` for all `f ∈ C([0, ω₁])` (Bogachev II Ex. 7.1.3). Both
  `[BorelSpace X]` (`borel ⊔ {E}`) and `[BorelSpace Y]` (`mY = ⊤`) are likewise needed.
- On incomplete `(0, 1]`, `diracProba (1 / (n + 1))` is Lévy–Prokhorov Cauchy without a limit.

### 1.2 Measure-valued Markov kernels and regular conditional probabilities

**Definitions.**

- `ofProbabilityMeasure`: unbundles measurable `p : α → ProbabilityMeasure Ω` into a Markov kernel
  (`isMarkovKernel_ofProbabilityMeasure`, `ofProbabilityMeasure_apply`).
- `markovKernelEquivMeasurableProbabilityMeasure`: equivalence
  `{κ : Kernel α Ω // IsMarkovKernel κ} ≃ {p : α → ProbabilityMeasure Ω // Measurable p}`.
- `condProbabilityMeasure`: `ρ.condKernel.probabilityMeasure : β → ProbabilityMeasure Ω` for finite
  `ρ` on `β × Ω` with nonempty standard Borel `Ω`.
- `condDistribProbabilityMeasure`:
  `(condDistrib Y X μ).probabilityMeasure : β → ProbabilityMeasure Ω`.

**Targets.**

Assume `[StandardBorelSpace Ω] [Nonempty Ω]`:

1. **Finite disintegration** (B&S Prop. 7.27, Cor. 7.27.2; Cohn §10.4). `condProbabilityMeasure ρ`
   and `condDistribProbabilityMeasure Y X μ` are Giry measurable
   (`measurable_condProbabilityMeasure`, `measurable_condDistribProbabilityMeasure`);
   `condProbabilityMeasure ρ` satisfies the disintegration identity and is `ρ.fst`-a.e. unique
   (`condProbabilityMeasure_spec`, `ae_eq_condProbabilityMeasure_of_compProd`).
2. **σ-finite disintegration** (Cohn §10.4). Every `ρ : Measure (β × Ω)` with `[SigmaFinite ρ.fst]`
   admits a `ρ.fst`-a.e. unique measurable disintegration `Q : β → ProbabilityMeasure Ω`
   (`exists_condProbabilityMeasure_of_sigmaFinite`).
3. **Sub-σ-algebra regular conditional probability** (Cohn §10.4; Kallenberg Thm. 8.5). For `m ≤ m₀`
   on `Ω` and `P` with `[SigmaFinite (P.trim hm)]`, there exists a `P`-a.e. unique `m`-measurable
   `Q : Ω → ProbabilityMeasure Ω` disintegrating `P` on `m × m₀` and representing
   `P[f | m] =ᵐ[P] fun ω ↦ ∫ y, f y ∂(Q ω)` for every `Integrable f P`
   (`exists_regularCondProb_subSigmaAlgebra`).
4. **Iterated disintegration**. Every `ρ` on `β × ProbabilityMeasure Ω` with `[SigmaFinite ρ.fst]`
   (and every finite `Ξ`) disintegrates into a measurable
   `ProbabilityMeasure (ProbabilityMeasure Ω)`-valued map
   (`exists_disintegration_probabilityMeasure`,
   `compProd_fst_condProbabilityMeasure_probabilityMeasure`).

**Route.**

Finite disintegration wraps Mathlib's `Measure.disintegrate` and
`eq_condKernel_of_measure_eq_compProd`, and σ-finite disintegration wraps Tau Ceti's
`Measure.sigmaFiniteCondKernel.probabilityMeasure`. Target 3 applies target 2 to the diagonal push
`P.map (fun ω ↦ (ω, ω))` on `(Ω, m) × (Ω, m₀)` and checks conditional expectation via
`ae_eq_condExp_of_forall_setIntegral_eq`. Target 4 applies targets 1–2 to `ProbabilityMeasure Ω`
using `instStandardBorelSpaceProbabilityMeasure` (§1.1).

*Needs:* §1.1; Mathlib `Measure.condKernel`, `Measure.disintegrate`,
`ProbabilityTheory.condDistrib`, `ProbabilityTheory.eq_condKernel_of_measure_eq_compProd`,
`ae_eq_condExp_of_forall_setIntegral_eq`; Tau Ceti `ProbabilityTheory.Kernel.probabilityMeasure`,
`ProbabilityTheory.Kernel.measurable_probabilityMeasure`,
`MeasureTheory.Measure.sigmaFiniteCondKernel`.

**Checks.**

- For Lebesgue measure `P` on `ℝ` and `m = comap (fun x : ℝ ↦ (⌊x⌋ : ℤ)) ⊤`, `P.trim hm` is σ-finite
  (not finite) and target 3 returns the uniform law on `[⌊x⌋, ⌊x⌋ + 1)`.
- `[Nonempty Ω]` is required: when `Ω = ∅`, `ProbabilityMeasure Ω = ∅` and no Markov kernel exists
  on nonempty `β`.

### 1.3 Extended `EReal` integration and parametric semicontinuity

**Definitions.**

- `erealUpperAdd` (B&S §7.4.4, §7.7): `-((-a) + (-b))` on `EReal`, agreeing with `+` except
  `erealUpperAdd ⊤ ⊥ = erealUpperAdd ⊥ ⊤ = ⊤`.
- `erealIntegral` (B&S §7.4.4): returns `⊤` if `∫⁻ y, (f y).toENNReal ∂μ = ∞`, and
  `(∫⁻ f⁺ ∂μ : EReal) - (∫⁻ f⁻ ∂μ : EReal)` otherwise.

**Targets.**

1. **Algebraic and Bochner laws**. `erealIntegral μ f = erealUpperAdd (∫⁻ f⁺ ∂μ) (-∫⁻ f⁻ ∂μ)`
   (`erealIntegral_eq_erealUpperAdd`); it agrees with the Bochner integral on `Integrable f μ`
   (`erealIntegral_coe_eq_integral`), and distributes over `erealUpperAdd` when either both negative
   parts or both positive parts have finite integral (`erealIntegral_upperAdd`).
2. **Joint Giry measurability** (B&S Props. 7.29, 7.31). On measurable spaces `X, Y`,
   `(x, P) ↦ ∫⁻ y, f (x, y) ∂P` and `(x, P) ↦ erealIntegral P (f (x, ·))` are jointly measurable
   (`measurable_lintegral_probabilityMeasure_prod`,
   `measurable_erealIntegral_probabilityMeasure_prod`), and `x ↦ erealIntegral (κ x) (f (x, ·))` is
   measurable for any `[IsSFiniteKernel κ]` (`measurable_kernel_erealIntegral`).
3. **Parametric semicontinuity and continuity** (B&S Props. 7.30–7.31). On separable
   pseudometrizable Borel `X, Y`, `(x, P) ↦ ∫⁻ y, f (x, y) ∂P` is jointly lower semicontinuous for
   l.s.c. `f : X × Y → ℝ≥0∞` (`lowerSemicontinuous_lintegral_probabilityMeasure_prod`);
   `(x, P) ↦ erealIntegral P (f (x, ·))` is jointly l.s.c. for bounded-below l.s.c. `f`
   (`lowerSemicontinuous_erealIntegral_probabilityMeasure_prod_of_bddBelow`) and jointly u.s.c. for
   bounded-above u.s.c. `f`
   (`upperSemicontinuous_erealIntegral_probabilityMeasure_prod_of_bddAbove`);
   `(x, P) ↦ ∫ y, f (x, y) ∂P` is jointly continuous for bounded continuous `f : X × Y → ℝ`
   (`continuous_integral_probabilityMeasure_prod_of_bdd`).

**Route.**

Target 2 applies `Measurable.lintegral_kernel_prod_right` to
`(TauCeti.Probability.samplingKernel Y).prodMkLeft X` and splits `f` into `f⁺` and `f⁻`. Target 3
factors integration through the continuous map `(x, P) ↦ (diracProba x).prod P` into
`ProbabilityMeasure (X × Y)` and composes with Tau Ceti's
`lowerSemicontinuous_lintegral_probabilityMeasure` (shifting by a real bound for `EReal`) and
Mathlib's `ProbabilityMeasure.continuous_integral_boundedContinuousFunction`.

*Needs:* §1.1; Mathlib `Measurable.lintegral_kernel_prod_right`, `continuous_diracProba`,
`ProbabilityMeasure.continuous_prod`,
`ProbabilityMeasure.continuous_integral_boundedContinuousFunction`,
`integral_eq_lintegral_pos_part_sub_lintegral_neg_part`; Tau Ceti
`TauCeti.Probability.samplingKernel`, `TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure`.

**Checks.**

- On `[0, ∞)` with Lebesgue measure, `f(x) = x` and `g(x) = -x` satisfy `erealUpperAdd f g = 0` with
  integral `0 ≠ ⊤ = erealUpperAdd ⊤ ⊥`, showing one-sided finiteness is needed in target 1.
- Boundedness below is sharp in target 3: for `f(x, y) = -y²` and
  `P_n = (1 - 1 / n) δ_0 + (1 / n) δ_n → δ_0`, `erealIntegral P_n f = -n → -∞ < 0`.

## Layer 2: The universal σ-algebra and universally measurable stochastic kernels

### 2.1 The universal σ-algebra, Souslin closure, composition stability, and canonical extension

**Definitions.**

- `universallyMeasurableSpace` (B&S Def. 7.18; Cohn §8.4):
  `⨅ P : @ProbabilityMeasure X m, @NullMeasurableSpace.instMeasurableSpace X m P`.
- `UniversallyMeasurableSet`, `UniversallyMeasurable` (B&S Def. 7.18): measurability in
  `universallyMeasurableSpace m`, and from `universallyMeasurableSpace mX` to `mY`.
- `analyticSigmaAlgebra`: `MeasurableSpace.generateFrom {s : Set X | AnalyticSet s}`.
- `universalExtension` (B&S Lem. 7.26): trim of `μ.completion` to `universallyMeasurableSpace m`.

**Targets.**

1. **Measure-class invariance** (Cohn §8.4). `m ≤ universallyMeasurableSpace m`
   (`le_universallyMeasurableSpace`), `universallyMeasurableSpace m ≤ NullMeasurableSpace μ` for
   s-finite `μ` (`universallyMeasurableSpace_le_nullMeasurableSpace`), and
   `UniversallyMeasurableSet s` equals `NullMeasurableSet s μ` across all probability, finite,
   σ-finite, or s-finite `μ` (`universallyMeasurableSet_iff_forall_probabilityMeasure`,
   `universallyMeasurableSet_iff_forall_isFiniteMeasure`,
   `universallyMeasurableSet_iff_forall_sigmaFinite`,
   `universallyMeasurableSet_iff_forall_sFinite`).
2. **Canonical extension and integration** (B&S Lem. 7.26). For s-finite `μ`, `universalExtension μ`
   agrees with `μ` on universally measurable sets (`universalExtension_apply`), preserves
   probability, finite, and s-finite measures (`instIsProbabilityMeasure_universalExtension`,
   `instIsFiniteMeasure_universalExtension`, `sFinite_universalExtension`,
   `instSFinite_universalExtension`), is the unique extension trimming to `μ`
   (`eq_universalExtension_of_trim_eq`), and matches raw `μ` on `lintegral` and `erealIntegral`
   (`lintegral_universalExtension`, `erealIntegral_universalExtension`).
3. **Idempotence, Souslin closure, analytic sets, and projection** (B&S Lem. 7.27, Prop. 7.42; Cohn
   Thm. 8.4.1, Prop. 8.4.4; Fremlin 431A, 434D; D&M A III.28, III.33(a); Bogachev I Thm. 1.10.5).
   `universallyMeasurableSpace` is idempotent (`universallyMeasurableSpace_idem`) and closed under
   Souslin's operation (`universallyMeasurableSet_souslinOperation`). On Polish Borel `X`,
   `mX ≤ analyticSigmaAlgebra X` (`borel_le_analyticSigmaAlgebra`); on Hausdorff
   `[OpensMeasurableSpace X]`, `analyticSigmaAlgebra X ≤ universallyMeasurableSpace mX`
   (`analyticSigmaAlgebra_le_universallyMeasurableSpace`, `AnalyticSet.universallyMeasurableSet`).
   Projections along a standard Borel factor stay universally measurable
   (`isUniversallyMeasurableSet_image_snd`).
4. **Composition and products** (B&S Prop. 7.44; Cohn §8.4; cf. B&S §7.4; Kechris Thm. 14.2).
   `UniversallyMeasurable f` holds iff `f` is measurable between universal σ-algebras
   (`universallyMeasurable_iff_measurable_universallyMeasurableSpace`), giving composition closure
   (`UniversallyMeasurable.comp`). The inclusion `𝒰(X) ⊗ 𝒰(Y) ≤ 𝒰(X × Y)` holds in general
   (`prod_universallyMeasurableSpace_le`) and is strict in ZFC on uncountable Polish Borel `X, Y`
   (`prod_universallyMeasurableSpace_lt`).

**Route.**

Dominate s-finite `μ` via `exists_isFiniteMeasure_absolutelyContinuous` and sum
`universalExtension (sfiniteSeq μ n)`. Uniqueness sandwiches `E₁ ⊆ s ⊆ E₂` in `m` with
`μ (E₂ \ E₁) = 0`; integration uses `lintegral_trim`. Souslin closure replaces scheme entries by
`P`-conull `m`-envelopes and invokes Choquet capacitability. For strictness on products, take a
universal `Σ¹₁` set `U ⊆ X × Y` and atomless `μ`: any `S ∈ 𝒰(X) ⊗ 𝒰(Y)` agrees on `C ×ˢ univ` (`C`
`μ`-conull Borel) with an `(mX.prod 𝒰(Y))`-measurable set, contradicting `Σ¹₁`-universality on
uncountable Polish `C`.

*Needs:* §1.3; Mathlib `NullMeasurableSpace`, `Measure.completion`, `Measure.trim`,
`MeasureTheory.trim_measurableSet_eq`, `MeasureTheory.lintegral_trim`,
`exists_isFiniteMeasure_absolutelyContinuous`, `sfiniteSeq`, `sum_sfiniteSeq`; Tau Ceti
`MeasureTheory.AnalyticSet.nullMeasurableSet`, `MeasurableSet.nullMeasurableSet_image_snd`,
`TauCeti.souslinOperation`, `TauCeti.souslinClosure`, `TauCeti.IsChoquetCapacity`.

**Checks.**

- On empty or countable discrete `X`, `universallyMeasurableSpace m = m`.
- Composing two `analyticSigmaAlgebra`-measurable maps can leave `σ(Σ¹₁)`, whereas `𝒰` is closed
  under composition (B&S Props. 7.44, 7.50).
- `prod_universallyMeasurableSpace_lt` holds in ZFC, forcing §§2.2–2.3 to use
  `universallyMeasurableSpace (mX.prod mY)`.

### 2.2 Universally measurable stochastic kernels, composition, and Fubini–Tonelli

**Definitions.**

- `UMKernel` (B&S Def. 7.19): `@Kernel X Y (universallyMeasurableSpace mX) mY`, with fiber
  evaluation `UMKernel.eval`.
- `UMKernel.universalLift`: lift of s-finite `κ : UMKernel X Y` to target
  `universallyMeasurableSpace mY` (`UMKernel.instIsMarkovKernelUniversalLift`,
  `UMKernel.instIsFiniteKernelUniversalLift`, `UMKernel.instIsSFiniteKernelUniversalLift`).
- `UMKernel.umComp` (B&S Prop. 7.45): composition of s-finite `UMKernel`s via
  `UMKernel.universalLift` and `Kernel.comp` (`UMKernel.instIsSFiniteKernelUmComp`,
  `UMKernel.instIsMarkovKernelUmComp`).
- `umCompProdMeasure`, `UMKernel.umCompProd` (B&S Prop. 7.45): fiberwise binding of
  `universalExtension (UMKernel.eval κ x)` with `y ↦ (UMKernel.eval η (x, y)).map (Prod.mk y)`
  (`UMKernel.instIsMarkovKernelUmCompProd`, `UMKernel.instIsFiniteKernelUmCompProd`,
  `UMKernel.instIsSFiniteKernelUmCompProd`).
- `universalCompProd` (B&S Prop. 7.45): composition-product measure on
  `universallyMeasurableSpace (mX.prod mY)` for s-finite `μ` and s-finite `κ : UMKernel X Y`.

**Targets.**

Assume s-finite `μ`, `κ : UMKernel X Y`, and `η`:

1. **Universal lift and composition** (B&S Lem. 7.28, Prop. 7.45). Fibers are s-finite
   (`UMKernel.sFinite_eval`), fiberwise `universalExtension` is universally measurable
   (`measurable_universalExtension_umKernel`), and `UMKernel.universalLift` is s-finite
   (`UMKernel.isSFiniteKernel_universalLift`). `UMKernel.umComp` evaluates by universal integration
   (`UMKernel.umComp_apply`) and is associative (`UMKernel.umComp_assoc`).
2. **Kernel composition-product and Tonelli** (B&S Prop. 7.45). `umCompProdMeasure κ η` is
   universally measurable (`measurable_umCompProdMeasure`), `UMKernel.umCompProd` preserves Markov,
   finite, and s-finite kernels (`isMarkovKernel_umCompProd`, `isFiniteKernel_umCompProd`,
   `isSFiniteKernel_umCompProd`), and universally measurable `f : X × Y × Z → ℝ≥0∞` satisfies
   kernel-level universal Tonelli (`universallyMeasurable_and_lintegral_umCompProd`).
3. **Measure-level Tonelli and `EReal` Fubini** (B&S Prop. 7.45). Every `UniversallyMeasurable`
   `f : X × Y → ℝ≥0∞` satisfies Tonelli for `universalCompProd μ κ` (`lintegral_universalCompProd`),
   and every `UniversallyMeasurable` `f : X × Y → EReal` with finite positive- or negative-part
   joint integral satisfies Fubini for `erealIntegral` (`erealIntegral_universalCompProd`).

**Route.**

Decompose s-finite kernels via `Kernel.seq` into finite pieces. For finite `κ`,
`P : ProbabilityMeasure X`, and `B ∈ 𝒰(Y)`, sandwich `E₁ ⊆ B ⊆ E₂` in `mY` with
`((universalExtension P).bind κ) (E₂ \ E₁) = 0` to obtain `P`-a.e. equality
`universalExtension (κ x) B = κ x E₁`. Applying the same sandwiching under `universalCompProd P κ`
together with π-λ induction on rectangles gives target 2, and summing over `ℕ × ℕ` extends to
s-finite kernels and target 3.

*Needs:* §1.3, §2.1; Mathlib `ProbabilityTheory.Kernel.comp`, `ProbabilityTheory.Kernel.seq`,
`MeasureTheory.Measure.compProd`, `MeasureTheory.Measure.bind_apply`,
`MeasureTheory.Measure.lintegral_compProd`.

**Checks.**

- On Borel s-finite kernels, `UMKernel.umComp` and `UMKernel.umCompProd` match Mathlib's
  `Kernel.comp` and `Kernel.compProd`.
- One-sided finiteness is sharp in `erealIntegral_universalCompProd`: for Cauchy `μ` on `ℝ`,
  `κ x = (δ_1 + δ_{-1}) / 2`, and `f(x, y) = y · |x|`, the joint `erealIntegral` is `⊤` while every
  fiber integral is `0`.

### 2.3 The universally measurable Ionescu–Tulcea theorem

**Definitions.**

- `umStepMeasure`, `umStepKernel`: one-step prefix extension of `x : Π i : Finset.Iic k, X i` via
  `κ k` and `IicProdIoc k (k + 1)` (`isMarkovKernel_umStepKernel`).
- `umPartialTraj`: finite-horizon iterated `UMKernel` built via `UMKernel.umComp` and
  `umStepKernel`.
- `umTrajContent`, `umTrajFun`, `umTraj` (B&S Prop. 7.46): projective cylinder content, Carathéodory
  extension, and infinite-horizon trajectory kernel (`instIsMarkovKernelUmTraj`).
- `umTrajMeasure` (B&S Prop. 7.46): law on `Π n, X n` binding `universalExtension μ₀` with
  `umTraj κ 0`.

**Targets.**

For Markov transition kernels `κ n : UMKernel (Π i : Finset.Iic n, X i) (X (n + 1))` (B&S Prop.
7.46, Lem. 7.28):

1. **Cylinder extension**. `umStepMeasure κ k` is universally measurable
   (`measurable_umStepMeasure`), `umPartialTraj κ a b x₀` is a projective family
   (`isProjectiveMeasureFamily_umPartialTraj`), `umTrajContent κ x₀` is σ-subadditive
   (`isSigmaSubadditive_umTrajContent`), `umTrajFun κ a` is universally measurable
   (`measurable_umTrajFun`), and `umTraj κ a` is Markov (`isMarkovKernel_umTraj`).
2. **Marginals, uniqueness, and trajectory law**. Pushing `umTraj κ a x₀` along `frestrictLe b`
   recovers `umPartialTraj κ a b x₀` (`umTraj_map_frestrictLe`), uniquely characterizing `umTraj`
   (`eq_umTraj`), and `umTrajMeasure μ₀ κ` is a probability measure
   (`isProbabilityMeasure_umTrajMeasure`).
3. **Almost-everywhere Borel realization**. If each `X (n + 1)` is `CountablyGenerated`, there exist
   Borel Markov kernels `κ' n` with `umTrajMeasure μ₀ κ = Kernel.trajMeasure μ₀ κ'` and
   `κ n =ᵐ κ' n` under the `n`-th prefix marginal
   (`exists_borel_trajMeasure_eq_universalTrajMeasure`).

**Route.**

σ-subadditivity adapts Mathlib's inductive point-selection proof of `trajContent_tendsto_zero` using
§2.2 at each stage; cylinder π-λ induction gives universal measurability and uniqueness. For target
3, on each prefix marginal `P_n`, intersect `P_n`-conull Borel agreement sets over the countable
π-system generated by `natGeneratingSequence (X (n + 1))`, modify `κ n` on the null complement to a
constant fiber `κ n x₀`, invoke `Measurable.measure_of_isPiSystem_of_isProbabilityMeasure`, and
apply Tau Ceti's `Kernel.eq_trajMeasure`.

*Needs:* §2.1, §2.2; Mathlib `IicProdIoc`, `MeasurableEquiv.piSingleton`, `frestrictLe`,
`frestrictLe₂`, `measurableCylinders`, `projectiveFamilyContent`, `AddContent.measure`,
`Kernel.trajMeasure`, `MeasurableSpace.natGeneratingSequence`,
`Measurable.measure_of_isPiSystem_of_isProbabilityMeasure`; Tau Ceti
`ProbabilityTheory.Kernel.eq_trajMeasure`.

**Checks.**

- For Borel Markov `κ n`, `umTraj κ a` coincides with Mathlib's `Kernel.traj` by `eq_umTraj`.
- Target 3 holds even when `X 0` carries a non-countably-generated σ-algebra (such as the
  countable-cocountable σ-algebra) and `X (n + 1)` fails point separation.

## Layer 3: Lower and upper semianalytic functions

### 3.1 Lower and upper semianalytic functions and lattice-algebraic closure

**Definitions.**

- `IsLowerSemianalytic` (B&S Def. 7.21): `∀ c : ℝ, AnalyticSet {x | f x < (c : EReal)}`.
- `IsUpperSemianalytic` (B&S §7.7): `∀ c : ℝ, AnalyticSet {x | (c : EReal) < f x}`.

**Targets.**

1. **Duality, sublevels, epigraphs, and indicators** (B&S Lem. 7.30).
   `IsUpperSemianalytic f ↔ IsLowerSemianalytic (-f)`
   (`isUpperSemianalytic_iff_isLowerSemianalytic_neg`). On `[T2Space X]`, strict sublevels equal
   non-strict sublevels (`isLowerSemianalytic_iff_forall_le`). On `[TopologicalSpace X]`,
   `IsLowerSemianalytic f` is equivalent to analyticity of the strict epigraph
   `{(x, c) | f x < (c : EReal)}` (`isLowerSemianalytic_iff_analyticSet_epigraph`). On
   `[IsSuslinTopSpace X]`, `A` is analytic iff `-1_A` is lower semianalytic
   (`isLowerSemianalytic_neg_indicator_iff`).
2. **Borel comparison and universal measurability** (B&S Lem. 7.30). On topological Suslin Borel
   `X`, every Borel measurable function is lower semianalytic (`Measurable.isLowerSemianalytic`),
   and every l.s.c. function on `[IsSuslinTopSpace X]` is lower semianalytic
   (`LowerSemicontinuous.isLowerSemianalytic`). On Hausdorff `[OpensMeasurableSpace X]`, doubly
   semianalytic functions are measurable
   (`measurable_of_isLowerSemianalytic_of_isUpperSemianalytic`), matching Borel measurability on
   topological Suslin Borel spaces (`isLowerSemianalytic_and_isUpperSemianalytic_iff_measurable`).
   Every lower semianalytic function is `analyticSigmaAlgebra`-measurable
   (`IsLowerSemianalytic.measurable_analyticSigmaAlgebra`) and `UniversallyMeasurable` on Hausdorff
   `[OpensMeasurableSpace X]` (`IsLowerSemianalytic.universallyMeasurable`).
3. **Lattice, arithmetic, and Borel-composition closure** (B&S Lem. 7.30). Countable `iInf`
   (`IsLowerSemianalytic.iInf`) and positive scaling (`IsLowerSemianalytic.const_mul_of_pos`) hold
   on `[TopologicalSpace X]`; nonempty countable `iSup` (`IsLowerSemianalytic.iSup_of_nonempty`),
   `+` (`IsLowerSemianalytic.add`), and `erealUpperAdd` (`isLowerSemianalytic_erealUpperAdd`) hold
   on `[T2Space X]`; arbitrary countable `iSup` (`IsLowerSemianalytic.iSup`), nonnegative scaling
   (`IsLowerSemianalytic.const_mul_of_nonneg`), and Borel precomposition
   (`IsLowerSemianalytic.comp_measurable`) hold on topological Suslin (Borel) spaces.

**Route.**

The strict epigraph is `⋃ q : ℚ, {f < q} ×ˢ Ioi q`, and its slice `{f < c}` uses
`AnalyticSet.inter_preimage` on `Prod.snd` into `T2Space ℝ` (requiring no separation on `X`).
`Measurable.isLowerSemianalytic` intersects `IsSuslinTopSpace.analyticSet_univ` via
`AnalyticSet.inter_measurableSet`; Borel equivalence uses `AnalyticSet.measurableSet_of_compl`.
`IsSuslinTopSpace.analyticSet_univ` handles empty `iSup` and `0 * f`; rational splitting gives `+`
and `erealUpperAdd`, and Borel precomposition pulls back along the analytic graph (§5.1) via
`AnalyticSet.relPreimage`.

*Needs:* §1.3, §2.1, §5.1; Mathlib `AnalyticSet.iUnion`, `AnalyticSet.iInter`,
`AnalyticSet.measurableSet_of_compl`; Tau Ceti `MeasureTheory.AnalyticSet.inter`,
`MeasureTheory.AnalyticSet.inter_measurableSet`, `MeasureTheory.AnalyticSet.inter_preimage`,
`MeasureTheory.AnalyticSet.union`, `MeasureTheory.AnalyticSet.prod`,
`MeasureTheory.AnalyticSet.image_fst`, `MeasureTheory.AnalyticSet.relPreimage`.

**Checks.**

- `AnalyticSet univ` is sharp for empty `iSup` and `0 * f`: on a discrete space of cardinality
  `> 𝔠`, `univ` is not analytic.
- Precomposition fails for non-Borel `UniversallyMeasurable` `g`: if `B ⊆ ℝ` is universally
  measurable and non-analytic, `(-1) ∘ B.indicator 1` has strict sublevel `B ∉ Σ¹₁`.

### 3.2 Partial infimum and supremum theorems over analytic domains

**Definitions.**

- `partialInf`: `⨅ y : Y, ⨅ (_ : (x, y) ∈ D), f (x, y)` (`⊤` when `D_x = ∅`).
- `partialSup`: `⨆ y : Y, ⨆ (_ : (x, y) ∈ D), f (x, y)` (`⊥` when `D_x = ∅`).

**Targets.**

On Hausdorff spaces `X, Y`:

1. **Partial infimum theorem** (B&S Prop. 7.47). If `D ⊆ X × Y` is analytic and
   `D ∩ {z | f z < (c : EReal)}` is analytic for every `c : ℝ` (in particular whenever
   `IsLowerSemianalytic f`), then `partialInf D f` is `IsLowerSemianalytic`
   (`isLowerSemianalytic_partialInf_of_inter`, `isLowerSemianalytic_partialInf`).
2. **Partial supremum theorem**. Dually, for analytic `D` and `IsUpperSemianalytic f`,
   `partialSup D f` is `IsUpperSemianalytic` (`isUpperSemianalytic_partialSup`).

**Route.**

`{x | partialInf D f x < (c : EReal)} = Prod.fst '' (D ∩ {z | f z < (c : EReal)})` is analytic by
`AnalyticSet.image_fst` (and `AnalyticSet.inter`); target 2 negates via §3.1.

*Needs:* §3.1; Tau Ceti `MeasureTheory.AnalyticSet.inter`, `MeasureTheory.AnalyticSet.image_fst`.

**Checks.**

- For closed `F ⊆ ℝ × ℝ` with non-Borel analytic projection `A`, `partialInf univ (-1_F) = -1_A` is
  lower semianalytic and not Borel.
- Coanalytic `D` fails: if `C ⊆ ℝ × ℝ` is coanalytic with `Σ¹₂ \ Σ¹₁` projection,
  `{partialInf C 0 < 1} = Prod.fst '' C` is not analytic.

### 3.3 Analyticity of measure evaluation sets and the kernel integration theorem

**Targets.**

1. **Analyticity of measure superlevel sets** (B&S Prop. 7.43; Kechris Thm. 29.26). On Polish Borel
   `X, Y`, for analytic `A ⊆ Y` and `r : ℝ≥0∞`, `{P | r < P A}` and `{P | r ≤ P A}` are analytic
   (`AnalyticSet.analyticSet_setOf_probabilityMeasure_lt`,
   `AnalyticSet.analyticSet_setOf_probabilityMeasure_le`). For analytic `A ⊆ X × Y`,
   `{(x, P) | r < P (A_x)}` is analytic
   (`AnalyticSet.analyticSet_setOf_fiber_probabilityMeasure_lt`), so
   `(x, P) ↦ ((P (A_x) : ℝ≥0∞) : EReal)` is upper semianalytic
   (`AnalyticSet.isUpperSemianalytic_probabilityMeasure_apply`).
2. **Measure and s-finite Borel kernel integration** (B&S Prop. 7.48; upper dual via `∞ − ∞ = +∞`).
   For Polish Borel `X, Y`, `(x, P) ↦ erealIntegral P (f (x, ·))` preserves `IsLowerSemianalytic`
   and `IsUpperSemianalytic` (`IsLowerSemianalytic.erealIntegral_probabilityMeasure_prod`,
   `IsUpperSemianalytic.erealIntegral_probabilityMeasure_prod`). For topological Suslin Borel `X, Y`
   and s-finite Borel `q : Kernel X Y`, `x ↦ erealIntegral (q x) (f (x, ·))` preserves both classes
   (`IsLowerSemianalytic.erealIntegral_kernel`, `IsUpperSemianalytic.erealIntegral_kernel`), and
   `x ↦ (∫⁻ y, f (x, y) ∂(q x) : EReal)` preserves both for `ℝ≥0∞`-valued `f`
   (`isLowerSemianalytic_and_isUpperSemianalytic_kernel_lintegral`).

**Route.**

For nonempty analytic `A = Set.range g` (`g : (ℕ → ℕ) → X × Y` continuous), form closed
`F = {(x, y, w) | g w = (x, y)}` and Borel `B_r = {(x, Q) | r < Q (F_x)}` on Polish
`X × ProbabilityMeasure (Y × (ℕ → ℕ))` (§§1.1, 1.3). Its continuous projection under
`(x, Q) ↦ (x, Q.map Prod.fst)` equals `{(x, P) | r < P (A_x)}` by lifting `P` along a universally
measurable uniformizer of `F_x` (`AnalyticSet.exists_measurable_uniformization` + §2.1). Dyadic
approximation on `[0, 1]`, monotone truncation, and `erealUpperAdd` give the lower-semianalytic
measure integral; for the upper dual, `c < erealIntegral P (f (x, ·))` holds iff either `∫⁻ f⁺ = ∞`
(`⋂ M : ℕ, {M < ∫⁻ f⁺}`, analytic) or `∃ r q : ℚ, c < r - q ∧ r < ∫⁻ f⁺ ∧ ∫⁻ f⁻ < q` (analytic
because `f⁻` is lower semianalytic). For s-finite `q` on Suslin Borel `X, Y`, embed into `ℕ → Bool`
(§5.1), decompose `q = ∑ n, q_n` via `Kernel.seq`, normalize on `{q_n x univ > 0}`, and sum positive
and negative parts.

*Needs:* §1.1, §1.3, §2.1, §3.1, §5.1; Mathlib `AnalyticSet.image_of_continuous`,
`ProbabilityMeasure.continuous_map`, `ProbabilityTheory.Kernel.seq`; Tau Ceti
`TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace`,
`ProbabilityTheory.Kernel.measurable_probabilityMeasure`,
`MeasureTheory.AnalyticSet.exists_measurable_uniformization`.

**Checks.**

- For analytic non-Borel `A ⊆ Y`, `P ↦ P A` is upper (not lower) semianalytic while `P ↦ P Aᶜ` is
  lower semianalytic.
- Under `∞ − ∞ = +∞`, `{∫⁻ f⁺ = ∞}` is analytic for upper semianalytic `f`, so no upper bound on `f`
  is needed in `IsUpperSemianalytic.erealIntegral_kernel`.
- Borel measurability of `q` is sharp: for universally measurable `q x = Measure.dirac (g x)` with
  `{g < 0} ∉ Σ¹₁`, `erealIntegral (q x) id = g x` is not lower semianalytic.

## Layer 4: Measurable selection theorems for optimization and stochastic control

### 4.1 Semianalytic `ε`-optimal and exact universally measurable selection and Bellman operators

**Definitions.**

- `attainmentSet` (B&S Prop. 7.50): `{x : X | ∃ y : Y, (x, y) ∈ D ∧ f (x, y) = partialInf D f x}`.
- `bellmanInf` (B&S Prop. 8.2):
  `partialInf D (fun xa ↦ erealUpperAdd (c xa) ((α : EReal) * erealIntegral (q xa) J))`.

**Targets.**

For analytic `D ⊆ X × Y`, lower semianalytic `f`, `ε > 0`, and Borel fallback `b : X → ℝ`:

1. **Analytically measurable `ε`-optimal selection** (B&S Prop. 7.50). On Hausdorff Borel `X, Y`
   (`[Nonempty Y]`), there exists an `analyticSigmaAlgebra X`-measurable `g : X → Y` such that for
   every `x ∈ Prod.fst '' D`, `(x, g x) ∈ D`, `f (x, g x) ≤ partialInf D f x + ε` when
   `partialInf D f x ≠ ⊥`, and `f (x, g x) ≤ b x` when `partialInf D f x = ⊥`
   (`IsLowerSemianalytic.exists_analyticSigmaAlgebra_measurable_eps_optimal`).
2. **Attainment locus and exact universally measurable selection** (B&S Prop. 7.50). On Hausdorff
   `[OpensMeasurableSpace X]` and Hausdorff `Y`, `attainmentSet D f` is `UniversallyMeasurableSet`
   (`IsLowerSemianalytic.universallyMeasurableSet_attainmentSet`). On Hausdorff Borel `X, Y`
   (`[Nonempty Y]`), a single `UniversallyMeasurable` `g : X → Y` attains `partialInf D f x` on
   `attainmentSet D f` and satisfies the `ε` and `b` bounds on `Prod.fst '' D`
   (`IsLowerSemianalytic.exists_universallyMeasurable_exact_on_attainmentSet`).
3. **One-step Bellman preservation and policy selection** (B&S Prop. 8.2). For topological Suslin
   Borel `X, A` (`[Nonempty A]`), analytic `D ⊆ X × A`, s-finite Borel `q : Kernel (X × A) X`, lower
   semianalytic `c, J`, and `α ≥ 0`, `bellmanInf D q c α J` is `IsLowerSemianalytic` and admits a
   `UniversallyMeasurable` policy `π : X → A` that is exact on its attainment set and `ε`-optimal
   (with `⊥`-fallback `b`) on `Prod.fst '' D` (`IsLowerSemianalytic.bellmanInf_and_exists_policy`).

**Route.**

For target 1, partition `{x ∈ Prod.fst '' D | ⊥ < f* x < ⊤}` into `analyticSigmaAlgebra`-measurable
strips `k · (ε / 2) ≤ f* x < (k + 1) · (ε / 2)` (`k : ℤ`), apply
`AnalyticSet.exists_measurable_uniformization` to each analytic slice `D ∩ {f < (k + 1) · (ε / 2)}`
(and to `D ∩ {f < b}` and `D`), and glue. For target 2, form the analytic non-strict epigraph
`E = {((x, r), y) | (x, y) ∈ D ∧ f (x, y) ≤ r}` (§3.1), pull `Prod.fst '' E` and a single Jankov–von
Neumann uniformizer `Ψ : X × ℝ → Y` back along `x ↦ (x, (partialInf D f x).toReal)` via
`UniversallyMeasurable.comp` (§2.1), and glue with the `f = ⊥` slice and target 1. Target 3 chains
§§3.1–3.3 with target 2.

*Needs:* §1.3, §2.1, §3.1, §3.2, §3.3, §5.1; Tau Ceti
`MeasureTheory.AnalyticSet.exists_measurable_uniformization`, `MeasureTheory.AnalyticSet.inter`,
`MeasureTheory.AnalyticSet.inter_measurableSet`, `MeasureTheory.AnalyticSet.union`.

**Checks.**

- Because `⊥ + (ε : EReal) = ⊥`, the fallback `b` is needed on `D = ℝ × ℝ`, `f(x, y) = y`.
- Target 1 lands in `σ(Σ¹₁)`, whereas exact selection in target 2 composes two `σ(Σ¹₁)`-measurable
  maps and lands in `𝒰(X)` (B&S Prop. 7.50).

### 4.2 Semicontinuous, inf-compact, and Carathéodory Borel selection

**Definitions.**

- `IsInfCompact` (FKZ12 Thm. 2.1; B&S Prop. 7.33): for every compact `K ⊆ X` and `c : ℝ`,
  `{p ∈ D | p.1 ∈ K ∧ f p ≤ (c : EReal)}` is compact.

**Targets.**

1. **Inf-compact exact Borel selection** (FKZ12 Thm. 2.1; FKZ13 Thms. 1.1–1.2; B&S Prop. 7.33). For
   compactly generated Hausdorff `[OpensMeasurableSpace X]`, Polish Borel `Y`, `IsInfCompact D f`,
   and `∀ x, ∃ y, (x, y) ∈ D ∧ f (x, y) < ⊤`, `partialInf D f` is `LowerSemicontinuous` and admits
   an exact Borel minimizer `g : X → Y` (`IsInfCompact.exists_measurable_minimizer`).
2. **Compact action space selection** (B&S Prop. 7.33). For compactly generated Hausdorff
   `[OpensMeasurableSpace X]`, compact Polish Borel `Y`, closed `D ⊆ X × Y` with nonempty sections,
   and l.s.c. `f : X × Y → EReal`, `partialInf D f` is `LowerSemicontinuous` and admits an exact
   Borel minimizer (`LowerSemicontinuous.exists_measurable_minimizer_of_compactSpace`).
3. **Upper semicontinuous `ε`-optimal Borel selection** (B&S Prop. 7.34). For
   `[OpensMeasurableSpace X]`, separable metrizable Borel `Y` (`[Nonempty Y]`), open `D ⊆ X × Y`,
   u.s.c. `f : X × Y → EReal`, `ε > 0`, and Borel fallback `b : X → ℝ`, `partialInf D f` is
   `UpperSemicontinuous` and admits an `ε`-optimal Borel selector on `Prod.fst '' D`
   (`UpperSemicontinuous.exists_measurable_eps_optimal_of_isOpen`).
4. **Measurable Maximum Theorem** (Aliprantis–Border Thm. 18.19; Brown–Purves Thms. 1–2). For
   measurable `Ω`, Polish Borel `Y`, weakly measurable nonempty compact-valued `Γ : Ω → Set Y`, and
   Carathéodory `f : Ω × Y → ℝ`, `ω ↦ ⨅ y ∈ Γ ω, (f (ω, y) : EReal)` is measurable, the argmin
   correspondence is weakly measurable with nonempty compact values, and an exact measurable
   minimizer `g : Ω → Y` exists (`exists_measurable_minimizer_of_caratheodory`).
5. **Filippov's implicit function lemma** (Aliprantis–Border Thm. 18.17; Castaing–Valadier Thm.
   III.38). Under the same hypotheses on `Ω, Y, Γ` with separable metrizable Borel `Z`, Carathéodory
   `f : Ω × Y → Z`, and measurable `h : Ω → Z` satisfying `h ω ∈ f (ω, ·) '' Γ ω`, there exists
   measurable `g : Ω → Y` with `g ω ∈ Γ ω` and `f (ω, g ω) = h ω`
   (`exists_measurable_of_caratheodory_eq`).

**Route.**

Compactly generated Hausdorff `X` is `CompactlyCoherentSpace X`, so closedness is tested on compact
`K ⊆ X` (`CompactlyCoherentSpace.isClosed_iff`); Cantor's intersection theorem on
`C_n = {p ∈ D | p.1 ∈ K ∧ f p ≤ c + (n + 1)⁻¹}` shows
`⋂ n, Prod.fst '' C_n = {x ∈ K | partialInf D f x ≤ c}`. Repeating for `D ∩ (univ ×ˢ F)` (`F`
closed) makes the compact-valued minimizer correspondence weakly Borel measurable, and
Kuratowski–Ryll-Nardzewski (`TauCeti.exists_measurable_forall_mem`) selects `g`. Target 2 splits on
`{partialInf D f < ⊤}` and `{partialInf D f = ⊤}`; target 3 uses `isOpenMap_fst` and least-index
selection from a countable dense sequence. Target 4 uses a measurable Castaing representation of `Γ`
and compactness on a countable base of `Y` to verify weak measurability of the argmin
correspondence; target 5 minimizes `(ω, y) ↦ dist (f (ω, y)) (h ω)`.

*Needs:* §3.2; Mathlib `CompactlyGeneratedSpace`, `CompactlyCoherentSpace.isClosed_iff`,
`isOpenMap_fst`, `TopologicalSpace.exists_dense_seq`; Tau Ceti
`TauCeti.exists_measurable_forall_mem`, `IsClosed.exists_measurable_forall_mem`.

**Checks.**

- The `< ⊤` hypothesis is sharp in target 1: if `D ⊆ (ℕ → ℕ)²` is closed without a Borel
  uniformization and `f ≡ ⊤`, `IsInfCompact D f` holds vacuously with no Borel selector.
- `[CompactlyGeneratedSpace X]` strictly generalizes `[MetrizableSpace X]` (covering sequential and
  locally compact Hausdorff spaces) and cannot be dropped without net inf-compactness (FKZ13).
- On `Y = [0, 1]`, `f(x, y) = 1_{y > 0}` is l.s.c. and discontinuous; target 2 succeeds where
  `Continuous.exists_measurable_isMinOn` does not.

### 4.3 Universal Sainte-Beuve–Aumann selection and Castaing–Valadier equivalences

**Targets.**

For a measurable space `(Ω, mΩ)` and `[AnalyticMeasurableSpace Y]`:

1. **Sainte-Beuve universal projection and selection** (Sainte-Beuve Thms. 3–4; Castaing–Valadier
   Thm. III.22; Cohn Prop. 8.4.4). For measurable `S ⊆ Ω × Y`, `Prod.fst '' S` is
   `UniversallyMeasurableSet` (`MeasurableSet.universallyMeasurableSet_image_fst`), and when
   `[Nonempty Y]` there is a single `UniversallyMeasurable` `g : Ω → Y` with `(ω, g ω) ∈ S` for all
   `ω ∈ Prod.fst '' S` (`MeasurableSet.exists_universallyMeasurable_mem`).
2. **Castaing representations and measurability equivalences** (Castaing–Valadier Thms. III.9,
   III.22, III.30). For nonempty Polish Borel `Y` and nonempty closed-valued `Γ : Ω → Set Y` with
   measurable graph, there is a sequence `φ : ℕ → Ω → Y` of universally measurable selections with
   `closure (Set.range (φ · ω)) = Γ ω` (`exists_universallyMeasurable_castaing_representation`). For
   `[PseudoMetricSpace Y] [PolishSpace Y]`, weak measurability of `Γ`, measurability of
   `ω ↦ Metric.infDist y (Γ ω)` for all `y : Y`, and existence of an `mΩ`-measurable Castaing
   representation are equivalent (`weaklyMeasurable_iff_measurable_infDist_and_castaing`).
3. **Aumann a.e. and complete-measure selection** (Cohn Thm. 8.5.3; Castaing–Valadier Thm. III.22).
   For s-finite `μ` on `Ω` and nonempty `Y`, measurable `S ⊆ Ω × Y` admits an `mΩ`-measurable
   `g : Ω → Y` selecting `S` for `μ`-a.e. `ω ∈ Prod.fst '' S`
   (`MeasurableSet.exists_measurable_ae_mem`); under `[μ.IsComplete]`, `Prod.fst '' S` is
   `mΩ`-measurable and `g` selects `S` everywhere on `Prod.fst '' S`
   (`MeasurableSet.exists_measurable_mem_of_isComplete`).

**Route.**

Pull `S` back along a measurable surjection `π : (ℕ → ℕ) → Y` (§5.2) to `S̃ ⊆ Ω × (ℕ → ℕ)`. Factor
`S̃ = (Prod.map q id) ⁻¹' S₀` for measurable `q : Ω → (ℕ → Bool)` and Borel `S₀` via Tau Ceti's
`Measurable.exists_eq_measurable_comp_prodMap`, uniformize `S₀` by Jankov–von Neumann to `g₀`, and
set `g = π ∘ g₀ ∘ q` via §2.1. Target 2 applies target 1 (or Kuratowski–Ryll-Nardzewski for the
`mΩ`-measurable equivalence) to `Γ ω ∩ ball (u n) (k + 1)⁻¹` for a dense sequence `(u n)`. Target 3
replaces the `μ`-null-measurable lift `g₀ ∘ q` by a `μ`-a.e. equal `mΩ`-measurable map into `ℕ → ℕ`
and uses `NullMeasurable.measurable_of_complete` when complete.

*Needs:* §2.1, §5.2; Mathlib `Metric.infDist`, `TopologicalSpace.exists_dense_seq`,
`NullMeasurable.measurable_of_complete`; Tau Ceti `MeasurableSet.nullMeasurableSet_image_snd`,
`Measurable.exists_eq_measurable_comp_prodMap`, `TauCeti.exists_measurable_forall_mem`,
`MeasureTheory.AnalyticSet.exists_measurable_uniformization`.

**Checks.**

- Target 1 holds even when `Ω` carries the countable-cocountable σ-algebra and `Y` is a non-Borel
  analytic subset of `ℝ`.
- Without `[μ.IsComplete]`, `UniversallyMeasurable g` cannot be strengthened to `Measurable g`: a
  Borel set `S ⊆ [0, 1]²` with non-Borel projection admits no total Borel selector.

## Layer 5: Lusin, Suslin, and Blackwell spaces

### 5.1 Topological Lusin and Suslin spaces

**Definitions.**

- `IsSuslinTopSpace` (D&M A III.16, III.67): `[TopologicalSpace X]` with `T2Space X` and
  `AnalyticSet (Set.univ : Set X)` (`PolishSpace.instIsSuslinTopSpace`,
  `IsLusinTopSpace.instIsSuslinTopSpace`).
- `IsLusinTopSpace` (D&M A III.16, III.67): `[τ : TopologicalSpace X]` with `T2Space X` and a finer
  Polish topology `τ' ≤ τ` (`PolishSpace.instIsLusinTopSpace`).

**Targets.**

1. **Hierarchy, subspaces, and images** (D&M A III.16, III.67–68; Bogachev II §§6.6–6.7; Schwartz
   I.II). Every `IsLusinTopSpace` is `IsSuslinTopSpace` (`isSuslinTopSpace_of_isLusinTopSpace`); in
   Hausdorff `Y`, `IsSuslinTopSpace A ↔ AnalyticSet A` (`isSuslinTopSpace_subtype_iff_analyticSet`);
   continuous Hausdorff surjections preserve `IsSuslinTopSpace` and continuous Hausdorff bijections
   preserve `IsLusinTopSpace` (`isSuslinTopSpace_and_isLusinTopSpace_image`).
2. **Standard Borel equivalence and topological structure** (D&M A III.19–20, III.63–69; Bogachev II
   Thm. 6.7.4). Every `IsLusinTopSpace` Borel space is `StandardBorelSpace`
   (`IsLusinTopSpace.standardBorelSpace`), characterizing standard Borel spaces by existence of a
   compatible Lusin topology (`exists_isLusinTopSpace_borelSpace_iff_standardBorelSpace`). Every
   `IsSuslinTopSpace` is separable and hereditarily Lindelöf
   (`IsSuslinTopSpace.separableSpace_and_hereditarilyLindelofSpace`), satisfies `BorelSpace (X × Y)`
   on products (`IsSuslinTopSpace.borelSpace_prod`), has metrizable compact subsets
   (`IsSuslinTopSpace.metrizableSpace_of_isCompact`), and (when Borel) is `CountablySeparated` with
   compact inner regular finite Borel measures
   (`countablySeparated_and_innerRegular_of_isSuslinTopSpace`).
3. **Permanence** (D&M A III.60, III.67–68; Bogachev II §6.6, §8.9; Schwartz I.II.5). Countable
   products (`IsLusinTopSpace.pi`, `IsSuslinTopSpace.pi`) and countable disjoint sums
   (`IsLusinTopSpace.sigma`, `IsSuslinTopSpace.sigma`) preserve both classes; Borel subsets of
   `IsLusinTopSpace` Borel spaces are `IsLusinTopSpace`
   (`IsLusinTopSpace.subtype_of_measurableSet`); for `[T35Space X]`, `ProbabilityMeasure X`
   preserves both `IsLusinTopSpace` and `IsSuslinTopSpace` (`isLusinTopSpace_probabilityMeasure`,
   `isSuslinTopSpace_probabilityMeasure`).
4. **Analytic graph theorem** (D&M A III.22, III.68). Between `IsSuslinTopSpace` Borel `X, Y`,
   `AnalyticSet {p : X × Y | p.2 = f p.1} ↔ Measurable f`
   (`analyticSet_graph_iff_measurable_of_isSuslinTopSpace`).

**Route.**

For `IsLusinTopSpace.standardBorelSpace`, `measurableSet_range_of_continuous_injective` on open sets
of the finer Polish `τ' ≤ τ` forces `borel τ' = borel τ`. Surjecting `ℕ → ℕ` transfers separability
and hereditary Lindelöfness, yielding `borelSpace_prod`; on compact `K`, `(K × K) \ Δ` is Lindelöf
and yields a countable separating family in `C(K, ℝ)` embedding `K` into `ℕ → ℝ` (or via
`metrizableSpace_of_t3_secondCountable`). Countable separation separates cylinder images by
`AnalyticSet.measurablySeparable`, and Choquet capacitability gives compact inner regularity. For
`ProbabilityMeasure X`, `[T35Space X]` makes the weak topology Hausdorff, a finer Polish `τ' ≤ τ`
gives a continuous bijection from §1.1 in the Lusin case, and Jankov–von Neumann lifting along a
continuous surjection `(ℕ → ℕ) → X` gives surjectivity from `ProbabilityMeasure (ℕ → ℕ)` in the
Suslin case. Target 4 applies `AnalyticSet.measurableSet_of_compl`.

*Needs:* §1.1, §2.1; Mathlib `AnalyticSet.measurablySeparable`,
`AnalyticSet.measurableSet_of_compl`, `MeasureTheory.measurableSet_range_of_continuous_injective`,
`PolishSpace.exists_nat_nat_continuous_surjective`, `HereditarilyLindelofSpace`,
`TopologicalSpace.metrizableSpace_of_t3_secondCountable`, `Measure.InnerRegularCompactLTTop`; Tau
Ceti `TauCeti.IsChoquetCapacity.analyticSet_eq_biSup_isCompact`,
`TauCeti.IsChoquetCapacity.measure`, `MeasureTheory.AnalyticSet.exists_measurable_uniformization`.

**Checks.**

- A separable Hilbert space in its weak topology is `IsLusinTopSpace` and `T35Space` (hence
  `StandardBorelSpace`), and its closed unit ball is metrizable by target 2.
- `[T35Space X]` is sharp for `ProbabilityMeasure X`: on a Hausdorff Suslin space with only constant
  continuous real functions, the weak topology is indiscrete.
- A non-Borel analytic `A ⊆ ℝ` is `IsSuslinTopSpace` and not `IsLusinTopSpace`.

### 5.2 Analytic measurable spaces and Souslin image preservation

**Definitions.**

- `AnalyticMeasurableSpace` (Cohn §8.6; D&M A III.16): `[MeasurableSpace X]` with
  `CountablySeparated X` and `IsEmpty X ∨ ∃ f : (ℕ → ℕ) → X, Measurable f ∧ Surjective f`.

**Targets.**

1. **Characterizations and inclusions** (Cohn §8.6; D&M A III.16, III.20, III.68).
   `AnalyticMeasurableSpace X` holds iff `X` is measurably isomorphic (`≃ᵐ`) to an analytic subset
   of `ℕ → Bool` (`analyticMeasurableSpace_iff_exists_measurableEquiv_analyticSet`), and iff `X`
   admits a compatible `IsSuslinTopSpace` topology
   (`analyticMeasurableSpace_iff_exists_isSuslinTopSpace`). Every `IsSuslinTopSpace` Borel space and
   every `StandardBorelSpace` is `AnalyticMeasurableSpace`
   (`analyticMeasurableSpace_of_isSuslinTopSpace`, `IsSuslinTopSpace.instAnalyticMeasurableSpace`,
   `analyticMeasurableSpace_of_standardBorelSpace`,
   `StandardBorelSpace.instAnalyticMeasurableSpace`).
2. **Structure and permanence** (Cohn §8.6; D&M A III.18, III.21). Every `AnalyticMeasurableSpace`
   is `CountablyGenerated` and `SeparatesPoints`
   (`AnalyticMeasurableSpace.countablyGenerated_and_separatesPoints`). The class is preserved by
   binary products across universes (`AnalyticMeasurableSpace.prod`), countable products
   (`AnalyticMeasurableSpace.pi`), countable disjoint sums (`AnalyticMeasurableSpace.sigma`),
   measurable subsets (`AnalyticMeasurableSpace.subtype_of_measurableSet`), and countably separated
   measurable surjective images (`AnalyticMeasurableSpace.of_measurable_surjective`).

**Route.**

Embed `[CountablySeparated X]` into `ℕ → Bool` via
`measurable_injection_nat_bool_of_countablySeparated` (`j`); for measurable `E ⊆ X`, `j '' E` and
`j '' Eᶜ` are disjoint analytic images of `ℕ → ℕ` and separate by a Borel set via
`AnalyticSet.measurablySeparable`, proving `j` is a measurable isomorphism onto analytic
`Set.range j` (whose subspace topology gives the `IsSuslinTopSpace` equivalence). Permanence
composes surjections from `(ℕ → ℕ)²`, `ℕ → (ℕ → ℕ)`, `ℕ × (ℕ → ℕ)`, and Borel subsets `f ⁻¹' A` of
`ℕ → ℕ`.

*Needs:* §5.1; Mathlib `MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated`,
`AnalyticSet.measurablySeparable`, `MeasurableSet.analyticSet_image`.

**Checks.**

- Countable separation on the codomain is sharp in `of_measurable_surjective`: the identity
  `(ℝ, borel ℝ) → (ℝ, countable-cocountable)` is a measurable surjection onto a
  non-countably-generated space.
- Any non-Borel analytic `A ⊆ ℝ` is `AnalyticMeasurableSpace` and not `StandardBorelSpace`.

### 5.3 Blackwell and strongly Blackwell spaces, atom determination, and the Borel graph theorem

**Definitions.**

- `SameMeasurableAtoms` (Cohn §8.6): `∀ x, @measurableAtom X m₁ x = @measurableAtom X m₂ x`.
- `IsAtomSaturated`: `∀ x ∈ s, @measurableAtom X m x ⊆ s`.
- `IsBlackwellSpace` (Blackwell; Cohn §8.6; Bhaskara Rao–Rao Ch. 2 §§8–11): countably generated
  `(X, m)` such that every countably generated `m' ≤ m` with `SameMeasurableAtoms m' m` equals `m`.
- `IsStronglyBlackwellSpace` (Maitra; Bhaskara Rao–Rao Ch. 2 §§8–11): countably generated `(X, m)`
  where every `m`-measurable `m'`-atom-saturated set belongs to `m'` for every countably generated
  `m' ≤ m` (`IsStronglyBlackwellSpace.instIsBlackwellSpace`).

**Targets.**

1. **Atoms and strong Blackwell equivalence** (Cohn §8.6; Bhaskara Rao–Rao Ch. 2 §§8–11). In
   point-separating spaces, `measurableAtom x = {x}`
   (`measurableAtom_eq_singleton_of_separatesPoints`). In countably generated `m'`, a countable
   `m'`-measurable family separates all distinct `m'`-atoms
   (`exists_countable_measurableSet_separating_atoms`). `IsStronglyBlackwellSpace X` holds iff
   `CountablyGenerated X` and any two countably generated `m₁, m₂ ≤ m` with
   `SameMeasurableAtoms m₁ m₂` coincide (`isStronglyBlackwellSpace_iff_eq_of_sameMeasurableAtoms`).
2. **Blackwell and Mackey–Blackwell theorems** (Blackwell Thms. 1, 4–5; Cohn Thm. 8.6.7; D&M A
   III.25–26). Every `AnalyticMeasurableSpace` is `IsStronglyBlackwellSpace`
   (`isStronglyBlackwellSpace_of_analyticMeasurableSpace`,
   `AnalyticMeasurableSpace.instIsStronglyBlackwellSpace`), and every countably generated
   point-separating sub-σ-algebra of an `AnalyticMeasurableSpace` equals the ambient σ-algebra
   (`eq_of_countablyGenerated_separatesPoints`).
3. **Permanence** (Maitra; Bhaskara Rao–Rao Ch. 2 §§8–11). Measurable subsets preserve
   `IsBlackwellSpace` (`IsBlackwellSpace.subtype_of_measurableSet`) and `IsStronglyBlackwellSpace`
   (`IsStronglyBlackwellSpace.subtype_of_measurableSet`); countably generated measurable surjective
   images preserve `IsStronglyBlackwellSpace` (`IsStronglyBlackwellSpace.of_measurable_surjective`).
4. **Bijections, quotient factorization, and Borel graph theorems** (Cohn §8.6; D&M A III.22, III.26
   & Rem. (b)). Every measurable bijection from a Blackwell space onto a countably generated,
   point-separating space is a `MeasurableEquiv`
   (`IsBlackwellSpace.isMeasurableEquiv_of_bijective`). For a measurable surjection `p : X → Y` from
   strongly Blackwell `X` onto countably generated, point-separating `Y`, any `h : Y → Z` into an
   arbitrary measurable space `Z` with `Measurable (h ∘ p)` is `Measurable`
   (`IsStronglyBlackwellSpace.factorsThrough_measurable`). If `X` is countably generated and
   point-separating and the graph subtype `{p : X × Y // p.2 = f p.1}` is `IsBlackwellSpace`, then
   `f` is `Measurable` (`IsBlackwellSpace.measurable_of_isBlackwellSpace_graph`), giving
   `MeasurableSet {p | p.2 = f p.1} ↔ Measurable f` between `AnalyticMeasurableSpace`s
   (`AnalyticMeasurableSpace.measurableSet_graph_iff_measurable`).

**Route.**

For Blackwell's theorem, the Marczewski map `q = mapNatBool` of countably generated `m' ≤ m` pulls
`m'` back from `ℕ → Bool` with fibers equal to `m'`-atoms; if `s ∈ m` is `m'`-atom-saturated,
`q '' s` and `q '' sᶜ` are disjoint analytic sets in `ℕ → Bool`, separated by Borel `C` with
`s = q ⁻¹' C ∈ m'`. Subset permanence extends a countably generated sub-σ-algebra on `A` by
adjoining `A` and `{C ∩ Aᶜ | C ∈ natGeneratingSequence X}` inside `m`; surjective permanence pulls
atom-saturated sets back along `f`. Target 4 applies the definitions to `mY.comap f`, `mY.comap p`,
and `Prod.fst` on the graph subtype.

*Needs:* §5.2; Mathlib `measurableAtom`,
`MeasurableSpace.measurableAtom_eq_countablyGeneratedAtom_natGeneratingSequence`,
`MeasurableSpace.mapNatBool`, `AnalyticSet.measurablySeparable`; Tau Ceti
`MeasurableSpace.CountablyGenerated.iSup`.

**Checks.**

- For non-Borel `V ⊆ [0, 1]`, `borel [0, 1] ⊔ generateFrom {V}` is countably generated and separates
  points, yet strictly refines `borel [0, 1]` with the same atoms, so it is not Blackwell.
- There exists a coanalytic (`Π¹₁`) subset of `[0, 1]²` that is not `IsBlackwellSpace` (Maitra).
- Countable generation is sharp in Mackey–Blackwell: the countable-cocountable σ-algebra separates
  points strictly below `borel ℝ`.

## Worked examples

1. **Discounted Borel-space dynamic programming (B&S Chs. 7–8).** Take inventory state `X = ℝ`,
   order `A = [0, ∞)`, closed feasible set `D = {(x, a) | 0 ≤ x + a}`, and transition
   `q (x, a) = ν.map (fun w ↦ x + a - w)`. By §1.1, `ProbabilityMeasure ℝ` is Polish. For lower
   semianalytic terminal penalty `J` and Borel stage cost `c`, §§3.2–3.3 preserve lower
   semianalyticity of `bellmanInf D q c α J`, §4.1 yields a universally measurable policy exact on
   its attainment set and `ε`-optimal elsewhere, and §§2.2–2.3 integrate infinite-horizon
   trajectories via `umTrajMeasure`. If `c, J` are bounded-below l.s.c. and coercive, §§1.3 and 4.2
   upgrade the policy to an exact Borel minimizer.
2. **Belief-state filtering and randomized rules.** For Polish hidden states `X`, belief states live
   in Polish standard Borel `ProbabilityMeasure X` (§1.1), Bayes updates are measurable via
   `condProbabilityMeasure` (§1.2), and laws over beliefs admit iterated disintegration (§1.2) and
   weakly continuous barycenters (§1.1). On a statistical experiment `(Ω, ℱ, {P_θ})`, a measurable
   posterior constraint `S ⊆ Ω × ProbabilityMeasure ℝ` admits one `UniversallyMeasurable` randomized
   rule valid simultaneously for every `P_θ` (§4.3).

## Scope and ownership

This roadmap owns the Polish and standard Borel geometry of `ProbabilityMeasure` and
`FiniteMeasure`, universal measurability and s-finite universally measurable kernels with
Ionescu–Tulcea, descriptive semianalytic calculus and measurable selection, and Lusin, Suslin,
analytic, and (strongly) Blackwell spaces (Layers 1–5).

| Area | Owner | Boundary |
|---|---|---|
| Polish & standard Borel `ProbabilityMeasure` / `FiniteMeasure`, Giry barycenter, measure-valued disintegration, parametric `EReal` integration | This roadmap (§§1.1–1.3) | Consumes Mathlib weak topology/Lévy–Prokhorov and Tau Ceti Giry–Borel; supplies [OptimalTransport](../OptimalTransport/README.md) |
| `universallyMeasurableSpace`, Souslin closure, `universalExtension`, s-finite `UMKernel` calculus, UM Ionescu–Tulcea | This roadmap (§§2.1–2.3) | Consumes Tau Ceti `AnalyticSet.nullMeasurableSet` and `TauCeti.souslinOperation` without duplicating them |
| Descriptive `IsLowerSemianalytic` / `IsUpperSemianalytic`, `partialInf`, measure-set analyticity, s-finite Borel kernel integration | This roadmap (§§3.1–3.3) | Distinct from real-analytic `TauCeti.IsSemianalytic`; shares analytic-set closure with [BorelEquivalenceRelations](../BorelEquivalenceRelations/README.md) |
| Semianalytic `ε`/exact selection & Bellman operator, inf-compact/Carathéodory/Filippov Borel selection, Sainte-Beuve–Aumann–Castaing | This roadmap (§§4.1–4.3) | Consumes Tau Ceti KRN and Jankov–von Neumann; feeds [MarkovDecisionProcesses](../MarkovDecisionProcesses/README.md) and [GeneralTheoryOfProcesses](../GeneralTheoryOfProcesses/README.md) (which owns filtrations, debut, and paving sections) |
| `IsSuslinTopSpace`, `IsLusinTopSpace`, `AnalyticMeasurableSpace`, `IsBlackwellSpace`, `IsStronglyBlackwellSpace` | This roadmap (§§5.1–5.3) | Effros Borel space and Polish group actions live in [InvariantDescriptiveSetTheory](../InvariantDescriptiveSetTheory/README.md) |

## Exact supplier contracts

### From Mathlib

- `Mathlib/MeasureTheory/Measure/{ProbabilityMeasure,FiniteMeasure,DiracProba,FiniteMeasureProd,HasOuterApproxClosed,Portmanteau,Prokhorov,LevyProkhorovMetric,GiryMonad}.lean`:
  `ProbabilityMeasure`, `FiniteMeasure`, `FiniteMeasure.continuous_mass`,
  `FiniteMeasure.tendsto_zero_of_tendsto_zero_mass`, `HasOuterApproxClosed`, `diracProba`,
  `continuous_diracProba`, `ProbabilityMeasure.continuous_map`,
  `ProbabilityMeasure.continuous_prod`, `ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`,
  `ProbabilityMeasure.continuous_integral_boundedContinuousFunction`,
  `ProbabilityMeasure.limsup_measure_closed_le_of_tendsto`,
  `ProbabilityMeasure.le_liminf_measure_open_of_tendsto`, `isTightMeasureSet_singleton`,
  `isCompact_closure_of_isTightMeasureSet`, `LevyProkhorov`,
  `LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure`,
  `LevyProkhorov.probabilityMeasureHomeomorph`, `isProbabilityMeasure_bind`,
  `Measurable.measure_of_isPiSystem_of_isProbabilityMeasure`.
- `Mathlib/Topology/MetricSpace/{Polish,HausdorffDistance}.lean`,
  `Mathlib/Topology/Compactness/{CompactlyGeneratedSpace,CompactlyCoherentSpace,Lindelof}.lean`,
  `Mathlib/Topology/Metrizable/Urysohn.lean`,
  `Mathlib/MeasureTheory/Constructions/Polish/Basic.lean`: `PolishSpace`,
  `IsCompletelyMetrizableSpace`, `TopologicalSpace.upgradeIsCompletelyMetrizable`,
  `CompactlyGeneratedSpace`, `CompactlyCoherentSpace`, `CompactlyCoherentSpace.isClosed_iff`,
  `HereditarilyLindelofSpace`, `TopologicalSpace.metrizableSpace_of_t3_secondCountable`,
  `Metric.infDist`, `StandardBorelSpace`, `upgradeStandardBorel`, `eq_borel_upgradeStandardBorel`,
  `PolishSpace.exists_nat_nat_continuous_surjective`, `MeasureTheory.AnalyticSet`,
  `MeasurableSet.analyticSet`, `MeasurableSet.analyticSet_image`, `AnalyticSet.iUnion`,
  `AnalyticSet.iInter`, `AnalyticSet.image_of_continuous`, `AnalyticSet.measurablySeparable`,
  `AnalyticSet.measurableSet_of_compl`, `MeasureTheory.measurableSet_range_of_continuous_injective`.
- `Mathlib/MeasureTheory/Measure/{NullMeasurable,Trim,Typeclasses/SFinite}.lean`,
  `Mathlib/MeasureTheory/MeasurableSpace/{Constructions,CountablyGenerated}.lean`,
  `Mathlib/Probability/Kernel/{Defs,CondDistrib,MeasurableLIntegral,Composition/Comp,Composition/CompProd,Disintegration/Basic,Disintegration/StandardBorel,Disintegration/Unique,IonescuTulcea/Maps,IonescuTulcea/PartialTraj,IonescuTulcea/Traj}.lean`,
  `Mathlib/MeasureTheory/Constructions/ProjectiveFamilyContent.lean`: `NullMeasurableSpace`,
  `NullMeasurableSet`, `NullMeasurable.measurable_of_complete`, `Measure.completion`,
  `Measure.IsComplete`, `Measure.trim`, `MeasureTheory.trim_measurableSet_eq`,
  `MeasureTheory.lintegral_trim`, `exists_isFiniteMeasure_absolutelyContinuous`, `sfiniteSeq`,
  `sum_sfiniteSeq`, `measurableAtom`,
  `MeasurableSpace.measurableAtom_eq_countablyGeneratedAtom_natGeneratingSequence`,
  `MeasurableSpace.natGeneratingSequence`, `MeasurableSpace.CountablyGenerated`,
  `MeasurableSpace.SeparatesPoints`, `MeasurableSpace.CountablySeparated`,
  `MeasurableSpace.mapNatBool`,
  `MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated`, `ProbabilityTheory.Kernel`,
  `IsMarkovKernel`, `IsFiniteKernel`, `IsSFiniteKernel`,
  `ProbabilityTheory.IsSFiniteKernel.sfinite`, `Kernel.comp`, `Kernel.seq`, `Measure.compProd`,
  `Measurable.lintegral_kernel_prod_right`, `ProbabilityTheory.condDistrib`, `Measure.condKernel`,
  `Measure.condKernel.instIsCondKernel`, `Measure.disintegrate`,
  `ProbabilityTheory.eq_condKernel_of_measure_eq_compProd`, `Kernel.traj`, `Kernel.trajMeasure`,
  `IicProdIoc`, `MeasurableEquiv.piSingleton`, `frestrictLe`, `frestrictLe₂`,
  `MeasureTheory.measurableCylinders`, `MeasureTheory.projectiveFamilyContent`,
  `MeasureTheory.AddContent.measure`.

### From Tau Ceti

- `TauCeti/MeasureTheory/Measure/ProbabilityMeasure/{Convex,Separable,Borel}.lean`,
  `TauCeti/MeasureTheory/Measure/{LevyProkhorovMetric,LowerSemicontinuousLintegral}.lean`:
  `MeasureTheory.ProbabilityMeasure.convexComb`,
  `MeasureTheory.ProbabilityMeasure.instSeparableSpace`,
  `MeasureTheory.ProbabilityMeasure.instSecondCountableTopology`,
  `TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace`,
  `Topology.IsInducing.borelSpace_probabilityMeasure`,
  `MeasureTheory.Measure.levyProkhorovEDist_map_le_of_edist_le`,
  `TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure`.
- `TauCeti/MeasureTheory/Constructions/Polish/{Analytic,Capacitability,Graph}.lean`,
  `TauCeti/MeasureTheory/MeasurableSpace/{Analytic,CountablyGenerated,Projection,Selection,Souslin,Uniformization}.lean`:
  `MeasureTheory.AnalyticSet.inter`, `MeasureTheory.AnalyticSet.inter_measurableSet`,
  `MeasureTheory.AnalyticSet.inter_preimage`, `MeasureTheory.AnalyticSet.union`,
  `MeasureTheory.AnalyticSet.prod`, `MeasureTheory.AnalyticSet.image_fst`,
  `MeasureTheory.AnalyticSet.image_snd`, `MeasureTheory.AnalyticSet.relPreimage`,
  `TauCeti.souslinOperation`, `TauCeti.souslinClosure`, `TauCeti.IsChoquetCapacity`,
  `TauCeti.IsChoquetCapacity.measure`, `TauCeti.IsChoquetCapacity.analyticSet_eq_biSup_isCompact`,
  `TauCeti.measurableSet_graph_iff_measurable`, `TauCeti.analyticSet_graph_iff_measurable`,
  `MeasureTheory.AnalyticSet.nullMeasurableSet`,
  `MeasureTheory.NullMeasurableSet.of_generateFrom_analyticSet`,
  `MeasurableSet.exists_countable_subset_generateFrom`,
  `Set.Countable.exists_measurable_comap_eq_generateFrom`,
  `Measurable.exists_eq_measurable_comp_prodMap`, `MeasurableSpace.CountablyGenerated.iSup`,
  `MeasurableSet.nullMeasurableSet_image_snd`, `TauCeti.exists_measurable_forall_mem`,
  `IsClosed.exists_measurable_forall_mem`, `Continuous.exists_measurable_isMinOn`,
  `MeasureTheory.AnalyticSet.exists_measurable_uniformization`,
  `MeasureTheory.AnalyticSet.exists_measurable_ae_uniformization`.
- `TauCeti/Probability/Kernel/{ProbabilityMeasure,Disintegration/SigmaFinite,IonescuTulcea/Traj}.lean`:
  `ProbabilityTheory.Kernel.probabilityMeasure`,
  `ProbabilityTheory.Kernel.probabilityMeasure_toMeasure`,
  `ProbabilityTheory.Kernel.measurable_probabilityMeasure`, `TauCeti.Probability.samplingKernel`,
  `MeasureTheory.Measure.sigmaFiniteCondKernel`, `ProbabilityTheory.Kernel.eq_trajMeasure`.

## References

- **[Aliprantis–Border]** C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis: A
  Hitchhiker's Guide*, 3rd ed., Springer, 2006. Ch. 18 (Thms. 18.17, 18.19).
- **[B&S]** D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete-Time Case*,
  Academic Press, 1978 (reprinted Athena Scientific, 1996). Ch. 7 (§§7.4–7.7: Props. 7.20, 7.23,
  7.27, 7.29–7.31, 7.33–7.34, 7.42–7.48, 7.50; Lems. 7.21, 7.26–7.28, 7.30; Defs. 7.18–7.19, 7.21);
  Ch. 8 (§8.2, Prop. 8.2).
- **[Bhaskara Rao–Rao]** K. P. S. Bhaskara Rao and B. V. Rao, *Borel Spaces*, Dissertationes
  Mathematicae **190**, Polish Academy of Sciences, 1981. Ch. 2 (§§8–11, Blackwell and strongly
  Blackwell spaces).
- **[Billingsley]** P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999. §2
  (Thm. 2.1), §6 (Thm. 6.8).
- **[Blackwell]** D. Blackwell, *On a class of probability spaces*, Proc. Third Berkeley Symp. Math.
  Statist. Probab., Vol. II, Univ. of California Press, 1956. Thms. 1, 4–5.
- **[Bogachev I]** V. I. Bogachev, *Measure Theory*, Vol. I, Springer, 2007. §1.10 (Thm. 1.10.5).
- **[Bogachev II]** V. I. Bogachev, *Measure Theory*, Vol. II, Springer, 2007. §§6.6–6.7 (Thm.
  6.7.4), §7.1 (Ex. 7.1.3), §8.2 (Thm. 8.2.3), §8.9 (Thm. 8.9.4).
- **[Brown–Purves]** L. D. Brown and R. Purves, *Measurable selections of extrema*, Ann. Statist.
  **1** (1973), no. 5, 902–912. Thms. 1–2.
- **[Castaing–Valadier]** C. Castaing and M. Valadier, *Convex Analysis and Measurable
  Multifunctions*, Lecture Notes in Mathematics **580**, Springer, 1977. Ch. III (Thms. III.9,
  III.22, III.30, III.38).
- **[Cohn]** D. L. Cohn, *Measure Theory*, 2nd ed., Birkhäuser, 2013. §§8.4–8.6 (Thms. 8.4.1, 8.5.3,
  8.6.7; Prop. 8.4.4), §10.4.
- **[D&M A]** C. Dellacherie and P.-A. Meyer, *Probabilities and Potential* (Part A, Chs. I–IV),
  North-Holland, 1978. Ch. III (III.16, III.18–22, III.24–26, III.28, III.33(a), III.60, III.63–69).
- **[FKZ12]** E. A. Feinberg, P. O. Kasyanov, and N. V. Zadoianchuk, *Average cost Markov decision
  processes with weakly continuous transition probabilities*, Math. Oper. Res. **37** (2012), no. 4,
  591–607. Thm. 2.1.
- **[FKZ13]** E. A. Feinberg, P. O. Kasyanov, and N. V. Zadoianchuk, *Berge's theorem for noncompact
  image sets*, J. Math. Anal. Appl. **397** (2013), no. 1, 255–259. Thms. 1.1–1.2.
- **[Fremlin]** D. H. Fremlin, *Measure Theory*, Vol. 4: *Topological Measure Spaces*, Torres
  Fremlin, 2003. Ch. 43 (431A, 434D).
- **[Giry]** M. Giry, *A categorical approach to probability theory*, in *Categorical Aspects of
  Topology and Analysis*, Lecture Notes in Mathematics **915**, Springer, 1982.
- **[Kallenberg]** O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021. Ch.
  8 (Thm. 8.5).
- **[Kechris]** A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics
  **156**, Springer, 1995. §14 (Thm. 14.2), §17 (§17.E; Thms. 17.20, 17.23), §29 (Thm. 29.26).
- **[Maitra]** A. Maitra, *Coanalytic sets that are not Blackwell spaces*, Fund. Math. **67**
  (1970), 251–254.
- **[Sainte-Beuve]** M.-F. Sainte-Beuve, *On the extension of von Neumann–Aumann's theorem*, J.
  Funct. Anal. **17** (1974), no. 1, 112–129. Thms. 3–4.
- **[Schwartz]** L. Schwartz, *Radon Measures on Arbitrary Topological Spaces and Cylindrical
  Measures*, Oxford University Press, 1973. Part I, Ch. II (§§1–2, §5).
