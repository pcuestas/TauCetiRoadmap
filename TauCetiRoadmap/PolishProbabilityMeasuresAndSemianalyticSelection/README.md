# Roadmap: Polish spaces of probability measures, universal measurability, and semianalytic selection

**Summary.** The Borel probability measures on a Polish space form a Polish space, and those on a
standard Borel space form a standard Borel space. On this foundation the roadmap builds the measure
theory of discrete-time stochastic control on Borel and Suslin spaces: topological Lusin and Suslin
spaces, universally measurable sets, maps and kernels, semianalytic functions, measurable selection,
and Blackwell spaces.

Layer 0 develops topological Lusin and Suslin spaces and analytic measurable spaces, establishing
their permanence properties, compact metrizability, compact inner regularity, Cantor analytic
coding, and the analytic graph theorem. Layer 1 proves that the Lévy–Prokhorov metric is complete
and builds a cemetery-point homeomorphism for finite measures, so that probability and finite Borel
measures on a Polish space form Polish spaces; it adds weak embeddings with Gδ ranges, the Giry
barycenter, regular conditional probabilities as measurable maps into the space of probability
measures, and joint measurability and semicontinuity of (x, P) ↦ ∫ f(x, y) P(dy) under the
convention ∞ − ∞ = +∞. Layer 2 constructs the universal σ-algebra, closed under Souslin's operation
and, on a product of uncountable Polish spaces, strictly larger than the product of the universal
σ-algebras; s-finite universally measurable kernels compose, satisfy Fubini–Tonelli, and generate
trajectory laws by the Ionescu–Tulcea theorem. Layer 3 shows that lower semianalytic functions are
stable under partial infima, upper semianalytic functions are stable under partial suprema over
analytic domains, and both classes are stable under integration against s-finite Borel kernels.
Layer 4 derives the selection theorems: ε-optimal universally measurable selectors exact wherever
the infimum is attained, yielding one step of the Bellman recursion; exact measurable minimizers
under inf-compactness; the measurable maximum theorem and Filippov's lemma; and the theorems of
Sainte-Beuve, Aumann, and Castaing–Valadier over an arbitrary measurable base. Layer 5 proves Lusin
and Suslin permanence for spaces of probability measures and establishes Blackwell's sub-σ-algebra
theorem, quotient factorization, and the Borel graph theorem.

The roadmap supplies Polish spaces of measures and universally measurable selection of transport
plans to [OptimalTransport](../OptimalTransport/README.md), the unfiltered descriptive foundation to
[GeneralTheoryOfProcesses](../GeneralTheoryOfProcesses/README.md), and Bellman preservation and
policy selection to [MarkovDecisionProcesses](../MarkovDecisionProcesses/README.md); it shares
analytic-set infrastructure with [BorelEquivalenceRelations](../BorelEquivalenceRelations/README.md)
and [InvariantDescriptiveSetTheory](../InvariantDescriptiveSetTheory/README.md).

## Conventions

- **Polish, Suslin, and standard Borel spaces.** A *Polish Borel space* carries
  `[TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]`. A *topological Suslin
  space* (`IsSuslinTopSpace X`, §0.1) is a Hausdorff continuous image of `ℕ → ℕ` (or empty), and a
  *topological Lusin space* (`IsLusinTopSpace X`, §0.1) is a Hausdorff coarsening of a Polish
  topology. On `[StandardBorelSpace X]`, `upgradeStandardBorel X` supplies a compatible Polish
  topology.
- **Measure spaces.** `ProbabilityMeasure X` and `FiniteMeasure X` carry Mathlib's weak topology
  under `[OpensMeasurableSpace X]` and the Giry σ-algebra for any `[MeasurableSpace X]`; on Polish
  Borel spaces, Tau Ceti identifies Giry with weak Borel for `ProbabilityMeasure X` and §1.1 extends
  this identification to `FiniteMeasure X`.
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

## Layer 0: Topological Lusin and Suslin spaces and analytic measurable spaces

### 0.1 Topological Lusin and Suslin spaces

**Definitions.**

- `IsSuslinTopSpace` (D&M A III.16, III.67): `[TopologicalSpace X]` with `T2Space X` and
  `AnalyticSet (Set.univ : Set X)` (`PolishSpace.instIsSuslinTopSpace`,
  `IsLusinTopSpace.instIsSuslinTopSpace`).
- `IsLusinTopSpace` (D&M A III.16, III.67): `[τ : TopologicalSpace X]` with `T2Space X` and a finer
  Polish topology `τ' ≤ τ` (`PolishSpace.instIsLusinTopSpace`).

**Targets.**

1. **Hierarchy, subspaces, and images** (D&M A III.16, III.67–68; Bogachev II §§6.6–6.7). Every
   `IsLusinTopSpace` is `IsSuslinTopSpace` (`isSuslinTopSpace_of_isLusinTopSpace`); in Hausdorff
   `Y`, `IsSuslinTopSpace A ↔ AnalyticSet A` (`isSuslinTopSpace_subtype_iff_analyticSet`);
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
3. **Permanence** (D&M A III.67–68; Bogachev II §6.6). Countable products (`IsLusinTopSpace.pi`,
   `IsSuslinTopSpace.pi`) and countable disjoint sums (`IsLusinTopSpace.sigma`,
   `IsSuslinTopSpace.sigma`) preserve both classes; Borel subsets of `IsLusinTopSpace` Borel spaces
   are `IsLusinTopSpace` (`IsLusinTopSpace.subtype_of_measurableSet`).
4. **Analytic graph theorem** (D&M A III.22, III.68). Between `IsSuslinTopSpace` Borel `X, Y`,
   `AnalyticSet {p : X × Y | p.2 = f p.1} ↔ Measurable f`
   (`analyticSet_graph_iff_measurable_of_isSuslinTopSpace`).

**Route.**

For `IsLusinTopSpace.standardBorelSpace`, `measurableSet_range_of_continuous_injective` on open sets
of the finer Polish `τ' ≤ τ` forces `borel τ' = borel τ`. Surjecting `ℕ → ℕ` transfers separability
and hereditary Lindelöfness, yielding `borelSpace_prod`; on compact `K`, `(K × K) \ Δ` is Lindelöf
and yields a countable separating family in `C(K, ℝ)` embedding `K` into `ℕ → ℝ` (applying
`metrizableSpace_of_t3_secondCountable`). Countable separation separates cylinder images by
`AnalyticSet.measurablySeparable`, and Choquet capacitability gives compact inner regularity.
Target 4 applies `AnalyticSet.measurableSet_of_compl`.

*Needs:* Mathlib `AnalyticSet.measurablySeparable`, `AnalyticSet.measurableSet_of_compl`,
`MeasureTheory.measurableSet_range_of_continuous_injective`,
`PolishSpace.exists_nat_nat_continuous_surjective`, `HereditarilyLindelofSpace`,
`TopologicalSpace.metrizableSpace_of_t3_secondCountable`, `Measure.InnerRegularCompactLTTop`;
Tau Ceti `TauCeti.IsChoquetCapacity.analyticSet_eq_biSup_isCompact`,
`TauCeti.IsChoquetCapacity.measure`.

**Checks.**

- A separable Hilbert space in its weak topology is `IsLusinTopSpace` and `T35Space` (hence
  `StandardBorelSpace`), and its closed unit ball is metrizable by target 2.
- A non-Borel analytic `A ⊆ ℝ` is `IsSuslinTopSpace` and not `IsLusinTopSpace`.

### 0.2 Analytic measurable spaces and Souslin image preservation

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

*Needs:* §0.1; Mathlib `MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated`,
`AnalyticSet.measurablySeparable`, `MeasurableSet.analyticSet_image`.

**Checks.**

- Countable separation on the codomain is sharp in `of_measurable_surjective`: the identity
  `(ℝ, borel ℝ) → (ℝ, countable-cocountable)` is a measurable surjection onto a
  non-countably-generated space.
- Any non-Borel analytic `A ⊆ ℝ` is `AnalyticMeasurableSpace` and not `StandardBorelSpace`.

## Layer 1: Polish and standard Borel spaces of probability measures, measure-valued disintegration, and integration functionals

### 1.1 Lévy–Prokhorov completeness, Polish and standard Borel measure spaces, and Giry barycenters

**Definitions.**

- `barycenter` (Giry; Kechris §17.E): Giry multiplication
  `M ↦ (M : Measure (ProbabilityMeasure X)).bind Subtype.val`.

**Targets.**

1. **Weak embeddings and `Gδ` concentration** (Billingsley Thm. 2.1; Bogachev II Thm. 8.2.3; B&S
   Lem. 7.10, Props. 7.21, 7.23; Kechris Thms. 17.20, 17.23). Pushforward along a topological
   embedding from Borel `X` into Borel `[HasOuterApproxClosed Y]` is a weak embedding
   (`isEmbedding_probabilityMeasure_map`). For `Gδ` `s ⊆ Y` under
   `[HasOuterApproxClosed Y] [OpensMeasurableSpace Y]`, `{P | P s = 1}` is `Gδ`
   (`isGδ_setOf_probabilityMeasure_apply_eq_one_of_isGδ`). Between Polish Borel spaces,
   `P ↦ P.map e` embeds onto `{Q | Q (Set.range e) = 1}`, which is `Gδ`
   (`isEmbedding_and_isGδ_range_map_probabilityMeasure`).
2. **Lévy–Prokhorov completeness** (Billingsley Thm. 6.8; Bogachev II Thm. 8.9.4). On complete
   separable metric Borel `X`, `LevyProkhorov (ProbabilityMeasure X)` and
   `LevyProkhorov (FiniteMeasure X)` are complete (`completeSpace_levyProkhorov_probabilityMeasure`,
   `instCompleteSpaceLevyProkhorovProbabilityMeasure`, `completeSpace_levyProkhorov_finiteMeasure`,
   `instCompleteSpaceLevyProkhorovFiniteMeasure`).
3. **Polish and standard Borel structure** (B&S Prop. 7.23, Cor. 7.25.1; Kechris Thms. 17.23–17.24;
   Bogachev II Thm. 8.9.4). For Polish Borel `X`, `ProbabilityMeasure X` is completely metrizable
   and Polish (`isCompletelyMetrizableSpace_probabilityMeasure`, `polishSpace_probabilityMeasure`,
   `instPolishSpaceProbabilityMeasure`), and `FiniteMeasure X` maps by a cemetery-point weak
   homeomorphism and measurable equivalence `μ ↦ (1 + μ univ)⁻¹ • (μ.map Sum.inl + δ_{Sum.inr ()})`
   onto the open subspace `{Q | 0 < Q {Sum.inr ()}}` of `ProbabilityMeasure (X ⊕ Unit)`
   (`exists_finiteMeasure_cemetery_homeomorph`), yielding Giry–Borel identification
   (`borelSpace_finiteMeasure`) and Polishness (`polishSpace_finiteMeasure`,
   `instPolishSpaceFiniteMeasure`). For `[StandardBorelSpace X]`, both are standard Borel
   (`standardBorelSpace_probabilityMeasure`, `instStandardBorelSpaceProbabilityMeasure`,
   `standardBorelSpace_finiteMeasure`, `instStandardBorelSpaceFiniteMeasure`).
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
completeness on `ProbabilityMeasure X`, fix `ε > 0` and summable `ε_m`: for each `m`, choose a
Cauchy index `N_m`, approximate `P_{N_m}` by a compact set (`isTightMeasureSet_singleton`), cover it
by finitely many `2⁻⁽ᵐ⁺¹⁾`-balls, transfer mass to `n ≥ N_m` via the Lévy–Prokhorov inequality, and
cover the finitely many `n < N_m` similarly to obtain closed sets `F_m` covered by finitely many
`2⁻ᵐ`-balls with `inf_n P_n(F_m) ≥ 1 - ε_m`; then `⋂ m, F_m` is closed and totally bounded, hence
compact, so Prokhorov compactness extracts a limit. For `FiniteMeasure X`, first prove total mass
converges: if the limiting mass is `0`, `FiniteMeasure.tendsto_zero_of_tendsto_zero_mass` finishes
directly; if positive, normalize to `ProbabilityMeasure X`. Polishness of `ProbabilityMeasure X`
transports completeness via `probabilityMeasureHomeomorph` and Tau Ceti second countability. For
`FiniteMeasure X`, the cemetery-point map into `ProbabilityMeasure (X ⊕ Unit)` (`Sum.borelSpace`,
works even for empty `X`) lands homeomorphically and measurably on the open set
`{Q | 0 < Q {Sum.inr ()}}`, immediately transporting `BorelSpace`, `PolishSpace`, and
`StandardBorelSpace` without a disjoint-sum split. Standard Borel uses `upgradeStandardBorel X`;
Giry laws follow from `Measure.bind`.

*Needs:* Mathlib `LevyProkhorov.probabilityMeasureHomeomorph`,
`isCompact_closure_of_isTightMeasureSet`, `isTightMeasureSet_singleton`,
`TopologicalSpace.upgradeIsCompletelyMetrizable`, `upgradeStandardBorel`,
`ProbabilityMeasure.limsup_measure_closed_le_of_tendsto`,
`ProbabilityMeasure.le_liminf_measure_open_of_tendsto`,
`ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`, `FiniteMeasure.continuous_mass`,
`FiniteMeasure.tendsto_zero_of_tendsto_zero_mass`, `isProbabilityMeasure_bind`; Tau Ceti
`MeasureTheory.ProbabilityMeasure.convexComb`,
`MeasureTheory.ProbabilityMeasure.instSecondCountableTopology`,
`TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace`, `Sum.borelSpace`.

**Checks.**

- For empty `X`, `ProbabilityMeasure X = ∅` and `FiniteMeasure X = {0}`, both Polish and standard
  Borel; the cemetery map sends `0` to `δ_{Sum.inr ()}` in `ProbabilityMeasure (Empty ⊕ Unit)`.
- `HasOuterApproxClosed Y` cannot in general be omitted: on `[0, ω₁]`, the Dieudonné measure `P` has
  `P([0, ω₁)) = 1` and `P({ω₁}) = 0` yet `∫ f dP = f(ω₁)` for all `f ∈ C([0, ω₁])`, refuting `Gδ`
  concentration (Bogachev II Ex. 7.1.3); for weak embedding, on `Y = {a, b, c}` with opens
  `∅, {c}, {a, c}, {b, c}, Y` and discrete `X = {a, b}`, every `f ∈ C(Y, ℝ)` is constant, so
  `δ_a` and `δ_b` become topologically indistinguishable after pushforward. `[BorelSpace X]` and
  `[BorelSpace Y]` supply measurability of the pushforward and identify measures from continuous
  integrals.
- On incomplete `(0, 1]`, `diracProba (1 / (n + 1))` is Lévy–Prokhorov Cauchy without a limit.

### 1.2 Measure-valued Markov kernels and regular conditional probabilities

**Definitions.**

- `ofProbabilityMeasure`: unbundles measurable `p : α → ProbabilityMeasure Ω` into a Markov kernel
  (`isMarkovKernel_ofProbabilityMeasure`, `ofProbabilityMeasure_apply`).
- `markovKernelEquivMeasurableProbabilityMeasure`: equivalence
  `{κ : Kernel α Ω // IsMarkovKernel κ} ≃ {p : α → ProbabilityMeasure Ω // Measurable p}`
  (B&S Def. 7.12, Prop. 7.26).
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

1. **Algebraic and Bochner laws** (B&S §7.4.4).
   `erealIntegral μ f = erealUpperAdd (∫⁻ f⁺ ∂μ) (-∫⁻ f⁻ ∂μ)` (`erealIntegral_eq_erealUpperAdd`); it
   agrees with the Bochner integral on `Integrable f μ` (`erealIntegral_coe_eq_integral`), and for
   `AEMeasurable f μ` and `AEMeasurable g μ` distributes over `erealUpperAdd` when either both
   negative parts or both positive parts have finite integral (`erealIntegral_upperAdd`).
2. **Joint Giry measurability** (B&S Prop. 7.29). On measurable spaces `X, Y`, for `Measurable f`,
   `(x, P) ↦ ∫⁻ y, f (x, y) ∂P` (`ℝ≥0∞`-valued) and `(x, P) ↦ erealIntegral P (f (x, ·))`
   (`EReal`-valued) are jointly measurable (`measurable_lintegral_probabilityMeasure_prod`,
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

- `AEMeasurable` and one-sided finiteness are needed in target 1: on a two-point space with trivial
  σ-algebra, complementary singleton indicators have lower integral `0` and sum `1`, while on
  `[0, ∞)` with Lebesgue measure `f(x) = x` and `g(x) = -x` satisfy `erealUpperAdd f g = 0` with
  integral `0 ≠ ⊤ = erealUpperAdd ⊤ ⊥`.
- Boundedness below is sharp in target 3: for `f(x, y) = -y²` and
  `P_n = (1 - 1 / n) δ_0 + (1 / n) δ_n → δ_0`, `erealIntegral P_n f = -n → -∞ < 0`.

## Layer 2: The universal σ-algebra and universally measurable stochastic kernels

### 2.1 The universal σ-algebra, Souslin closure, composition stability, and canonical extension

**Definitions.**

- `universallyMeasurableSpace` (B&S Def. 7.18; Cohn §8.4):
  `⨅ P : @ProbabilityMeasure X m, @NullMeasurableSpace.instMeasurableSpace X m P`.
- `UniversallyMeasurableSet`, `UniversallyMeasurable` (B&S Defs. 7.18, 7.20): measurability in
  `universallyMeasurableSpace m`, and from `universallyMeasurableSpace mX` to `mY`.
- `analyticSigmaAlgebra` (B&S Def. 7.19):
  `MeasurableSpace.generateFrom {s : Set X | AnalyticSet s}`.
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
   (`eq_universalExtension_of_trim_eq`), and matches raw `μ` on `lintegral` and `erealIntegral` of
   `UniversallyMeasurable` functions (`lintegral_universalExtension`,
   `erealIntegral_universalExtension`).
3. **Idempotence, Souslin closure, analytic sets, and projection** (B&S Lems. 7.26–7.27, Prop. 7.42;
   Cohn Thm. 8.4.1, Prop. 8.4.4; Fremlin 431A, 434D; D&M A III.28, III.33(a); Bogachev I Thm.
   1.10.5). `universallyMeasurableSpace` is idempotent (`universallyMeasurableSpace_idem`) and
   closed under Souslin's operation (`universallyMeasurableSet_souslinOperation`). On Polish Borel
   `X`, `mX ≤ analyticSigmaAlgebra X` (`borel_le_analyticSigmaAlgebra`); on Hausdorff
   `[OpensMeasurableSpace X]`, `analyticSigmaAlgebra X ≤ universallyMeasurableSpace mX`
   (`analyticSigmaAlgebra_le_universallyMeasurableSpace`, `AnalyticSet.universallyMeasurableSet`).
   Projections of product-measurable sets `s ⊆ X × Ω` along a standard Borel factor `X` stay
   universally measurable (`isUniversallyMeasurableSet_image_snd`).
4. **Composition and products** (B&S Prop. 7.44; Cohn §8.4; Kechris Thm. 14.2, §26.A).
   `UniversallyMeasurable f` holds iff `f` is measurable between universal σ-algebras
   (`universallyMeasurable_iff_measurable_universallyMeasurableSpace`), giving composition closure
   (`UniversallyMeasurable.comp`). The inclusion `𝒰(X) ⊗ 𝒰(Y) ≤ 𝒰(X × Y)` holds in general
   (`prod_universallyMeasurableSpace_le`) and is strict in ZFC on uncountable Polish Borel `X, Y`
   (`prod_universallyMeasurableSpace_lt`).

**Route.**

Dominate s-finite `μ` via `exists_isFiniteMeasure_absolutelyContinuous` and sum
`universalExtension (sfiniteSeq μ n)`. Uniqueness sandwiches `E₁ ⊆ s ⊆ E₂` in `m` with
`μ (E₂ \ E₁) = 0`. For `lintegral_universalExtension`, first pass from `UniversallyMeasurable f` to
a raw `m`-measurable representative `f₀ =ᵐ[μ] f` (which agrees `universalExtension μ`-a.e. since
null sets coincide), then invoke `lintegral_trim` on `f₀` (and split into positive/negative parts
for `erealIntegral`). For Souslin closure on any measurable space `(X, m)`, fix
`P : ProbabilityMeasure X` and replace the countably many scheme entries `f l` (`l : List ℕ`)
simultaneously by raw `m`-measurable `g l` with `P (f l Δ g l) = 0`; outside the `P`-null set
`⋃ l, f l Δ g l`, the Souslin set agrees with
`Prod.snd '' {(a, x) : (ℕ → ℕ) × X | ∀ n, x ∈ g (a|_{≤ n})}`, which is
`P`-null-measurable by `MeasurableSet.nullMeasurableSet_image_snd`. For strictness on uncountable
Polish Borel `X, Y`, transport a universal `Σ¹₁` set (constructed on `(ℕ → ℕ)²` as in Kechris Thm.
14.2, §26.A) to `U ⊆ X × Y` whose `Y`-sections exhaust `Σ¹₁(X)`, and take an atomless probability
`μ` on `X`: any `S ∈ 𝒰(X) ⊗ 𝒰(Y)` uses countably many `𝒰(X)`-generators, which agree with Borel sets
on a `μ`-conull `Gδ` (hence uncountable Polish) subset `C ⊆ X`, making every section `S^y ∩ C` Borel
in `C` and contradicting existence of an analytic non-Borel subset of `C`.

*Needs:* §1.3; Mathlib `NullMeasurableSpace`, `Measure.completion`, `Measure.trim`,
`MeasureTheory.trim_measurableSet_eq`, `MeasureTheory.lintegral_trim`,
`exists_isFiniteMeasure_absolutelyContinuous`, `sfiniteSeq`, `sum_sfiniteSeq`; Tau Ceti
`MeasureTheory.AnalyticSet.nullMeasurableSet`, `MeasurableSet.nullMeasurableSet_image_snd`.

**Checks.**

- On empty or countable discrete `X`, `universallyMeasurableSpace m = m`.
- Composing two maps measurable from `analyticSigmaAlgebra` to the raw Borel σ-algebra can leave
  `analyticSigmaAlgebra` (whereas maps between copies of `analyticSigmaAlgebra` compose trivially,
  and `UniversallyMeasurable` maps compose into raw Borel targets by target 4; B&S Props. 7.44,
  7.50).
- `prod_universallyMeasurableSpace_lt` holds in ZFC, forcing §§2.2–2.3 to use
  `universallyMeasurableSpace (mX.prod mY)`.

### 2.2 Universally measurable stochastic kernels, composition, and Fubini–Tonelli

**Definitions.**

- `UMKernel` (B&S Defs. 7.12, 7.18): `@Kernel X Y (universallyMeasurableSpace mX) mY`, with fiber
  evaluation `UMKernel.eval`.
- `UMKernel.universalLift`: lift of s-finite `κ : UMKernel X Y` to target
  `universallyMeasurableSpace mY` (`UMKernel.instIsMarkovKernelUniversalLift`,
  `UMKernel.instIsFiniteKernelUniversalLift`, `UMKernel.instIsSFiniteKernelUniversalLift`).
- `UMKernel.umComp` (B&S Props. 7.45–7.46): composition of s-finite `UMKernel`s via
  `UMKernel.universalLift` and `Kernel.comp` (`UMKernel.instIsSFiniteKernelUmComp`,
  `UMKernel.instIsMarkovKernelUmComp`).
- `umCompProdMeasure`, `UMKernel.umCompProd` (B&S Props. 7.45–7.46): fiberwise binding of
  `universalExtension (UMKernel.eval κ x)` with `y ↦ (UMKernel.eval η (x, y)).map (Prod.mk y)`
  (`UMKernel.instIsMarkovKernelUmCompProd`, `UMKernel.instIsFiniteKernelUmCompProd`,
  `UMKernel.instIsSFiniteKernelUmCompProd`).
- `universalCompProd` (B&S Props. 7.45–7.46): composition-product measure on
  `universallyMeasurableSpace (mX.prod mY)` for s-finite `μ` and s-finite `κ : UMKernel X Y`.

**Targets.**

Assume s-finite `μ`, `κ : UMKernel X Y`, and `η`:

1. **Universal lift and composition** (B&S Lem. 7.28, Props. 7.45–7.46). Fibers are s-finite
   (`UMKernel.sFinite_eval`), fiberwise `universalExtension` is universally measurable
   (`measurable_universalExtension_umKernel`), and `UMKernel.universalLift` is s-finite
   (`UMKernel.isSFiniteKernel_universalLift`). `UMKernel.umComp` evaluates by universal integration
   (`UMKernel.umComp_apply`) and is associative (`UMKernel.umComp_assoc`).
2. **Kernel composition-product and Tonelli** (B&S Props. 7.45–7.46). `umCompProdMeasure κ η` is
   universally measurable (`measurable_umCompProdMeasure`), `UMKernel.umCompProd` preserves Markov,
   finite, and s-finite kernels (`isMarkovKernel_umCompProd`, `isFiniteKernel_umCompProd`,
   `isSFiniteKernel_umCompProd`), and universally measurable `f : X × Y × Z → ℝ≥0∞` satisfies
   kernel-level universal Tonelli (`universallyMeasurable_and_lintegral_umCompProd`).
3. **Measure-level Tonelli and `EReal` Fubini** (B&S Props. 7.45–7.46). Every
   `UniversallyMeasurable` `f : X × Y → ℝ≥0∞` satisfies Tonelli for `universalCompProd μ κ`
   (`lintegral_universalCompProd`), and every `UniversallyMeasurable` `f : X × Y → EReal` with
   finite positive- or negative-part joint integral satisfies Fubini for `erealIntegral`
   (`erealIntegral_universalCompProd`).

**Route.**

Proceed in seven acyclic stages, using `Kernel.seq` to reduce s-finite inputs to finite pieces:
(1) for finite `μ` and finite `κ`, construct `prod_base := ((universalExtension μ) ⊗ₘ κ).trim hle`
on `mX.prod mY` and define `universalCompProd μ κ := universalExtension prod_base`;
(2) prove integration on raw `(mX.prod mY)`-measurable rectangles and functions via
`Measure.lintegral_compProd`;
(3) sandwich any `B ∈ 𝒰(Y)` or `S ∈ 𝒰(X × Y)` between raw measurable sets `E₁ ⊆ S ⊆ E₂` with
`prod_base (E₂ \ E₁) = 0`, establishing `measurable_universalExtension_umKernel` and
`UMKernel.umComp`;
(4) prove measure-level universal Tonelli (`lintegral_universalCompProd`) by testing indicators via
stage 3 and monotone convergence, then split `f⁺`/`f⁻` for `erealIntegral_universalCompProd`;
(5) test `umCompProdMeasure κ η` against arbitrary `P : ProbabilityMeasure X` using stage 4 on
`universalCompProd P κ` to obtain `measurable_umCompProdMeasure` without assuming
`𝒰(X × Y) = 𝒰(X) ⊗ 𝒰(Y)`;
(6) build `UMKernel.umCompProd`, kernel-level Tonelli, and `UMKernel.umComp_assoc`;
(7) sum over `ℕ × ℕ` via `Kernel.seq` for s-finite kernels.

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
  `κ k` and `IicProdIoc k (k + 1)` (`isMarkovKernel_umStepKernel`,
  `instIsMarkovKernelUmStepKernel`).
- `umPartialTraj`: finite-horizon iterated `UMKernel` built via `UMKernel.umComp` and
  `umStepKernel` (`isMarkovKernel_umPartialTraj`, `instIsMarkovKernelUmPartialTraj`).
- `umTrajContent`, `umTrajFun`, `umTraj` (B&S Prop. 7.45): projective cylinder content, Carathéodory
  extension, and infinite-horizon trajectory kernel (`instIsMarkovKernelUmTraj`).
- `umTrajMeasure` (B&S Prop. 7.45): law on `Π n, X n` binding `universalExtension μ₀` with
  `umTraj κ 0`.

**Targets.**

For Markov transition kernels `κ n : UMKernel (Π i : Finset.Iic n, X i) (X (n + 1))` (B&S Prop.
7.45, Lem. 7.28):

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
   (`isUpperSemianalytic_iff_isLowerSemianalytic_neg`). On `[T2Space X]`, analyticity of all strict
   sublevels is equivalent to analyticity of all non-strict sublevels
   (`isLowerSemianalytic_iff_forall_le`). On `[TopologicalSpace X]`, `IsLowerSemianalytic f` is
   equivalent to analyticity of the strict epigraph `{(x, c) | f x < (c : EReal)}`
   (`isLowerSemianalytic_iff_analyticSet_epigraph`). On `[IsSuslinTopSpace X]`, `A` is analytic iff
   `-1_A` is lower semianalytic (`isLowerSemianalytic_neg_indicator_iff`).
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
`IsSuslinTopSpace.analyticSet_univ` handles empty `iSup` and `0 * f`. For `erealUpperAdd`,
`{erealUpperAdd f g < c} = ⋃_{q + r < c} ({f < q} ∩ {g < r})` (`q, r : ℚ`) handles `⊥ +^u ⊤ = ⊤`
directly; for ordinary `+`, `{f + g < c}` adjoins the analytic sets `{f = ⊥} ∪ {g = ⊥}` (each
`⋂ n : ℕ, {· < -n}`) to account for `⊥ + ⊤ = ⊥`. Borel precomposition pulls back along the analytic
graph (§0.1) via `AnalyticSet.relPreimage`.

*Needs:* §0.1, §1.3, §2.1; Mathlib `AnalyticSet.iUnion`, `AnalyticSet.iInter`,
`AnalyticSet.measurableSet_of_compl`; Tau Ceti `MeasureTheory.AnalyticSet.inter`,
`MeasureTheory.AnalyticSet.inter_measurableSet`, `MeasureTheory.AnalyticSet.inter_preimage`,
`MeasureTheory.AnalyticSet.union`, `MeasureTheory.AnalyticSet.prod`,
`MeasureTheory.AnalyticSet.image_fst`, `MeasureTheory.AnalyticSet.relPreimage`.

**Checks.**

- `AnalyticSet univ` is sharp for empty `iSup` and `0 * f`: on a discrete space of cardinality
  `> 𝔠`, `univ` is not analytic.
- Precomposition fails for non-Borel `UniversallyMeasurable` `g`: if `B ⊆ ℝ` is universally
  measurable and non-analytic, `fun x ↦ -B.indicator (1 : ℝ → EReal) x` has strict sublevel
  `B ∉ Σ¹₁`.

### 3.2 Partial infimum and supremum theorems over analytic domains

**Definitions.**

- `partialInf`: `⨅ y : Y, ⨅ (_ : (x, y) ∈ D), f (x, y)` (`⊤` when `D_x = ∅`).
- `partialSup`: `⨆ y : Y, ⨆ (_ : (x, y) ∈ D), f (x, y)` (`⊥` when `D_x = ∅`).

**Targets.**

1. **Partial infimum theorem** (B&S Prop. 7.47). On topological spaces `X, Y`, if
   `D ∩ {z | f z < (c : EReal)}` is analytic for every `c : ℝ`, then `partialInf D f` is
   `IsLowerSemianalytic` (`isLowerSemianalytic_partialInf_of_inter`); in particular, on Hausdorff
   `X, Y`, analytic `D ⊆ X × Y` and `IsLowerSemianalytic f` yield
   `IsLowerSemianalytic (partialInf D f)` (`isLowerSemianalytic_partialInf`).
2. **Partial supremum theorem**. Dually, on Hausdorff `X, Y`, analytic `D` and
   `IsUpperSemianalytic f` imply `IsUpperSemianalytic (partialSup D f)`
   (`isUpperSemianalytic_partialSup`).

**Route.**

`{x | partialInf D f x < (c : EReal)} = Prod.fst '' (D ∩ {z | f z < (c : EReal)})` is analytic by
`AnalyticSet.image_fst` (requiring no separation on `X, Y`); intersecting `D` with `{f < c}` uses
`AnalyticSet.inter` on Hausdorff `X, Y`, and target 2 negates via §3.1.

*Needs:* §3.1; Tau Ceti `MeasureTheory.AnalyticSet.inter`, `MeasureTheory.AnalyticSet.image_fst`.

**Checks.**

- For closed `F ⊆ ℝ × (ℕ → ℕ)` with non-Borel analytic projection `A`,
  `partialInf univ (-1_F) = -1_A` is lower semianalytic and not Borel (by contrast, any closed
  `F ⊆ ℝ × ℝ` has `F_σ`, hence Borel, projection).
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
because `f⁻` is lower semianalytic). For s-finite `q` on Suslin Borel `X, Y`, code `X, Y` measurably
onto analytic subsets `A_X, A_Y ⊆ (ℕ → Bool)` (§0.2), transport analytic cuts through the coding,
and extend `f` off `A_X × A_Y` by `⊤` (for lower semianalytic) or `⊥` (for upper semianalytic) so
semianalyticity is preserved. Decompose `q = ∑ n, q_n` via `Kernel.seq`, form the nonnegative Borel
weights `w_n(x) = (q_n x univ).toReal`, normalize `q_n x` to a probability kernel on `{w_n x > 0}`
(fixing an arbitrary law on `{w_n x = 0}` where the contribution is `0`), multiply each nonnegative
part by `w_n(x)` (showing multiplication by a nonnegative Borel weight preserves semianalyticity,
including `0 * ∞ = 0`, via rational splitting on `{w_n > 0}` and `{w_n = 0}`), sum the `f⁺` and `f⁻`
series separately, and combine via `erealUpperAdd`.

*Needs:* §0.1, §0.2, §1.1, §1.3, §2.1, §3.1; Mathlib `AnalyticSet.image_of_continuous`,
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
- `bellmanInf` (B&S Props. 7.47–7.48, §8.2):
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
3. **One-step Bellman preservation and policy selection** (B&S Props. 7.47–7.48, 7.50, §8.2). For
   topological Suslin Borel `X, A` (`[Nonempty A]`), analytic `D ⊆ X × A`, s-finite Borel
   `q : Kernel (X × A) X`, lower semianalytic `c, J`, and `α ≥ 0`, `bellmanInf D q c α J` is
   `IsLowerSemianalytic` and admits a `UniversallyMeasurable` policy `π : X → A` that is exact on
   its attainment set and `ε`-optimal (with `⊥`-fallback `b`) on `Prod.fst '' D`
   (`IsLowerSemianalytic.bellmanInf_and_exists_policy`).

**Route.**

For target 1, partition `{x ∈ Prod.fst '' D | ⊥ < f* x < ⊤}` into `analyticSigmaAlgebra`-measurable
strips `k · (ε / 2) ≤ f* x < (k + 1) · (ε / 2)` (`k : ℤ`), apply
`AnalyticSet.exists_measurable_uniformization` to each analytic slice `D ∩ {f < (k + 1) · (ε / 2)}`
(and to `D ∩ {f < b}` and `D`), and glue. For target 2, form the analytic non-strict epigraph
`E = {((x, r), y) | (x, y) ∈ D ∧ f (x, y) ≤ r}` (§3.1), pull `Prod.fst '' E` and a single Jankov–von
Neumann uniformizer `Ψ : X × ℝ → Y` back along `x ↦ (x, (partialInf D f x).toReal)` via
`UniversallyMeasurable.comp` (§2.1), and glue with the `f = ⊥` slice and target 1. Target 3 chains
§§3.1–3.3 with target 2.

*Needs:* §0.1, §1.3, §2.1, §3.1, §3.2, §3.3; Tau Ceti
`MeasureTheory.AnalyticSet.exists_measurable_uniformization`, `MeasureTheory.AnalyticSet.inter`,
`MeasureTheory.AnalyticSet.inter_measurableSet`, `MeasureTheory.AnalyticSet.union`.

**Checks.**

- Because `⊥ + (ε : EReal) = ⊥`, the fallback `b` is needed on `D = ℝ × ℝ`, `f(x, y) = y`.
- Target 1 lands in `σ(Σ¹₁)`, whereas exact selection in target 2 composes two `σ(Σ¹₁)`-measurable
  maps and lands in `𝒰(X)` (B&S Prop. 7.50).

### 4.2 Semicontinuous, inf-compact, and Carathéodory measurable selection

**Definitions.**

- `IsInfCompact` (FKZ13 Thms. 1.2, 3.1; B&S Prop. 7.33): for every compact `K ⊆ X` and `c : ℝ`,
  `{p ∈ D | p.1 ∈ K ∧ f p ≤ (c : EReal)}` is compact.

**Targets.**

1. **Inf-compact exact measurable selection** (FKZ13 Thms. 1.2, 3.1, 3.3; B&S Prop. 7.33). For
   compactly generated Hausdorff `[OpensMeasurableSpace X]`, Polish Borel `Y`, `IsInfCompact D f`,
   and `∀ x, ∃ y, (x, y) ∈ D ∧ f (x, y) < ⊤`, `partialInf D f` is `LowerSemicontinuous` and admits
   an exact `mX`-measurable minimizer `g : X → Y` (Borel when `[BorelSpace X]`)
   (`IsInfCompact.exists_measurable_minimizer`).
2. **Compact action space selection** (B&S Prop. 7.33). For `[OpensMeasurableSpace X]`, compact
   Polish Borel `Y`, closed `D ⊆ X × Y` with nonempty sections, and l.s.c. `f : X × Y → EReal`,
   `partialInf D f` is `LowerSemicontinuous` and admits an exact `mX`-measurable minimizer (Borel
   when `[BorelSpace X]`) (`LowerSemicontinuous.exists_measurable_minimizer_of_compactSpace`).
3. **Upper semicontinuous `ε`-optimal measurable selection** (B&S Lem. 7.21, Prop. 7.34). For
   `[OpensMeasurableSpace X]`, separable `[MeasurableSpace Y]` (`[Nonempty Y]`), open `D ⊆ X × Y`,
   u.s.c. `f : X × Y → EReal`, `ε > 0`, and `mX`-measurable fallback `b : X → ℝ`, `partialInf D f`
   is `UpperSemicontinuous` and admits an `ε`-optimal `mX`-measurable selector on `Prod.fst '' D`
   (Borel when `[BorelSpace X]` and `b` is Borel)
   (`UpperSemicontinuous.exists_measurable_eps_optimal_of_isOpen`).
4. **Measurable Maximum Theorem** (Aliprantis–Border Thm. 18.19; Brown–Purves Thms. 1–2). For
   measurable `Ω`, Polish Borel `Y`, weakly measurable nonempty compact-valued `Γ : Ω → Set Y`, and
   Carathéodory `f : Ω × Y → ℝ`, `ω ↦ sInf ((fun y ↦ f (ω, y)) '' Γ ω)` is measurable, the argmin
   correspondence is weakly measurable with nonempty compact values, and an exact measurable
   minimizer `g : Ω → Y` exists (`exists_measurable_minimizer_of_caratheodory`).
5. **Filippov's implicit function lemma** (Aliprantis–Border Thm. 18.17; Castaing–Valadier Thm.
   III.38). Under the same hypotheses on `Ω, Y, Γ` with separable metrizable Borel `Z`, Carathéodory
   `f : Ω × Y → Z`, and measurable `h : Ω → Z` satisfying `h ω ∈ f (ω, ·) '' Γ ω`, there exists
   measurable `g : Ω → Y` with `g ω ∈ Γ ω` and `f (ω, g ω) = h ω`
   (`exists_measurable_of_caratheodory_eq`).

**Route.**

In target 1, compactly generated Hausdorff `X` is `CompactlyCoherentSpace X`, so closedness is
tested on compact `K ⊆ X` (`CompactlyCoherentSpace.isClosed_iff`); Cantor's intersection theorem on
`C_n = {p ∈ D | p.1 ∈ K ∧ f p ≤ c + (n + 1)⁻¹}` shows
`⋂ n, Prod.fst '' C_n = {x ∈ K | partialInf D f x ≤ c}`. Repeating for `D ∩ (univ ×ˢ F)` (`F`
closed) makes the compact-valued minimizer correspondence weakly `mX`-measurable, and
Kuratowski–Ryll-Nardzewski (`TauCeti.exists_measurable_forall_mem`) selects `g`. In target 2,
`isClosedMap_fst_of_compactSpace` yields closed projections directly for any topological space `X`,
splitting on `{partialInf D f < ⊤}` and `{partialInf D f = ⊤}`. Target 3 uses `isOpenMap_fst` and
least-index selection from a countable dense sequence in `Y` (piecewise constant on a countable
`mX`-measurable partition, hence measurable for any `[MeasurableSpace Y]`). Target 4 builds a
measurable Castaing sequence directly via KRN on `closure (Γ ω ∩ ball (u n) (k + 1)⁻¹)` (falling
back to `Γ ω` off the measurable hit set) and uses compactness on a countable base of `Y` to verify
weak measurability of the argmin correspondence; target 5 minimizes
`(ω, y) ↦ dist (f (ω, y)) (h ω)`.

*Needs:* §3.2; Mathlib `CompactlyGeneratedSpace`, `CompactlyCoherentSpace.isClosed_iff`,
`isClosedMap_fst_of_compactSpace`, `isOpenMap_fst`, `TopologicalSpace.exists_dense_seq`; Tau Ceti
`TauCeti.exists_measurable_forall_mem`, `IsClosed.exists_measurable_forall_mem`.

**Checks.**

- The `< ⊤` hypothesis is sharp in target 1: if `D ⊆ (ℕ → ℕ)²` is closed without a Borel
  uniformization and `f ≡ ⊤`, `IsInfCompact D f` holds vacuously with no Borel selector.
- `[CompactlyGeneratedSpace X]` strictly generalizes `[MetrizableSpace X]` (covering sequential and
  locally compact Hausdorff spaces) and cannot in general be dropped in target 1 without net
  inf-compactness (FKZ13), whereas compact `Y` in target 2 requires neither compact generation nor
  Hausdorffness on `X`.
- In target 3, `[OpensMeasurableSpace X]` yields `mX`-measurability rather than Borel measurability:
  for `X = ℝ` with `mX = ⊤`, `D = ℝ²`, `f(x, y) = y`, and `b` below every Borel function at its
  indexed point, no Borel selector satisfies `g ≤ b`.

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
   `[PseudoMetricSpace Y] [PolishSpace Y]`, weak measurability of `Γ` is equivalent both to
   measurability of `ω ↦ Metric.infDist y (Γ ω)` for all `y : Y` and to existence of an
   `mΩ`-measurable Castaing representation; moreover, weak measurability implies measurable graph,
   and measurable graph implies universally measurable open-hit sets
   (`weaklyMeasurable_iff_measurable_infDist_and_castaing`).
3. **Aumann a.e. and complete-measure selection** (Cohn Thm. 8.5.3, Cor. 8.5.4; Castaing–Valadier
   Thm. III.22). For s-finite `μ` on `Ω` and nonempty `Y`, measurable `S ⊆ Ω × Y` admits an
   `mΩ`-measurable `g : Ω → Y` selecting `S` for `μ`-a.e. `ω ∈ Prod.fst '' S`
   (`MeasurableSet.exists_measurable_ae_mem`); under `[μ.IsComplete]`, `Prod.fst '' S` is
   `mΩ`-measurable and `g` selects `S` everywhere on `Prod.fst '' S`
   (`MeasurableSet.exists_measurable_mem_of_isComplete`).

**Route.**

In target 1, handle empty `Y` directly for projection; for nonempty `Y`, pull `S` back along a
measurable surjection `π : (ℕ → ℕ) → Y` (§0.2) to `S̃ ⊆ Ω × (ℕ → ℕ)`, factor
`S̃ = (Prod.map q id) ⁻¹' S₀` for measurable `q : Ω → (ℕ → Bool)` and Borel `S₀` via Tau Ceti's
`Measurable.exists_eq_measurable_comp_prodMap`, uniformize `S₀` by Jankov–von Neumann to `g₀`, and
set `g = π ∘ g₀ ∘ q` via §2.1. For universal Castaing in target 2, first select a global universally
measurable fallback `φ₀ : Ω → Y` from `Γ` via target 1, then for each `(n, k)` select on
`{ω | (Γ ω ∩ ball (u n) (k + 1)⁻¹).Nonempty}` (universally measurable by target 1) and patch with
`φ₀` off that domain. For the `mΩ`-measurable Castaing equivalence, apply KRN
(`TauCeti.exists_measurable_forall_mem`) to the nonempty closed-valued correspondence equal to
`closure (Γ ω ∩ ball (u n) (k + 1)⁻¹)` on the measurable hit set
`{ω | (Γ ω ∩ ball (u n) (k + 1)⁻¹).Nonempty}` and `Γ ω` on its complement (noting open `V` meets
the closure iff it meets the original intersection). Target 3 replaces the `μ`-null-measurable lift
`g₀ ∘ q` by a `μ`-a.e. equal `mΩ`-measurable map into `ℕ → ℕ` and uses
`NullMeasurable.measurable_of_complete` when complete.

*Needs:* §0.2, §2.1; Mathlib `Metric.infDist`, `TopologicalSpace.exists_dense_seq`,
`NullMeasurable.measurable_of_complete`; Tau Ceti `MeasurableSet.nullMeasurableSet_image_snd`,
`Measurable.exists_eq_measurable_comp_prodMap`, `TauCeti.exists_measurable_forall_mem`,
`MeasureTheory.AnalyticSet.exists_measurable_uniformization`.

**Checks.**

- Target 1 holds even when `Ω` carries the countable-cocountable σ-algebra and `Y` is a non-Borel
  analytic subset of `ℝ`.
- Without `[μ.IsComplete]`, `UniversallyMeasurable g` cannot be strengthened to `Measurable g`: a
  Borel set `S ⊆ [0, 1]²` with non-Borel projection admits no total Borel selector.

## Layer 5: Suslin probability-measure permanence and Blackwell spaces

### 5.1 Lusin and Suslin permanence of `ProbabilityMeasure`

**Targets.**

1. **Probability-measure permanence** (Bogachev II Thm. 8.9.6; cf. D&M A III.60). For
   `[TopologicalSpace X] [T35Space X] [MeasurableSpace X] [BorelSpace X]`, `ProbabilityMeasure X`
   preserves both `IsLusinTopSpace` and `IsSuslinTopSpace` (`isLusinTopSpace_probabilityMeasure`,
   `isSuslinTopSpace_probabilityMeasure`).

**Route.**

`[T35Space X]` makes the weak topology on `ProbabilityMeasure X` Hausdorff. In the Lusin case, a
finer Polish topology `τ' ≤ τ` with `borel τ' = borel τ` (§0.1) makes the identity a continuous
bijection from Polish `ProbabilityMeasure (X, τ')` (§1.1) onto `ProbabilityMeasure (X, τ)`. In the
Suslin case, lifting measures along a continuous surjection `(ℕ → ℕ) → X` via a universally
measurable section (`AnalyticSet.exists_measurable_uniformization` + §2.1) yields a continuous
surjection from Polish `ProbabilityMeasure (ℕ → ℕ)` (§1.1) onto `ProbabilityMeasure X`.

*Needs:* §0.1, §1.1, §2.1; Mathlib `ProbabilityMeasure.continuous_map`; Tau Ceti
`MeasureTheory.AnalyticSet.exists_measurable_uniformization`.

**Checks.**

- A separation hypothesis (such as `[T35Space X]`) cannot in general be omitted: on a Hausdorff
  Suslin space admitting only constant continuous real functions, the weak topology on
  `ProbabilityMeasure X` is indiscrete and fails Hausdorffness.
- For Polish `X`, both targets agree with `polishSpace_probabilityMeasure` (§1.1).

### 5.2 Blackwell and strongly Blackwell spaces, atom determination, and the Borel graph theorem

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
2. **Blackwell and Mackey–Blackwell theorems** (Blackwell Thm. 3; Cohn Thm. 8.6.7; D&M A III.25–26).
   Every `AnalyticMeasurableSpace` is `IsStronglyBlackwellSpace`
   (`isStronglyBlackwellSpace_of_analyticMeasurableSpace`,
   `AnalyticMeasurableSpace.instIsStronglyBlackwellSpace`), and every countably generated
   point-separating sub-σ-algebra of an `AnalyticMeasurableSpace` equals the ambient σ-algebra
   (`eq_of_countablyGenerated_separatesPoints`).
3. **Permanence** (Maitra; Bhaskara Rao–Rao Ch. 2 §§8–11). Measurable subsets preserve
   `IsBlackwellSpace` (`IsBlackwellSpace.subtype_of_measurableSet`) and `IsStronglyBlackwellSpace`
   (`IsStronglyBlackwellSpace.subtype_of_measurableSet`); countably generated measurable surjective
   images preserve `IsStronglyBlackwellSpace` (`IsStronglyBlackwellSpace.of_measurable_surjective`).
4. **Bijections, quotient factorization, and Borel graph theorems** (Blackwell Thms. 4–5; Cohn §8.6;
   D&M A III.22, III.26 & Rem. (b)). Every measurable bijection from a Blackwell space onto a
   countably generated, point-separating space is a `MeasurableEquiv`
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

*Needs:* §0.2; Mathlib `measurableAtom`,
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
   trajectories via `umTrajMeasure`. If `c, J` are bounded-below l.s.c. and coercive and every `x`
   admits a feasible `a` with finite total one-step cost `< ⊤`, §§1.3 and 4.2 upgrade the policy to
   an exact Borel minimizer.
2. **Belief-state filtering and randomized rules.** For Polish hidden states `X`, belief states live
   in Polish standard Borel `ProbabilityMeasure X` (§1.1), Bayes updates are measurable via
   `condProbabilityMeasure` (§1.2), and laws over beliefs admit iterated disintegration (§1.2) and
   weakly continuous barycenters (§1.1). On a statistical experiment `(Ω, ℱ, {P_θ})`, a measurable
   posterior constraint `S ⊆ Ω × ProbabilityMeasure ℝ` admits one `UniversallyMeasurable` randomized
   rule valid for every `ω ∈ Prod.fst '' S` simultaneously under all `P_θ` (§4.3).

## Scope and ownership

This roadmap owns topological Lusin/Suslin spaces, analytic measurable spaces, and (strongly)
Blackwell spaces, the Polish and standard Borel geometry of `ProbabilityMeasure` and
`FiniteMeasure`, universal measurability and s-finite universally measurable kernels with
Ionescu–Tulcea, and descriptive semianalytic calculus and measurable selection (Layers 0–5).

| Area | Owner | Boundary |
|---|---|---|
| `IsSuslinTopSpace`, `IsLusinTopSpace`, `AnalyticMeasurableSpace`, `IsBlackwellSpace`, `IsStronglyBlackwellSpace` | This roadmap (§§0.1–0.2, §§5.1–5.2) | Effros Borel space and Polish group actions live in [InvariantDescriptiveSetTheory](../InvariantDescriptiveSetTheory/README.md); [FunctionalMonotoneClassAndRegularDisintegration](../FunctionalMonotoneClassAndRegularDisintegration/README.md) keeps two local `AnalyticSet univ` helper lemmas so its Radon/Suslin kernel disintegration layer stays independent |
| Polish & standard Borel `ProbabilityMeasure` / `FiniteMeasure`, Giry barycenter, measure-valued disintegration, parametric `EReal` integration | This roadmap (§§1.1–1.3) | Consumes Mathlib weak topology/Lévy–Prokhorov and Tau Ceti Giry–Borel; supplies [OptimalTransport](../OptimalTransport/README.md). `Kernel`-valued Radon, compact-approximable, and proper disintegrations live in [FunctionalMonotoneClassAndRegularDisintegration](../FunctionalMonotoneClassAndRegularDisintegration/README.md) |
| `universallyMeasurableSpace`, Souslin closure, `universalExtension`, s-finite `UMKernel` calculus, UM Ionescu–Tulcea | This roadmap (§§2.1–2.3) | Consumes Tau Ceti `AnalyticSet.nullMeasurableSet` and `MeasurableSet.nullMeasurableSet_image_snd` without duplicating them |
| Descriptive `IsLowerSemianalytic` / `IsUpperSemianalytic`, `partialInf`, measure-set analyticity, s-finite Borel kernel integration | This roadmap (§§3.1–3.3) | Distinct from real-analytic `TauCeti.IsSemianalytic`; shares analytic-set closure with [BorelEquivalenceRelations](../BorelEquivalenceRelations/README.md) |
| Semianalytic `ε`/exact selection & Bellman operator, inf-compact/Carathéodory/Filippov measurable selection, Sainte-Beuve–Aumann–Castaing | This roadmap (§§4.1–4.3) | Consumes Tau Ceti KRN and Jankov–von Neumann; feeds [MarkovDecisionProcesses](../MarkovDecisionProcesses/README.md) and [GeneralTheoryOfProcesses](../GeneralTheoryOfProcesses/README.md) (which owns filtrations, debut, and paving sections) |

## Exact supplier contracts

### From Mathlib

- `Mathlib/MeasureTheory/Measure/{ProbabilityMeasure,FiniteMeasure,DiracProba,FiniteMeasureProd,HasOuterApproxClosed,Portmanteau,Prokhorov,Tight,LevyProkhorovMetric,GiryMonad}.lean`:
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
  `Mathlib/Topology/Metrizable/{CompletelyMetrizable,Urysohn}.lean`,
  `Mathlib/Topology/Compactness/{CompactlyGeneratedSpace,CompactlyCoherentSpace,Lindelof}.lean`,
  `Mathlib/Topology/Maps/Proper/Basic.lean`,
  `Mathlib/MeasureTheory/Constructions/Polish/Basic.lean`: `PolishSpace`,
  `IsCompletelyMetrizableSpace`, `TopologicalSpace.upgradeIsCompletelyMetrizable`,
  `CompactlyGeneratedSpace`, `CompactlyCoherentSpace`, `CompactlyCoherentSpace.isClosed_iff`,
  `isClosedMap_fst_of_compactSpace`, `HereditarilyLindelofSpace`,
  `TopologicalSpace.metrizableSpace_of_t3_secondCountable`, `Metric.infDist`, `StandardBorelSpace`,
  `upgradeStandardBorel`, `eq_borel_upgradeStandardBorel`,
  `PolishSpace.exists_nat_nat_continuous_surjective`, `MeasureTheory.AnalyticSet`,
  `MeasurableSet.analyticSet`, `MeasurableSet.analyticSet_image`, `AnalyticSet.iUnion`,
  `AnalyticSet.iInter`, `AnalyticSet.image_of_continuous`, `AnalyticSet.measurablySeparable`,
  `AnalyticSet.measurableSet_of_compl`, `MeasureTheory.measurableSet_range_of_continuous_injective`.
- `Mathlib/MeasureTheory/Measure/{NullMeasurable,Trim,Typeclasses/SFinite}.lean`,
  `Mathlib/MeasureTheory/Integral/Lebesgue/Add.lean`,
  `Mathlib/MeasureTheory/MeasurableSpace/{Constructions,CountablyGenerated}.lean`,
  `Mathlib/MeasureTheory/Constructions/{Cylinders,ProjectiveFamilyContent}.lean`,
  `Mathlib/MeasureTheory/OuterMeasure/OfAddContent.lean`,
  `Mathlib/Order/Restriction.lean`,
  `Mathlib/Probability/Kernel/{Defs,CondDistrib,MeasurableLIntegral,Composition/Comp,Composition/CompProd,Composition/MeasureCompProd,Disintegration/Basic,Disintegration/StandardBorel,Disintegration/Unique,IonescuTulcea/Maps,IonescuTulcea/PartialTraj,IonescuTulcea/Traj}.lean`:
  `NullMeasurableSpace`, `NullMeasurableSet`, `NullMeasurable.measurable_of_complete`,
  `Measure.completion`, `Measure.IsComplete`, `Measure.trim`, `MeasureTheory.trim_measurableSet_eq`,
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

- `TauCeti/MeasureTheory/Constructions/BorelSpace/Sum.lean`,
  `TauCeti/MeasureTheory/Measure/ProbabilityMeasure/{Convex,Separable,Borel}.lean`,
  `TauCeti/MeasureTheory/Measure/{LevyProkhorovMetric,LowerSemicontinuousLintegral}.lean`:
  `Sum.borelSpace`, `MeasureTheory.ProbabilityMeasure.convexComb`,
  `MeasureTheory.ProbabilityMeasure.instSeparableSpace`,
  `MeasureTheory.ProbabilityMeasure.instSecondCountableTopology`,
  `TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace`,
  `Topology.IsInducing.borelSpace_probabilityMeasure`,
  `MeasureTheory.Measure.levyProkhorovEDist_map_le_of_edist_le`,
  `TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure`.
- `TauCeti/MeasureTheory/Constructions/Polish/{Analytic,Capacitability,Graph}.lean`,
  `TauCeti/MeasureTheory/MeasurableSpace/{Analytic,CountablyGenerated,Projection,Selection,Uniformization}.lean`:
  `MeasureTheory.AnalyticSet.inter`, `MeasureTheory.AnalyticSet.inter_measurableSet`,
  `MeasureTheory.AnalyticSet.inter_preimage`, `MeasureTheory.AnalyticSet.union`,
  `MeasureTheory.AnalyticSet.prod`, `MeasureTheory.AnalyticSet.image_fst`,
  `MeasureTheory.AnalyticSet.image_snd`, `MeasureTheory.AnalyticSet.relPreimage`,
  `TauCeti.IsChoquetCapacity`, `TauCeti.IsChoquetCapacity.measure`,
  `TauCeti.IsChoquetCapacity.analyticSet_eq_biSup_isCompact`,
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
  Academic Press, 1978 (reprinted Athena Scientific, 1996). Ch. 7 (§§7.4–7.7: Defs. 7.12,
  7.18–7.21; Lems. 7.10, 7.21, 7.26–7.28, 7.30; Props. 7.20–7.21, 7.23, 7.26–7.27, 7.29–7.31,
  7.33–7.34, 7.42–7.48, 7.50; Cors. 7.25.1, 7.27.2); Ch. 8 (§8.2).
- **[Bhaskara Rao–Rao]** K. P. S. Bhaskara Rao and B. V. Rao, *Borel Spaces*, Dissertationes
  Mathematicae **190**, Polish Academy of Sciences, 1981. Ch. 2 (§§8–11, Blackwell and strongly
  Blackwell spaces).
- **[Billingsley]** P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999. §2
  (Thm. 2.1), §6 (Thm. 6.8).
- **[Blackwell]** D. Blackwell, *On a class of probability spaces*, Proc. Third Berkeley Symp. Math.
  Statist. Probab., Vol. II, Univ. of California Press, 1956. Thms. 3–5.
- **[Bogachev I]** V. I. Bogachev, *Measure Theory*, Vol. I, Springer, 2007. §1.10 (Thm. 1.10.5).
- **[Bogachev II]** V. I. Bogachev, *Measure Theory*, Vol. II, Springer, 2007. §§6.6–6.7 (Thm.
  6.7.4), §7.1 (Ex. 7.1.3), §8.2 (Thm. 8.2.3), §8.9 (Thms. 8.9.4, 8.9.6).
- **[Brown–Purves]** L. D. Brown and R. Purves, *Measurable selections of extrema*, Ann. Statist.
  **1** (1973), no. 5, 902–912. Thms. 1–2.
- **[Castaing–Valadier]** C. Castaing and M. Valadier, *Convex Analysis and Measurable
  Multifunctions*, Lecture Notes in Mathematics **580**, Springer, 1977. Ch. III (Thms. III.9,
  III.22, III.30, III.38).
- **[Cohn]** D. L. Cohn, *Measure Theory*, 2nd ed., Birkhäuser, 2013. §§8.4–8.6 (Thms. 8.4.1, 8.5.3,
  8.6.7; Prop. 8.4.4; Cor. 8.5.4), §10.4.
- **[D&M A]** C. Dellacherie and P.-A. Meyer, *Probabilities and Potential* (Part A, Chs. I–IV),
  North-Holland, 1978. Ch. III (III.16, III.18–22, III.24–26, III.28, III.33(a), III.60, III.63–69).
- **[FKZ13]** E. A. Feinberg, P. O. Kasyanov, and N. V. Zadoianchuk, *Berge's theorem for noncompact
  image sets*, J. Math. Anal. Appl. **397** (2013), no. 1, 255–259. Thms. 1.2, 3.1, 3.3.
- **[Fremlin]** D. H. Fremlin, *Measure Theory*, Vol. 4: *Topological Measure Spaces*, Torres
  Fremlin, 2003. Ch. 43 (431A, 434D).
- **[Giry]** M. Giry, *A categorical approach to probability theory*, in *Categorical Aspects of
  Topology and Analysis*, Lecture Notes in Mathematics **915**, Springer, 1982.
- **[Kallenberg]** O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021. Ch.
  8 (Thm. 8.5).
- **[Kechris]** A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics
  **156**, Springer, 1995. §14 (Thm. 14.2), §17 (§17.E; Thms. 17.20, 17.23–17.24), §26 (§26.A), §29
  (Thm. 29.26).
- **[Maitra]** A. Maitra, *Coanalytic sets that are not Blackwell spaces*, Fund. Math. **67**
  (1970), 251–254.
- **[Sainte-Beuve]** M.-F. Sainte-Beuve, *On the extension of von Neumann–Aumann's theorem*, J.
  Funct. Anal. **17** (1974), no. 1, 112–129. Thms. 3–4.
