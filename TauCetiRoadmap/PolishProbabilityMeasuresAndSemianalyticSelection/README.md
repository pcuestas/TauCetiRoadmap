# Roadmap: Polish spaces of probability measures, universal measurability, and semianalytic selection

**Summary.** This roadmap develops the Polish and standard Borel geometry of spaces of Borel
probability measures, the calculus of universal measurability and universally measurable
stochastic kernels, descriptive semianalytic optimization and measurable selection, and the
structure theory of Lusin, Suslin, and Blackwell spaces atop Mathlib and Tau Ceti.

On the probability-measure side, the roadmap establishes completeness of the Lévy–Prokhorov metric
on complete separable metric spaces and deduces that the space of Borel probability measures on
any Polish space—compact or non-compact—is Polish under the weak topology, and standard Borel
under the Giry σ-algebra for every standard Borel space with no ambient topology. Weak pushforwards
along topological embeddings are weak embeddings with Gδ ranges, and both convex mixtures and the
barycenter map on laws of probability measures are weakly continuous. Standard Borel structure on
the space of probability measures yields regular conditional probabilities as random probability
measures for finite and σ-finite joint laws, arbitrary sub-σ-algebras, and iterated
disintegrations on spaces of probability measures. Under the extended-real integration convention
in which positive infinity dominates negative infinity, parametric integration against a varying
parameter and probability law is jointly weakly continuous for bounded continuous integrands,
jointly weakly semicontinuous for one-sided bounded semicontinuous integrands, and jointly Giry
measurable for product-measurable integrands.

Above the Borel hierarchy, the roadmap constructs the universal σ-algebra of an arbitrary
measurable space as the intersection of measure completions over all probability measures, proving
equivalence across finite, σ-finite, and s-finite measures, idempotence, inclusion of the analytic
σ-algebra, uniqueness and raw-measure integration agreement for canonical extensions of s-finite
measures, and composition stability of universally measurable maps. Every s-finite universally
measurable kernel lifts uniquely to the universal σ-algebra on its target, and universally
measurable kernels are closed under composition and composition-product with Fubini–Tonelli
integration on the joint product space, yielding the universally measurable Ionescu–Tulcea theorem
together with almost-everywhere Borel realization on standard Borel spaces.

For measurable optimization and descriptive set theory, the roadmap develops lower and upper
semianalytic extended-real functions on Polish spaces, proves their universal measurability and
lattice-algebraic closure, and establishes preservation under partial infima over analytic domains
and integration against Borel stochastic kernels via analyticity of measure superlevel sets.
Combining these preservation theorems with Jankov–von Neumann uniformization and universal
composition stability produces analytically measurable approximately optimal selectors and a
single universally measurable selector that is exact on the universally measurable attainment
locus, including one-step Bellman preservation and policy selection. Under lower semicontinuity
and inf-compactness (including compact action spaces), Kuratowski–Ryll-Nardzewski selection yields
exact Borel minimizers, while upper semicontinuity on open domains yields approximately optimal
Borel selectors. Over arbitrary measurable base spaces with no topology and no reference measure,
the roadmap proves the universal Sainte-Beuve and Aumann selection theorems together with
universal Castaing representations. Finally, it classifies topological Lusin and Suslin spaces,
analytic measurable spaces, Blackwell spaces, and strongly Blackwell spaces, proving Souslin image
preservation, countable atom separation, Blackwell's sub-σ-algebra theorem, Mackey–Blackwell
uniqueness, quotient measurable factorization, the Blackwell and Suslin Borel graph theorems, and
universal selection into analytic measurable targets.

This roadmap supplies Polish and standard Borel spaces of probability measures, continuous
barycenters, and universal selection of transport plans to
[OptimalTransport](../OptimalTransport/README.md); provides the unfiltered descriptive foundation
below the continuous-time filtrations, debut theorems, and single-measure section theorems of
[GeneralTheoryOfProcesses](../GeneralTheoryOfProcesses/README.md); supplies Polish-space
semianalytic Bellman preservation, universally measurable policy selection, and trajectory laws
beyond the countable-state models of
[MarkovDecisionProcesses](../MarkovDecisionProcesses/README.md); and shares analytic-set
infrastructure with [BorelEquivalenceRelations](../BorelEquivalenceRelations/README.md) and
[InvariantDescriptiveSetTheory](../InvariantDescriptiveSetTheory/README.md).

The build is organized in five layers:
1. Polish and standard Borel probability-measure spaces, measure-valued disintegration, and
   parametric extended-real integration.
2. Universal σ-algebra, canonical measure extensions, universally measurable kernels with
   Fubini–Tonelli, and universally measurable Ionescu–Tulcea.
3. Descriptive lower and upper semianalytic functions, partial infima over analytic domains, and
   measure-set analyticity with Borel kernel integration.
4. Semianalytic universally measurable selection, inf-compact and semicontinuous Borel selection,
   and universal Sainte-Beuve and Aumann selection.
5. Topological Lusin and Suslin spaces, analytic measurable spaces, and Blackwell and strongly
   Blackwell spaces with atom determination and Borel graph theorems.

## Conventions

- **Polish and standard Borel spaces.** A *Polish Borel space* is a type `X` carrying
  `[TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]`. A *standard Borel
  space* carries `[MeasurableSpace X] [StandardBorelSpace X]` with no topology assumed; when a
  compatible Polish topology is needed in a proof, `upgradeStandardBorel X` supplies one and
  `eq_borel_upgradeStandardBorel X` identifies its Borel sets with the ambient `MeasurableSpace X`.
- **Spaces of probability measures.** `ProbabilityMeasure X` carries Mathlib's weak convergence
  topology whenever `[TopologicalSpace X] [OpensMeasurableSpace X]` holds, and carries the Giry
  sub-σ-algebra inherited from `Measure.instMeasurableSpace` for every `[MeasurableSpace X]`. On
  Polish Borel spaces, Tau Ceti's `MeasureTheory.ProbabilityMeasure.instSecondCountableTopology`
  and `TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace` identify the Giry σ-algebra with the
  weak Borel σ-algebra.
- **Extended-real arithmetic and integration.** Optimization objectives take values in `EReal`.
  Because Mathlib's `+` on `EReal` satisfies `⊤ + ⊥ = ⊥`, §1.3 defines upper addition
  `erealUpperAdd a b := -((-a) + (-b))` (satisfying `erealUpperAdd ⊤ ⊥ = erealUpperAdd ⊥ ⊤ = ⊤`)
  and the extended integral `erealIntegral μ f` adopting the convention `∞ − ∞ = +∞` whenever
  `∫⁻ y, (f y).toENNReal ∂μ = ∞` (Bertsekas–Shreve, §7.4.4, pp. 146–147). Nonnegative theorems are
  also stated in `ℝ≥0∞` via `MeasureTheory.lintegral`.
- **Universal vs. analytic σ-algebras.** For `(X, m)`,
  `universallyMeasurableSpace m := ⨅ P : @ProbabilityMeasure X m, @NullMeasurableSpace.instMeasurableSpace X m P`.
  On a topological space `X`, `analyticSigmaAlgebra X := MeasurableSpace.generateFrom {s | AnalyticSet s}`.
  Universal measurability does not commute with products:
  `(universallyMeasurableSpace mX).prod (universallyMeasurableSpace mY) ≤ universallyMeasurableSpace (mX.prod mY)`
  is strict on uncountable Polish spaces, so multi-stage kernels in §§2.2–2.3 carry
  `universallyMeasurableSpace` on the joint prefix product.
- **Descriptive semianalyticity vs. real-analytic geometry.** `IsLowerSemianalytic` and
  `IsUpperSemianalytic` are descriptive-set-theoretic notions (analytic sublevel or superlevel
  sets; Bertsekas–Shreve, Def. 7.21) unrelated to Bierstone–Milman real-analytic geometry
  (`TauCeti.IsSemianalytic` in `TauCeti.Geometry.RealAnalytic.Semianalytic.Basic`).
- **Partial infima, total selectors, and namespaces.** `partialInf D f x` takes the value `⊤` when
  the fiber `{y | (x, y) ∈ D}` is empty, and `partialSup D f x` takes `⊥`. Total selectors
  `g : X → Y` assume `[Nonempty Y]`, matching Tau Ceti's
  `AnalyticSet.exists_measurable_uniformization`. All target signatures in `Suggested.lean` reside
  in `TauCetiRoadmap.PolishProbabilityMeasuresAndSemianalyticSelection`.

## Layer 1: Polish and standard Borel spaces of probability measures, measure-valued disintegration, and integration functionals

### 1.1 Completeness of the Lévy–Prokhorov metric and Polish and standard Borel structure of `ProbabilityMeasure`

Building on Mathlib's Lévy–Prokhorov metrization and Prokhorov compactness and Tau Ceti's second
countability, weak-Borel identification, and convex-combination API on `ProbabilityMeasure X`, this
section proves completeness of the Lévy–Prokhorov metric, upgrades `ProbabilityMeasure X` to a
Polish and standard Borel space, and proves weak continuity of convex mixtures and barycenters.

**Definitions.**

- `barycenter (M : ProbabilityMeasure (ProbabilityMeasure X)) : ProbabilityMeasure X`: the Giry
  monad multiplication `(M : Measure (ProbabilityMeasure X)).bind Subtype.val`.

**Targets.**

1. **Weak embeddings and `Gδ` concentration** (Bertsekas–Shreve, Lem. 7.21, p. 129, and
   Props. 7.20, 7.23, pp. 127–131; Kechris, Thms. 17.20 and 17.23, pp. 110–111):
   - pushing forward along a topological embedding between separable metrizable Borel spaces is a
     topological embedding `ProbabilityMeasure X → ProbabilityMeasure Y`
     (`isEmbedding_probabilityMeasure_map`);
   - for any `Gδ` subset `s` of a metrizable Borel space `Y`, `{P | (P : Measure Y) s = 1}` is `Gδ`
     in `ProbabilityMeasure Y` (`isGδ_setOf_probabilityMeasure_apply_eq_one_of_isGδ`);
   - between Polish Borel spaces, `P ↦ P.map e` is an embedding whose range equals
     `{Q | (Q : Measure Y) (Set.range e) = 1}` and is `Gδ`
     (`isEmbedding_and_isGδ_range_map_probabilityMeasure`).
2. **Completeness of the Lévy–Prokhorov metric** (Bertsekas–Shreve, Prop. 7.20, p. 127;
   Billingsley, Thm. 6.8, p. 73): on any complete separable metric Borel space `X`,
   `LevyProkhorov (ProbabilityMeasure X)` and `LevyProkhorov (FiniteMeasure X)` are complete
   (`completeSpace_levyProkhorov_probabilityMeasure`,
   `instCompleteSpaceLevyProkhorovProbabilityMeasure`, `completeSpace_levyProkhorov_finiteMeasure`,
   `instCompleteSpaceLevyProkhorovFiniteMeasure`).
3. **Polish and standard Borel structure of `ProbabilityMeasure X`** (Bertsekas–Shreve, Prop. 7.23,
   p. 131; Cohn, §8.4; Kechris, Thm. 17.23, p. 111):
   - for any Polish Borel space `X`, `ProbabilityMeasure X` is completely metrizable
     (`isCompletelyMetrizableSpace_probabilityMeasure`) and Polish
     (`polishSpace_probabilityMeasure`, `instPolishSpaceProbabilityMeasure`);
   - for any standard Borel space `X`, `ProbabilityMeasure X` with its Giry σ-algebra is
     `StandardBorelSpace` (`standardBorelSpace_probabilityMeasure`,
     `instStandardBorelSpaceProbabilityMeasure`).
4. **Weak continuity of convex mixtures and barycenters**:
   - Tau Ceti's `ProbabilityMeasure.convexComb` is jointly continuous on
     `I × ProbabilityMeasure X × ProbabilityMeasure X` for any `[OpensMeasurableSpace X]`
     (`continuous_convexComb`);
   - on any Polish Borel space `X`, `barycenter` is weakly continuous (`continuous_barycenter`),
     satisfies `barycenter (diracProba P) = P`, and integrates bounded continuous functions by
     `∫ x, f x ∂(barycenter M) = ∫ P, (∫ x, f x ∂P) ∂M`.

**Proof route.**

- For `isEmbedding_probabilityMeasure_map`, continuity is `ProbabilityMeasure.continuous_map`, and
  the reverse convergence follows from portmanteau (`ProbabilityMeasure.limsup_measure_closed_le_of_tendsto`)
  by expressing closed `C ⊆ X` as `f ⁻¹' F` for closed `F ⊆ Y`. For `s = ⋂ n, U n` open,
  `(P : Measure Y) s = 1` iff `∀ n k, 1 - (k + 1 : ℝ≥0∞)⁻¹ < P (U n)`, a countable intersection of
  weak open sets by `ProbabilityMeasure.le_liminf_measure_open_of_tendsto`.
- For `completeSpace_levyProkhorov_probabilityMeasure`, given a Cauchy sequence `(P_n)` and
  `ε, δ > 0`, pick `N` with `d_LP(P_n, P_m) < min (ε / 2) (δ / 2)` for `n, m ≥ N`. Each `P_k`
  (`k ≤ N`) is tight on complete separable `X` (`isTightMeasureSet_singleton`), giving finitely
  many `δ / 2`-balls carrying mass `> 1 - ε / 2` for `k ≤ N`, hence concentric `δ`-balls carrying
  mass `> 1 - ε` for all `n`. Intersecting closures along `δ_m = 2⁻ᵐ`, `ε_m = ε · 2⁻⁽ᵐ⁺¹⁾` yields
  a closed totally bounded (hence compact) set of mass `≥ 1 - ε` uniformly in `n`; Prokhorov
  compactness (`isCompact_closure_of_isTightMeasureSet`) and
  `LevyProkhorov.probabilityMeasureHomeomorph` extract a Lévy–Prokhorov convergent subsequence.
  `FiniteMeasure X` follows from total-mass convergence and normalization.
- `polishSpace_probabilityMeasure` upgrades `X` via `TopologicalSpace.upgradeIsCompletelyMetrizable`,
  transports completeness along `LevyProkhorov.probabilityMeasureHomeomorph` to obtain
  `isCompletelyMetrizableSpace_probabilityMeasure`, and combines it with Tau Ceti's
  `instSecondCountableTopology`. `standardBorelSpace_probabilityMeasure` equips `X` with
  `upgradeStandardBorel X` and applies `instPolishSpaceProbabilityMeasure` and Tau Ceti's
  `ProbabilityMeasure.borelSpace`.
- `continuous_convexComb` and `continuous_barycenter` follow by testing weak convergence against
  bounded continuous functions (`ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`).

*Needs:* Mathlib `LevyProkhorov.probabilityMeasureHomeomorph`,
`LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure`,
`isCompact_closure_of_isTightMeasureSet`, `isTightMeasureSet_singleton`,
`TopologicalSpace.upgradeIsCompletelyMetrizable`, `upgradeStandardBorel`,
`ProbabilityMeasure.continuous_map`, `ProbabilityMeasure.limsup_measure_closed_le_of_tendsto`,
`ProbabilityMeasure.le_liminf_measure_open_of_tendsto`,
`ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`, `isProbabilityMeasure_bind`; Tau Ceti
`MeasureTheory.ProbabilityMeasure.convexComb`,
`MeasureTheory.ProbabilityMeasure.instSecondCountableTopology`,
`TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace`,
`MeasureTheory.Measure.levyProkhorovEDist_map_le_of_edist_le`.

**Checks.**

- When `X` is empty, `ProbabilityMeasure X` is empty, hence vacuously Polish and standard Borel.
- On non-compact Polish `X = ℝ`, the sequence `diracProba n` has pairwise Lévy–Prokhorov distance
  `1`, confirming `ProbabilityMeasure ℝ` is complete and non-compact.
- Metric completeness of `X` is necessary in `completeSpace_levyProkhorov_probabilityMeasure`:
  on incomplete `X = (0, 1] ⊆ ℝ`, `diracProba (1 / (n + 1))` is Lévy–Prokhorov Cauchy with no limit
  in `ProbabilityMeasure (0, 1]`, even though `(0, 1]` is topologically Polish.
- For `t ∈ I`, `barycenter (convexComb t (diracProba P) (diracProba Q)) = convexComb t P Q`.

### 1.2 Measure-valued Markov kernels and regular conditional probability distributions

Using `StandardBorelSpace (ProbabilityMeasure Ω)` (§1.1), this section packages Markov kernels and
regular conditional distributions as measurable `ProbabilityMeasure`-valued maps for finite and
σ-finite joint laws, sub-σ-algebras, and iterated disintegrations.

**Definitions.**

- `ofProbabilityMeasure p hp : Kernel α Ω`: unbundles a Giry-measurable `p : α → ProbabilityMeasure Ω`
  into a Markov kernel (`isMarkovKernel_ofProbabilityMeasure`, `ofProbabilityMeasure_apply`).
- `markovKernelEquivMeasurableProbabilityMeasure α Ω`: canonical equivalence
  `{κ : Kernel α Ω // IsMarkovKernel κ} ≃ {p : α → ProbabilityMeasure Ω // Measurable p}` pairing
  `ofProbabilityMeasure` with Tau Ceti's `ProbabilityTheory.Kernel.probabilityMeasure`.
- `condProbabilityMeasure ρ : β → ProbabilityMeasure Ω`: bundled regular conditional law
  `ρ.condKernel.probabilityMeasure` for finite `ρ : Measure (β × Ω)` with nonempty standard Borel
  `Ω`.
- `condDistribProbabilityMeasure Y X μ : β → ProbabilityMeasure Ω`: bundled regular conditional
  distribution `(condDistrib Y X μ).probabilityMeasure`.

**Targets.**

1. **Measurability and finite disintegration** (Bertsekas–Shreve, Prop. 7.27 and Cor. 7.27.2,
   pp. 139–142; Cohn, §10.4):
   - `condProbabilityMeasure ρ` and `condDistribProbabilityMeasure Y X μ` are Giry measurable
     (`measurable_condProbabilityMeasure`, `measurable_condDistribProbabilityMeasure`);
   - for arbitrary measurable `β` (with no countable-generation hypothesis on `β`) and nonempty
     standard Borel `Ω`, `condProbabilityMeasure ρ` is characterized by measurability, the
     disintegration identity, and `ρ.fst`-a.e. uniqueness (`condProbabilityMeasure_spec`,
     `ae_eq_condProbabilityMeasure_of_compProd`).
2. **σ-finite measure-valued disintegration** (`exists_condProbabilityMeasure_of_sigmaFinite`): for
   any `ρ : Measure (β × Ω)` with `[SigmaFinite ρ.fst]` and nonempty standard Borel `Ω`, establish
   existence and `ρ.fst`-a.e. uniqueness of a measurable `Q : β → ProbabilityMeasure Ω`
   disintegrating `ρ`.
3. **Regular conditional probability given a sub-σ-algebra** (Cohn, §10.4; Kallenberg, Thm. 8.5):
   on a nonempty standard Borel probability space `(Ω, m₀, P)` and any sub-σ-algebra `m ≤ m₀`,
   establish existence and `P`-a.e. uniqueness of an `m`-measurable `Q : Ω → ProbabilityMeasure Ω`
   disintegrating `P` on `m × m₀` and representing conditional expectation
   `P[f | m] =ᵐ[P] fun ω ↦ ∫ y, f y ∂(Q ω : Measure Ω)` for every `Integrable f P`
   (`exists_regularCondProb_subSigmaAlgebra`).
4. **Iterated measure-valued disintegration** (`exists_disintegration_probabilityMeasure`,
   `compProd_fst_condProbabilityMeasure_probabilityMeasure`): consuming
   `instStandardBorelSpaceProbabilityMeasure` (§1.1), every joint measure `ρ` on
   `β × ProbabilityMeasure Ω` with `[SigmaFinite ρ.fst]` (and every finite `Ξ`) disintegrates into
   a measurable `ProbabilityMeasure (ProbabilityMeasure Ω)`-valued random variable.

**Proof route.**

- `markovKernelEquivMeasurableProbabilityMeasure` closes both round-trips via Tau Ceti's
  `Kernel.probabilityMeasure_toMeasure` and `ProbabilityMeasure.toMeasure_injective`.
- `condProbabilityMeasure_spec` and `ae_eq_condProbabilityMeasure_of_compProd` reduce via
  `ProbabilityMeasure.toMeasure_injective` to Mathlib's `Measure.disintegrate` (supplied by
  `Measure.condKernel.instIsCondKernel`) and `ProbabilityTheory.eq_condKernel_of_measure_eq_compProd`
  (which requires no `[CountablyGenerated β]`); `exists_condProbabilityMeasure_of_sigmaFinite` wraps
  Tau Ceti's `Measure.sigmaFiniteCondKernel.probabilityMeasure`.
- `exists_regularCondProb_subSigmaAlgebra` applies `condProbabilityMeasure_spec` to the diagonal
  law `P.map (fun ω ↦ (ω, ω))` from `(Ω, m₀)` into `(Ω, m) × (Ω, m₀)` (measurable by `hm : m ≤ m₀`,
  with first marginal `P.trim hm`) and verifies the conditional expectation identity by
  `ae_eq_condExp_of_forall_setIntegral_eq`.
- `exists_disintegration_probabilityMeasure` and
  `compProd_fst_condProbabilityMeasure_probabilityMeasure` apply targets 1–2 to second factor
  `ProbabilityMeasure Ω`, supplying `Nonempty (ProbabilityMeasure Ω)` via `Measure.dirac`.

*Needs:* §1.1; Mathlib `Measure.condKernel`, `Measure.condKernel.instIsCondKernel`,
`Measure.disintegrate`, `ProbabilityTheory.condDistrib`,
`ProbabilityTheory.eq_condKernel_of_measure_eq_compProd`,
`ae_eq_condExp_of_forall_setIntegral_eq`; Tau Ceti `ProbabilityTheory.Kernel.probabilityMeasure`,
`ProbabilityTheory.Kernel.probabilityMeasure_toMeasure`,
`ProbabilityTheory.Kernel.measurable_probabilityMeasure`,
`MeasureTheory.Measure.sigmaFiniteCondKernel`.

**Checks.**

- For a product measure `μ.prod P` with `P : ProbabilityMeasure Ω`, `condProbabilityMeasure` is
  `μ`-a.e. constant equal to `P`.
- For `m = ⊥`, `exists_regularCondProb_subSigmaAlgebra` yields `Q ω = P` `P`-a.e.; for `m = m₀`,
  it yields `Q ω = diracProba ω` `P`-a.e.
- `[Nonempty Ω]` cannot be dropped: when `Ω` is empty, `ProbabilityMeasure Ω` is empty and no
  Markov disintegration exists on nonempty `β`.

### 1.3 Extended `EReal` integration and parametric measurability and semicontinuity

Tau Ceti's `TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure` gives weak lower
semicontinuity of `P ↦ ∫⁻ y, f y ∂P` for a single variable. This section defines `erealUpperAdd`
and `erealIntegral` (`∞ − ∞ = +∞`) and establishes joint measurability, semicontinuity, and
continuity of parametric integration on `X × ProbabilityMeasure Y`.

**Definitions.**

- `erealUpperAdd (a b : EReal) : EReal := -((-a) + (-b))`: upper addition on `EReal`, agreeing with
  `a + b` except `erealUpperAdd ⊤ ⊥ = erealUpperAdd ⊥ ⊤ = ⊤` (Bertsekas–Shreve, §7.4.4 and §7.7).
- `erealIntegral μ f : EReal`: extended integral returning `⊤` if `∫⁻ y, (f y).toENNReal ∂μ = ∞`
  and `((∫⁻ y, (f y).toENNReal ∂μ : ℝ≥0∞) : EReal) - ((∫⁻ y, (-f y).toENNReal ∂μ : ℝ≥0∞) : EReal)`
  otherwise (Bertsekas–Shreve, §7.4.4, pp. 146–147).

**Targets.**

1. **Algebraic and Bochner consistency** (`erealIntegral_eq_erealUpperAdd`,
   `erealIntegral_coe_eq_integral`, `erealIntegral_upperAdd`): `erealIntegral μ f` equals
   `erealUpperAdd (∫⁻ f⁺ ∂μ) (-∫⁻ f⁻ ∂μ)`; on `Integrable f μ` it agrees with the Bochner integral;
   and for `AEMeasurable` functions `f, g : Y → EReal` whose negative parts both have finite
   integral or whose positive parts both have finite integral,
   `erealIntegral μ (fun y ↦ erealUpperAdd (f y) (g y)) = erealUpperAdd (erealIntegral μ f) (erealIntegral μ g)`.
2. **Joint Giry measurability** (Bertsekas–Shreve, Props. 7.29 and 7.31, pp. 144–148): for
   arbitrary measurable spaces `X, Y`, `(x, P) ↦ ∫⁻ y, f (x, y) ∂P` and
   `(x, P) ↦ erealIntegral P (f (x, ·))` are jointly measurable on `X × ProbabilityMeasure Y` for
   measurable `f` (`measurable_lintegral_probabilityMeasure_prod`,
   `measurable_erealIntegral_probabilityMeasure_prod`), and `x ↦ erealIntegral (κ x) (f (x, ·))`
   is measurable for any Markov kernel `κ` (`measurable_kernel_erealIntegral`).
3. **Parametric semicontinuity and continuity** (Bertsekas–Shreve, Prop. 7.30(b), p. 145, and
   Prop. 7.31, p. 148): on separable pseudometrizable Borel spaces `X, Y`,
   - `(x, P) ↦ ∫⁻ y, f (x, y) ∂P` is jointly lower semicontinuous for lower semicontinuous
     `f : X × Y → ℝ≥0∞` (`lowerSemicontinuous_lintegral_probabilityMeasure_prod`);
   - `(x, P) ↦ erealIntegral P (f (x, ·))` is jointly lower semicontinuous for lower semicontinuous
     `f : X × Y → EReal` bounded below by a real constant
     (`lowerSemicontinuous_erealIntegral_probabilityMeasure_prod_of_bddBelow`) and jointly upper
     semicontinuous for upper semicontinuous `f` bounded above
     (`upperSemicontinuous_erealIntegral_probabilityMeasure_prod_of_bddAbove`);
   - `(x, P) ↦ ∫ y, f (x, y) ∂P` is jointly continuous for bounded continuous `f : X × Y → ℝ`
     (`continuous_integral_probabilityMeasure_prod_of_bdd`).

**Proof route.**

- `erealIntegral_eq_erealUpperAdd` case-splits on finiteness of `∫⁻ f⁺` and `∫⁻ f⁻`;
  `erealIntegral_coe_eq_integral` uses `integral_eq_lintegral_pos_part_sub_lintegral_neg_part`;
  `erealIntegral_upperAdd` uses `AEMeasurable` pointwise decomposition of positive and negative
  parts and `lintegral_add_left'`.
- `measurable_lintegral_probabilityMeasure_prod` applies `Measurable.lintegral_kernel_prod_right`
  to `(TauCeti.Probability.samplingKernel Y).prodMkLeft X`; `measurable_erealIntegral_probabilityMeasure_prod`
  and `measurable_kernel_erealIntegral` split `f` into `(f ·).toENNReal` and `(-f ·).toENNReal`.
- For parametric semicontinuity and continuity, `(x, P) ↦ (diracProba x).prod P` is continuous from
  `X × ProbabilityMeasure Y` to `ProbabilityMeasure (X × Y)` by `continuous_diracProba` and
  `ProbabilityMeasure.continuous_prod` and satisfies
  `∫⁻ z, f z ∂((diracProba x).prod P) = ∫⁻ y, f (x, y) ∂P`. Composing with Tau Ceti's
  `TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure` proves
  `lowerSemicontinuous_lintegral_probabilityMeasure_prod` (shifting by `c` yields the bounded-below
  `EReal` form and negating yields the bounded-above upper semicontinuous dual), and composing with
  `ProbabilityMeasure.continuous_integral_boundedContinuousFunction` yields
  `continuous_integral_probabilityMeasure_prod_of_bdd`.

*Needs:* §1.1; Mathlib `Measurable.lintegral_kernel_prod_right`, `continuous_diracProba`,
`ProbabilityMeasure.continuous_prod`,
`ProbabilityMeasure.continuous_integral_boundedContinuousFunction`,
`integral_eq_lintegral_pos_part_sub_lintegral_neg_part`; Tau Ceti
`TauCeti.Probability.samplingKernel`, `TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure`.

**Checks.**

- On a probability space where `f` equals `⊤` on one half and `⊥` on the other,
  `erealIntegral μ f = ⊤`, rather than `⊥` under Mathlib's `⊤ + ⊥ = ⊥`.
- On `[0, ∞)` with Lebesgue measure, `f x = (x : EReal)` and `g x = (-x : EReal)` satisfy
  `erealUpperAdd (f x) (g x) = 0` with integral `0`, whereas `erealUpperAdd ⊤ ⊥ = ⊤ ≠ 0`, showing
  the finiteness side condition in `erealIntegral_upperAdd` is necessary.
- Boundedness below is required in
  `lowerSemicontinuous_erealIntegral_probabilityMeasure_prod_of_bddBelow`: for `f(x, y) = -y²` and
  `P_n = (1 - 1 / n) δ_0 + (1 / n) δ_n → δ_0`, `erealIntegral P_n f = -n → -∞ < 0 = erealIntegral δ_0 f`.

## Layer 2: The universal σ-algebra and universally measurable stochastic kernels

### 2.1 The universal σ-algebra, composition stability, and canonical measure extension

Because measurability for `analyticSigmaAlgebra` is not closed under composition, dynamic
programming and universal selection pass to `universallyMeasurableSpace m`, which contains all
analytic sets, extends every s-finite measure uniquely, and is stable under composition.

**Definitions.**

- `universallyMeasurableSpace m : MeasurableSpace X`:
  `⨅ P : @ProbabilityMeasure X m, @NullMeasurableSpace.instMeasurableSpace X m P`
  (Bertsekas–Shreve, Def. 7.18, p. 164; Cohn, §8.4).
- `UniversallyMeasurableSet s` and `UniversallyMeasurable f`: measurability of `s` in
  `universallyMeasurableSpace m` and of `f : X → Y` from `universallyMeasurableSpace mX` to `mY`.
- `analyticSigmaAlgebra X : MeasurableSpace X`: `MeasurableSpace.generateFrom {s : Set X | AnalyticSet s}`.
- `universalExtension μ`: canonical extension of an s-finite measure `μ` on `(X, m)` to
  `universallyMeasurableSpace m` by trimming `μ.completion` along
  `universallyMeasurableSpace_le_nullMeasurableSpace μ`.

**Targets.**

1. **Measure-class invariance** (Cohn, §8.4): `m ≤ universallyMeasurableSpace m`
   (`le_universallyMeasurableSpace`), `universallyMeasurableSpace m ≤ NullMeasurableSpace μ` for
   every s-finite `μ` (`universallyMeasurableSpace_le_nullMeasurableSpace`), and
   `UniversallyMeasurableSet s` is equivalent to `NullMeasurableSet s μ` across all probability
   measures, all finite measures, all σ-finite measures, and all s-finite measures
   (`universallyMeasurableSet_iff_forall_probabilityMeasure`,
   `universallyMeasurableSet_iff_forall_isFiniteMeasure`,
   `universallyMeasurableSet_iff_forall_sigmaFinite`,
   `universallyMeasurableSet_iff_forall_sFinite`).
2. **Canonical unique extension and raw-measure integration bridge** (Bertsekas–Shreve, Lem. 7.26,
   p. 165):
   - `universalExtension μ` agrees with `μ` on every universally measurable set
     (`universalExtension_apply`), preserves probability, finite, and s-finite measures
     (`instIsProbabilityMeasure_universalExtension`, `instIsFiniteMeasure_universalExtension`,
     `sFinite_universalExtension`), and is the unique measure on `universallyMeasurableSpace m`
     whose trim to `m` equals an s-finite `μ` (`eq_universalExtension_of_trim_eq`);
   - for any s-finite `μ` and `UniversallyMeasurable` `f : X → ℝ≥0∞` (resp. `EReal`), `lintegral`
     and `erealIntegral` against `universalExtension μ` equal `lintegral` and `erealIntegral`
     against the raw `m`-measure `μ` (`lintegral_universalExtension`,
     `erealIntegral_universalExtension`).
3. **Idempotence, analytic inclusion, and projection** (Bertsekas–Shreve, Lem. 7.27 and Prop. 7.42,
   pp. 165–166; Cohn, Thm. 8.4.1 and Prop. 8.4.4):
   - `universallyMeasurableSpace (universallyMeasurableSpace m) = universallyMeasurableSpace m`
     (`universallyMeasurableSpace_idem`);
   - on Polish Borel `X`, `mX ≤ analyticSigmaAlgebra X` (`borel_le_analyticSigmaAlgebra`); on any
     Hausdorff `[OpensMeasurableSpace X]`, `analyticSigmaAlgebra X ≤ universallyMeasurableSpace mX`
     (`analyticSigmaAlgebra_le_universallyMeasurableSpace`, `AnalyticSet.universallyMeasurableSet`);
   - for standard Borel `X` and arbitrary measurable `Ω`, `Prod.snd '' s` is universally measurable
     for every measurable `s ⊆ X × Ω` (`isUniversallyMeasurableSet_image_snd`).
4. **Composition stability and products** (Bertsekas–Shreve, Prop. 7.44, p. 166; Cohn, §8.4):
   `UniversallyMeasurable f` holds iff `f` is measurable from `universallyMeasurableSpace mX` to
   `universallyMeasurableSpace mY`
   (`universallyMeasurable_iff_measurable_universallyMeasurableSpace`), whence universally
   measurable maps are closed under composition (`UniversallyMeasurable.comp`), and
   `(universallyMeasurableSpace mX).prod (universallyMeasurableSpace mY) ≤ universallyMeasurableSpace (mX.prod mY)`
   (`prod_universallyMeasurableSpace_le`).

**Proof route.**

- `universallyMeasurableSpace_le_nullMeasurableSpace` dominates s-finite `μ` by a finite measure
  via `exists_isFiniteMeasure_absolutelyContinuous` and normalizes to a probability measure `P`.
- For `eq_universalExtension_of_trim_eq` on s-finite `μ` and `s ∈ universallyMeasurableSpace m`,
  pick `m`-measurable `E₁ ⊆ s ⊆ E₂` with `μ (E₂ \ E₁) = 0`; any measure `ν` trimming to `μ`
  satisfies `ν (E₂ \ E₁) = 0`, hence `ν (s \ E₁) = 0`, so `ν s = ν E₁ + ν (s \ E₁) = μ E₁ = μ s`,
  avoiding `∞ − ∞` even when `μ E₁ = ∞`.
- For `lintegral_universalExtension` and `erealIntegral_universalExtension`, `UniversallyMeasurable f`
  implies `NullMeasurable f μ`, hence `AEMeasurable f μ`; replacing `f` by a `μ`-a.e. equal
  `m`-measurable `g` and applying `MeasureTheory.lintegral_trim` identifies integrals against
  `universalExtension μ` with those against raw `μ`.
- `universallyMeasurable_iff_measurable_universallyMeasurableSpace` pushes `universalExtension P`
  forward along `f` to a probability measure `Q` on `(Y, mY)` and pulls back `mY`-measurable
  envelopes `A ⊆ t ⊆ B` with `Q (B \ A) = 0`. `analyticSigmaAlgebra_le_universallyMeasurableSpace`
  consumes Tau Ceti's `AnalyticSet.nullMeasurableSet`, and `isUniversallyMeasurableSet_image_snd`
  consumes `MeasurableSet.nullMeasurableSet_image_snd`.

*Needs:* Mathlib `NullMeasurableSpace`, `NullMeasurableSet`, `Measure.completion`, `Measure.trim`,
`MeasureTheory.trim_measurableSet_eq`, `MeasureTheory.lintegral_trim`,
`exists_isFiniteMeasure_absolutelyContinuous`, `MeasurableSet.analyticSet`; Tau Ceti
`MeasureTheory.AnalyticSet.nullMeasurableSet`, `MeasurableSet.nullMeasurableSet_image_snd`.

**Checks.**

- On a countable discrete space or an empty type `X`, `universallyMeasurableSpace m = m`.
- Composing two `analyticSigmaAlgebra`-measurable maps can produce preimages in `Σ¹₂ \ σ(Σ¹₁)`,
  whereas `UniversallyMeasurable.comp` closes `𝒰` under arbitrary composition (Kechris, Ex. 37.3).
- For a non-Lebesgue-measurable `V ⊆ [0, 1]`, the diagonal subset `{(x, x) | x ∈ V} ⊆ ℝ × ℝ` has
  `volume.prod volume` measure `0` (hence is `(volume.prod volume)`-null-measurable) yet fails
  null-measurability under `(volume.restrict (Icc 0 1)).map (fun x ↦ (x, x))`, separating
  single-measure null-measurability from `UniversallyMeasurableSet`.

### 2.2 Universally measurable stochastic kernels, composition, and Fubini–Tonelli

Stochastic control policies obtained by measurable selection are universally measurable kernels
rather than Borel kernels, and multi-stage policies depend on the full universal σ-algebra of the
history product rather than a product of factorwise universal σ-algebras.

**Definitions.**

- `UMKernel X Y`: abbreviation for `@Kernel X Y (universallyMeasurableSpace mX) mY`
  (Bertsekas–Shreve, Def. 7.19, p. 166), with fiber evaluation `UMKernel.eval κ x : Measure Y`.
- `UMKernel.universalLift κ`: canonical lift of s-finite `κ : UMKernel X Y` to
  `@Kernel X Y (universallyMeasurableSpace mX) (universallyMeasurableSpace mY)`
  (`UMKernel.instIsMarkovKernelUniversalLift`, `UMKernel.instIsFiniteKernelUniversalLift`,
  `UMKernel.instIsSFiniteKernelUniversalLift`).
- `UMKernel.umComp η κ : UMKernel X Z`: composition of s-finite universally measurable kernels via
  `UMKernel.universalLift` and `Kernel.comp` (`UMKernel.instIsSFiniteKernelUmComp`,
  `UMKernel.instIsMarkovKernelUmComp`).
- `umCompProdMeasure κ η x : Measure (Y × Z)` and `UMKernel.umCompProd κ η : UMKernel X (Y × Z)`:
  fiberwise binding of `universalExtension (UMKernel.eval κ x)` with
  `y ↦ (UMKernel.eval η (x, y)).map (Prod.mk y)` (`UMKernel.instIsMarkovKernelUmCompProd`).
- `universalCompProd μ κ`: composition-product measure on `universallyMeasurableSpace (mX.prod mY)`
  for finite `μ` and finite `κ : UMKernel X Y`.

**Targets.**

1. **Universal kernel lift and composition** (Bertsekas–Shreve, Lem. 7.28 and Prop. 7.45,
   pp. 167–168):
   - every fiber of an s-finite `UMKernel` is s-finite (`UMKernel.sFinite_eval`), fiberwise
     universal extension is universally measurable (`measurable_universalExtension_umKernel`), and
     `UMKernel.universalLift` preserves s-finiteness (`UMKernel.isSFiniteKernel_universalLift`);
   - `UMKernel.umComp` evaluates by `∫⁻ y, UMKernel.eval η y s ∂universalExtension (UMKernel.eval κ x)`
     (`UMKernel.umComp_apply`) and is associative (`UMKernel.umComp_assoc`).
2. **Kernel composition-product and Fubini–Tonelli** (Bertsekas–Shreve, Prop. 7.45, pp. 167–168):
   - `umCompProdMeasure κ η` is universally measurable (`measurable_umCompProdMeasure`) and
     `UMKernel.umCompProd` preserves Markov kernels (`isMarkovKernel_umCompProd`);
   - for Markov `κ : UMKernel X Y`, `η : UMKernel (X × Y) Z`, and universally measurable
     `f : X × Y × Z → ℝ≥0∞`, integrating `f` against `universalExtension ((UMKernel.umCompProd κ η) x)`
     is universally measurable in `x` and equals the iterated universal integral
     (`universallyMeasurable_and_lintegral_umCompProd`).
3. **Measure-level universally measurable Tonelli and `EReal` Fubini** (Bertsekas–Shreve,
   Prop. 7.45, pp. 167–168): for finite `μ` and finite `κ : UMKernel X Y`,
   - every `universallyMeasurableSpace (mX.prod mY)`-measurable `f : X × Y → ℝ≥0∞` satisfies
     Tonelli's theorem (`lintegral_universalCompProd`);
   - every `universallyMeasurableSpace (mX.prod mY)`-measurable `f : X × Y → EReal` with finite
     positive-part or negative-part `universalCompProd μ κ` integral satisfies Fubini's theorem for
     `erealIntegral` (`erealIntegral_universalCompProd`).

**Proof route.**

- For `measurable_universalExtension_umKernel`, decompose s-finite `κ` by `Kernel.seq κ` into finite
  kernels; for finite `κ`, `P : ProbabilityMeasure X`, and `B ∈ universallyMeasurableSpace mY`,
  form the mixture `ν = (universalExtension P).bind κ` on `(Y, mY)` and sandwich `E₁ ⊆ B ⊆ E₂` in
  `mY` with `ν (E₂ \ E₁) = 0`, forcing `universalExtension (κ x) B = κ x E₁` for `P`-a.e. `x`.
- `UMKernel.isSFiniteKernel_universalLift` sums `UMKernel.universalLift (Kernel.seq κ n)` using
  uniqueness of `universalExtension` (§2.1); `UMKernel.umComp_apply` and `UMKernel.umComp_assoc`
  follow from `Kernel.comp_apply` and `Kernel.comp_assoc`.
- For `measurable_umCompProdMeasure`, π-λ induction on `mY.prod mZ` reduces to rectangles `A ×ˢ B`
  where `umCompProdMeasure κ η x (A ×ˢ B) = ∫⁻ y in A, η (x, y) B ∂universalExtension (κ x)`;
  for each `P : ProbabilityMeasure X`, sandwiching `(x, y) ↦ η (x, y) B` between
  `(mX.prod mY)`-measurable envelopes agreeing a.e. under `universalCompProd P κ` yields
  `P`-null-measurability. The same sandwiching on `E ∈ universallyMeasurableSpace (mX.prod mY)`
  proves `lintegral_universalCompProd`, `universallyMeasurable_and_lintegral_umCompProd`, and
  (splitting positive and negative parts) `erealIntegral_universalCompProd`.

*Needs:* §1.3, §2.1; Mathlib `ProbabilityTheory.Kernel`, `ProbabilityTheory.Kernel.comp`,
`ProbabilityTheory.Kernel.seq`, `ProbabilityTheory.IsSFiniteKernel.sfinite`,
`MeasureTheory.Measure.compProd`, `MeasureTheory.Measure.bind_apply`,
`MeasureTheory.Measure.lintegral_compProd`.

**Checks.**

- When `κ` and `η` are Borel Markov kernels, `UMKernel.umComp` and `UMKernel.umCompProd` agree with
  Mathlib's `Kernel.comp` and `Kernel.compProd`.
- The finiteness side condition `hfin` in `erealIntegral_universalCompProd` is necessary: take
  `X = Y = ℝ`, `μ` a symmetric Cauchy law on `ℝ` (`∫ |x| dμ = ∞`), `κ x = (1 / 2) δ_1 + (1 / 2) δ_{-1}`,
  and `f(x, y) = y · |x|`. Then `∫⁻ f⁺ = ∫⁻ f⁻ = ∞` so the joint `erealIntegral` is `⊤`, whereas
  every vertical fiber integral is `(|x| - |x|) / 2 = 0`, giving iterated integral `0 ≠ ⊤`.

### 2.3 The universally measurable Ionescu–Tulcea theorem

To integrate a sequence of universally measurable history-dependent policies over an infinite
horizon, one must iterate universally measurable kernels whose domains carry the full universal
σ-algebra of each finite prefix product.

**Definitions.**

- `umStepMeasure κ k` and `umStepKernel κ k`: one-step prefix extension sending
  `x : Π i : Finset.Iic k, X i` to
  `(UMKernel.eval (κ k) x).map (fun y ↦ IicProdIoc k (k + 1) (x, MeasurableEquiv.piSingleton k y))`.
- `umPartialTraj κ a b`: finite-horizon iterated universally measurable Markov kernel built via
  `UMKernel.umComp` and `umStepKernel`.
- `umTrajContent κ x₀`, `umTrajFun κ a`, and `umTraj κ a`: the projective cylinder content on
  `measurableCylinders X`, its Carathéodory extension, and the resulting infinite-horizon trajectory
  kernel (`instIsMarkovKernelUmTraj`).
- `umTrajMeasure μ₀ κ`: trajectory law on `Π n, X n` binding `universalExtension (μ₀ : Measure (X 0))`
  with `umTraj κ 0`.

**Targets.**

1. **One-step and projective cylinder extension** (Bertsekas–Shreve, Prop. 7.46, pp. 168–169):
   `umStepMeasure κ k` is universally measurable (`measurable_umStepMeasure`), `umStepKernel κ k`
   is Markov (`isMarkovKernel_umStepKernel`), `umPartialTraj κ a b x₀` forms a projective family
   (`isProjectiveMeasureFamily_umPartialTraj`), `umTrajContent κ x₀` is σ-subadditive
   (`isSigmaSubadditive_umTrajContent`), `umTrajFun κ a` is universally measurable
   (`measurable_umTrajFun`), and `umTraj κ a` is a Markov kernel (`isMarkovKernel_umTraj`).
2. **Prefix marginals, uniqueness, and trajectory law** (Bertsekas–Shreve, Prop. 7.46, pp. 168–169):
   for every `a, b : ℕ` and prefix `x₀`, pushing `umTraj κ a x₀` along `frestrictLe b` recovers
   `umPartialTraj κ a b x₀` (`umTraj_map_frestrictLe`); `umTraj κ a` is the unique
   `UMKernel (Π i : Finset.Iic a, X i) (Π n, X n)` with these marginals (`eq_umTraj`); and
   `umTrajMeasure μ₀ κ` is a probability measure (`isProbabilityMeasure_umTrajMeasure`).
3. **Borel almost-everywhere realization on standard Borel spaces** (Bertsekas–Shreve, Prop. 7.46
   and Lem. 7.28): when every `X n` is `StandardBorelSpace`, there exist Borel Markov kernels
   `κ' n : Kernel (Π i : Finset.Iic n, X i) (X (n + 1))` such that
   `umTrajMeasure μ₀ κ = Kernel.trajMeasure (μ₀ : Measure (X 0)) κ'` and `κ n =ᵐ κ' n` under the
   `n`-th prefix marginal (`exists_borel_trajMeasure_eq_universalTrajMeasure`).

**Proof route.**

- `measurable_umStepMeasure` and `isMarkovKernel_umStepKernel` follow from §2.2 by viewing
  `umStepMeasure κ k` as the pushforward along `IicProdIoc k (k + 1)` of `UMKernel.umCompProd` of
  the deterministic identity kernel and `(κ k).map (MeasurableEquiv.piSingleton k)`.
- `isProjectiveMeasureFamily_umPartialTraj` uses `isProjectiveMeasureFamily_inducedFamily` and
  `frestrictLe₂_comp_IicProdIoc`.
- `isSigmaSubadditive_umTrajContent` adapts Mathlib's inductive point-selection proof of
  `trajContent_tendsto_zero` (`Mathlib/Probability/Kernel/IonescuTulcea/Traj.lean`), using §2.2
  (`universallyMeasurable_and_lintegral_umCompProd`) at each step; no topology on `X n` is needed.
- `measurable_umTrajFun` uses `MeasurableSpace.induction_on_inter` on `measurableCylinders X`, and
  `eq_umTraj` uses `IsProjectiveLimit.unique`.
- `exists_borel_trajMeasure_eq_universalTrajMeasure` uses
  `instStandardBorelSpaceProbabilityMeasure` (§1.1) recursively: each `P_n`-null-measurable map
  `x ↦ (κ n x).probabilityMeasure` admits a `P_n`-a.e. equal Borel version `κ' n`, and Tau Ceti's
  `ProbabilityTheory.Kernel.eq_trajMeasure` identifies `umTrajMeasure μ₀ κ` with
  `Kernel.trajMeasure μ₀ κ'`.

*Needs:* §1.1, §2.1, §2.2; Mathlib `IicProdIoc`, `MeasurableEquiv.piSingleton`, `frestrictLe`,
`frestrictLe₂`, `measurableCylinders`, `projectiveFamilyContent`, `AddContent.measure`,
`Kernel.trajMeasure`; Tau Ceti `ProbabilityTheory.Kernel.eq_trajMeasure`.

**Checks.**

- When every `κ n` is a Borel Markov kernel, `umTraj κ a` agrees with Mathlib's `Kernel.traj` by
  `eq_umTraj`.
- For deterministic universally measurable maps `f n : (Π i : Finset.Iic n, X i) → X (n + 1)` with
  `κ n x = Measure.dirac (f n x)`, `umTraj κ a x₀` is the Dirac measure on the induced deterministic
  trajectory.

## Layer 3: Lower and upper semianalytic functions

### 3.1 Lower and upper semianalytic functions and lattice-algebraic closure

Lower and upper semianalytic extended-real functions extend Borel functions to a class closed under
partial infima over analytic domains and integration against Borel stochastic kernels.

**Definitions.**

- `IsLowerSemianalytic f`: for `f : X → EReal` on `[TopologicalSpace X]`,
  `∀ c : ℝ, AnalyticSet {x | f x < (c : EReal)}` (Bertsekas–Shreve, Def. 7.21, p. 177).
- `IsUpperSemianalytic f`: `∀ c : ℝ, AnalyticSet {x | (c : EReal) < f x}`.

**Targets.**

1. **Duality, non-strict sublevels, epigraphs, and indicators** (Bertsekas–Shreve, Lem. 7.30(1),
   p. 177):
   - `IsUpperSemianalytic f ↔ IsLowerSemianalytic (-f)`
     (`isUpperSemianalytic_iff_isLowerSemianalytic_neg`);
   - on any Hausdorff space `X`, `IsLowerSemianalytic f ↔ ∀ c : ℝ, AnalyticSet {x | f x ≤ (c : EReal)}`
     (`isLowerSemianalytic_iff_forall_le`);
   - on any Polish space `X`, `IsLowerSemianalytic f` is equivalent to analyticity of the strict
     epigraph `{(x, c) : X × ℝ | f x < (c : EReal)}` (`isLowerSemianalytic_iff_analyticSet_epigraph`),
     and `A` is analytic iff `-1_A` is lower semianalytic (`isLowerSemianalytic_neg_indicator_iff`).
2. **Borel comparison and universal measurability** (Bertsekas–Shreve, Lem. 7.30(2), p. 177):
   - on Polish Borel `X`, every Borel measurable (and every lower semicontinuous) `f : X → EReal`
     is lower semianalytic (`Measurable.isLowerSemianalytic`,
     `LowerSemicontinuous.isLowerSemianalytic`);
   - on Hausdorff `[OpensMeasurableSpace X]`, a simultaneously lower and upper semianalytic function
     is measurable (`measurable_of_isLowerSemianalytic_of_isUpperSemianalytic`), giving exact
     equivalence with Borel measurability on Polish Borel spaces
     (`isLowerSemianalytic_and_isUpperSemianalytic_iff_measurable`);
   - every lower semianalytic function is measurable for `analyticSigmaAlgebra X`
     (`IsLowerSemianalytic.measurable_analyticSigmaAlgebra`) and hence `UniversallyMeasurable` on
     any Hausdorff `[OpensMeasurableSpace X]` (`IsLowerSemianalytic.universallyMeasurable`).
3. **Lattice, arithmetic, and Borel-composition closure** (Bertsekas–Shreve, Lem. 7.30(2)–(4),
   pp. 177–178): on Polish spaces, `IsLowerSemianalytic` is closed under countable `iInf`
   (`IsLowerSemianalytic.iInf`), countable `iSup` (`IsLowerSemianalytic.iSup`), `EReal` addition `+`
   (`IsLowerSemianalytic.add`), upper addition `erealUpperAdd` (`isLowerSemianalytic_erealUpperAdd`),
   nonnegative real scalar multiplication (`IsLowerSemianalytic.const_mul_of_nonneg`), and
   precomposition with any Borel measurable map between Polish Borel spaces
   (`IsLowerSemianalytic.comp_measurable`).

**Proof route.**

- `{f ≤ c} = ⋂ n : ℕ, {f < c + (n + 1)⁻¹}` and `{f < c} = ⋃ n : ℕ, {f ≤ c - (n + 1)⁻¹}` use
  `AnalyticSet.iInter` and `AnalyticSet.iUnion`; the epigraph decomposes as
  `⋃ q : ℚ, {x | f x < (q : ℝ)} ×ˢ Ioi (q : ℝ)`.
- `measurable_of_isLowerSemianalytic_of_isUpperSemianalytic` applies Suslin's theorem
  (`AnalyticSet.measurableSet_of_compl`) to `{f < c}` and `{f ≥ c} = ⋂ n, {c - (n + 1)⁻¹ < f}`.
- On Polish `X`, `AnalyticSet univ` holds, ensuring closure under empty `iSup` (`⊥`) and `0 * f`.
  For `+`, `{f + g < c} = {f = ⊥} ∪ {g = ⊥} ∪ ⋃ q : ℚ, ({f < q} ∩ {g < c - q})`; for
  `erealUpperAdd`, `{erealUpperAdd f g < c} = ({f = ⊥} ∩ {g < ⊤}) ∪ ({g = ⊥} ∩ {f < ⊤}) ∪ ⋃ q : ℚ, ({f < q} ∩ {g < c - q})`,
  with `{f = ⊥} = ⋂ n : ℕ, {f < (-n : ℝ)}` and `{g < ⊤} = ⋃ n : ℕ, {g < (n : ℝ)}`.
- `IsLowerSemianalytic.comp_measurable` pulls back analytic sublevels along the Borel graph of `g`
  using `TauCeti.measurableSet_graph_iff_measurable` and `MeasureTheory.AnalyticSet.relPreimage`.

*Needs:* §1.3, §2.1; Mathlib `MeasureTheory.AnalyticSet`, `MeasurableSet.analyticSet`,
`AnalyticSet.iUnion`, `AnalyticSet.iInter`, `AnalyticSet.measurableSet_of_compl`; Tau Ceti
`MeasureTheory.AnalyticSet.inter`, `MeasureTheory.AnalyticSet.union`,
`MeasureTheory.AnalyticSet.prod`, `MeasureTheory.AnalyticSet.relPreimage`,
`TauCeti.measurableSet_graph_iff_measurable`.

**Checks.**

- `[PolishSpace X]` (or `AnalyticSet univ`) is essential for `IsLowerSemianalytic.iSup` and
  `IsLowerSemianalytic.const_mul_of_nonneg`: on a discrete Hausdorff space `X` of cardinality
  `> 𝔠` (`¬ AnalyticSet univ`), the empty supremum `⨆ i : Empty, h i = ⊥` and `0 * (fun _ ↦ ⊤) = 0`
  have sublevel set `univ`, which is not analytic.
- For an analytic non-Borel `A ⊆ ℝ`, `-1_A` is lower semianalytic and not upper semianalytic,
  whereas `+1_A` is upper semianalytic and not lower semianalytic.
- Precomposition fails for `UniversallyMeasurable` maps `g` that are not Borel: if `B ⊆ ℝ` is
  universally measurable and non-analytic, `(-1) ∘ B.indicator 1` has strict sublevel `B ∉ Σ¹₁`.

### 3.2 Partial infimum and supremum theorems over analytic domains

Partial infima of Borel functions over closed sets need not stay Borel measurable, but remain lower
semianalytic.

**Definitions.**

- `partialInf D f x : EReal := ⨅ y : Y, ⨅ (_ : (x, y) ∈ D), f (x, y)`: partial infimum over the
  vertical section `D_x`, equal to `⊤` when `D_x = ∅`.
- `partialSup D f x : EReal := ⨆ y : Y, ⨆ (_ : (x, y) ∈ D), f (x, y)`: partial supremum over
  `D_x`, equal to `⊥` when `D_x = ∅`.

**Targets.**

1. **Partial infimum theorem** (Bertsekas–Shreve, Prop. 7.47, p. 179): on Hausdorff spaces `X, Y`,
   for any analytic `D ⊆ X × Y` and `f : X × Y → EReal` such that `D ∩ {z | f z < (c : EReal)}` is
   analytic for every `c : ℝ` (in particular whenever `IsLowerSemianalytic f`), `partialInf D f` is
   `IsLowerSemianalytic` on `X` (`isLowerSemianalytic_partialInf_of_inter`,
   `isLowerSemianalytic_partialInf`).
2. **Partial supremum theorem** (`isUpperSemianalytic_partialSup`): dually, if `D ⊆ X × Y` is
   analytic and `f : X × Y → EReal` is `IsUpperSemianalytic`, then `partialSup D f` is
   `IsUpperSemianalytic`.

**Proof route.**

- For every `c : ℝ`, `partialInf D f x < (c : EReal)` holds iff there exists `y` with `(x, y) ∈ D`
  and `f (x, y) < (c : EReal)`, so
  `{x | partialInf D f x < (c : EReal)} = Prod.fst '' (D ∩ {z | f z < (c : EReal)})`.
  Applying `MeasureTheory.AnalyticSet.image_fst` (and `MeasureTheory.AnalyticSet.inter` for
  `isLowerSemianalytic_partialInf`) finishes on Hausdorff `X, Y`.
- `isUpperSemianalytic_partialSup` applies `isLowerSemianalytic_partialInf` to `-f` via
  `isUpperSemianalytic_iff_isLowerSemianalytic_neg` and `partialSup D f = -partialInf D (-f)`.

*Needs:* §3.1; Tau Ceti `MeasureTheory.AnalyticSet.inter`, `MeasureTheory.AnalyticSet.image_fst`.

**Checks.**

- If `F ⊆ ℝ × ℝ` is a closed set whose first projection `A = Prod.fst '' F` is analytic non-Borel
  and `f = -1_F` (Borel), then `partialInf univ f = -1_A` is lower semianalytic and not Borel
  measurable.
- Analyticity of `D` cannot be weakened to coanalyticity: if `C ⊆ ℝ × ℝ` is coanalytic with
  non-analytic `Σ¹₂` projection and `f ≡ 0`, then `{x | partialInf C f x < 1} = Prod.fst '' C` is
  not analytic.

### 3.3 Analyticity of measure evaluation sets and the kernel integration theorem

Integrating a lower semianalytic continuation value against a Borel transition kernel preserves
lower semianalyticity via analyticity of the probability-measure superlevel sets `{P | r < P A}`.

**Targets.**

1. **Analyticity of measure superlevel sets** (Bertsekas–Shreve, Prop. 7.43, p. 166; Kechris,
   Thm. 29.26, p. 232): on Polish Borel spaces `X, Y`,
   - for analytic `A ⊆ Y` and `r : ℝ≥0∞`, both `{P : ProbabilityMeasure Y | r < (P : Measure Y) A}`
     and `{P : ProbabilityMeasure Y | r ≤ (P : Measure Y) A}` are analytic in `ProbabilityMeasure Y`
     (`AnalyticSet.analyticSet_setOf_probabilityMeasure_lt`,
     `AnalyticSet.analyticSet_setOf_probabilityMeasure_le`);
   - for analytic `A ⊆ X × Y` and `r : ℝ≥0∞`,
     `{p : X × ProbabilityMeasure Y | r < (p.2 : Measure Y) (Prod.mk p.1 ⁻¹' A)}` is analytic in
     `X × ProbabilityMeasure Y` (`AnalyticSet.analyticSet_setOf_fiber_probabilityMeasure_lt`),
     whence `(x, P) ↦ (((P : Measure Y) (Prod.mk x ⁻¹' A) : ℝ≥0∞) : EReal)` is upper semianalytic
     (`AnalyticSet.isUpperSemianalytic_probabilityMeasure_apply`).
2. **Measure and Borel-kernel integration theorems** (Bertsekas–Shreve, Prop. 7.48, pp. 180–182):
   for Polish Borel spaces `X, Y`,
   - for any `IsLowerSemianalytic f : X × Y → EReal` (no boundedness needed under `erealIntegral`),
     `(x, P) ↦ erealIntegral P (f (x, ·))` is lower semianalytic on `X × ProbabilityMeasure Y`
     (`IsLowerSemianalytic.erealIntegral_probabilityMeasure_prod`), and for any Borel Markov kernel
     `q : Kernel X Y`, `x ↦ erealIntegral (q x) (f (x, ·))` is lower semianalytic on `X`
     (`IsLowerSemianalytic.erealIntegral_kernel`);
   - symmetrically, if `f` is `IsUpperSemianalytic` and bounded above by a real constant `M`, then
     `x ↦ erealIntegral (q x) (f (x, ·))` is upper semianalytic
     (`IsUpperSemianalytic.erealIntegral_kernel_of_bddAbove`);
   - for nonnegative `f : X × Y → ℝ≥0∞` and any Borel Markov kernel `q : Kernel X Y`,
     `x ↦ (∫⁻ y, f (x, y) ∂(q x) : EReal)` preserves both `IsLowerSemianalytic` and
     `IsUpperSemianalytic` (`isLowerSemianalytic_and_isUpperSemianalytic_kernel_lintegral`).

**Proof route.**

- For `AnalyticSet.analyticSet_setOf_fiber_probabilityMeasure_lt`, if `A = ∅` the set is empty;
  otherwise choose continuous `g : (ℕ → ℕ) → X × Y` with `Set.range g = A` and form the closed
  relation `F = {(x, y, w) : X × Y × (ℕ → ℕ) | g w = (x, y)}` (`isClosed_eq`, as `X × Y` is
  Hausdorff). By §1.1, `ProbabilityMeasure (Y × (ℕ → ℕ))` is Polish, and by §1.3
  (`measurable_lintegral_probabilityMeasure_prod`),
  `B_r = {(x, Q) : X × ProbabilityMeasure (Y × (ℕ → ℕ)) | r < (Q : Measure _) {yw | (x, yw.1, yw.2) ∈ F}}`
  is Borel (hence analytic). Under the continuous map `Φ(x, Q) = (x, Q.map Prod.fst)` between
  Polish spaces, `Φ '' B_r` equals `{(x, P) | r < P (A_x)}`: `⊆` is monotonicity, and `⊇` lifts `P`
  along a universally measurable uniformizer `s_x : Y → (ℕ → ℕ)` of `F_x`
  (`AnalyticSet.exists_measurable_uniformization`) via
  `(universalExtension (P : Measure Y)).map (fun y ↦ (y, s_x y))` into `(Y × (ℕ → ℕ), mY.prod m_{ℕ→ℕ})`.
  `AnalyticSet.image_of_continuous` concludes, and `{r ≤ P A} = ⋂ n, {r - (n + 1)⁻¹ < P A}` (for
  `0 < r`, and `univ` for `r = 0`) yields the non-strict form.
- For `IsLowerSemianalytic.erealIntegral_probabilityMeasure_prod`, approximate `[0, 1]`-valued
  lower semianalytic `h` via `1 - h = ⨆ n, 2⁻ⁿ ∑_{k=1}^{2ⁿ} 1_{{1 - h > k 2⁻ⁿ}}` using
  `AnalyticSet.isUpperSemianalytic_probabilityMeasure_apply`, scale and shift to bounded `[a, b]`,
  pass to `f⁺ = ⨆ m, min f⁺ m` and `min f 0 = ⨅ n, max (min f 0) (-n)` via
  `IsLowerSemianalytic.iSup` and `IsLowerSemianalytic.iInf`, and recombine via
  `erealIntegral_eq_erealUpperAdd` and `isLowerSemianalytic_erealUpperAdd` (§§1.3, 3.1).
- `IsLowerSemianalytic.erealIntegral_kernel` precomposes with `x ↦ (x, q.probabilityMeasure x)`
  (`Kernel.measurable_probabilityMeasure`) via `IsLowerSemianalytic.comp_measurable`;
  `IsUpperSemianalytic.erealIntegral_kernel_of_bddAbove` negates since `∫⁻ f⁺ < ∞` prevents
  `∞ − ∞`. `isLowerSemianalytic_and_isUpperSemianalytic_kernel_lintegral` uses
  `lintegral_universalExtension` (§2.1) and monotone truncation `min f m`.

*Needs:* §1.1, §1.3, §2.1, §3.1; Mathlib `AnalyticSet.image_of_continuous`,
`ProbabilityMeasure.continuous_map`, `isClosed_eq`; Tau Ceti
`TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace`,
`ProbabilityTheory.Kernel.measurable_probabilityMeasure`,
`MeasureTheory.AnalyticSet.exists_measurable_uniformization`.

**Checks.**

- Sign polarity: for analytic non-Borel `A ⊆ Y`, `P ↦ ((P A : ℝ≥0∞) : EReal)` is upper
  semianalytic (not lower), whereas `P ↦ ((P Aᶜ : ℝ≥0∞) : EReal) = 1 - P A` is lower semianalytic.
- Boundedness above is needed in `IsUpperSemianalytic.erealIntegral_kernel_of_bddAbove` under the
  `∞ − ∞ = +∞` convention of `erealIntegral`, which biases indeterminate integrals toward lower
  semianalyticity.
- The kernel `q` must be Borel measurable, not `UMKernel`: for a deterministic universally
  measurable `q x = Measure.dirac (g x)` with `{g < 0}` non-analytic, `erealIntegral (q x) id = g x`
  is not lower semianalytic.

## Layer 4: Measurable selection theorems for optimization and stochastic control

### 4.1 Semianalytic `ε`-optimal and exact universally measurable selection and Bellman operators

Using Tau Ceti's Jankov–von Neumann uniformization theorem, this section constructs
`analyticSigmaAlgebra`-measurable `ε`-optimal selectors, exact universally measurable selectors on
the attainment set, and the one-step Polish Bellman preservation and policy-selection principle.

**Definitions.**

- `attainmentSet D f : Set X := {x : X | ∃ y : Y, (x, y) ∈ D ∧ f (x, y) = partialInf D f x}`:
  attainment locus of the partial infimum (Bertsekas–Shreve, Prop. 7.50(b), p. 184).
- `bellmanInf D q c α J x : EReal`: one-step dynamic-programming Bellman operator
  `partialInf D (fun xa ↦ erealUpperAdd (c xa) ((α : EReal) * erealIntegral (q xa) J)) x`.

**Targets.**

1. **Analytically measurable `ε`-optimal selection** (Bertsekas–Shreve, Prop. 7.50(a), pp. 184–185):
   for Polish Borel `X, Y` (`[Nonempty Y]`), analytic `D ⊆ X × Y`, lower semianalytic `f`, `ε > 0`,
   and Borel fallback `b : X → ℝ` for the `partialInf D f x = ⊥` locus, prove existence of an
   `analyticSigmaAlgebra X`-measurable (hence `UniversallyMeasurable`) selector `g : X → Y`
   satisfying `(x, g x) ∈ D`, `f (x, g x) ≤ partialInf D f x + ε` when `partialInf D f x ≠ ⊥`, and
   `f (x, g x) ≤ b x` when `partialInf D f x = ⊥`
   (`IsLowerSemianalytic.exists_analyticSigmaAlgebra_measurable_eps_optimal`).
2. **Universal measurability of the attainment set and exact universally measurable selection**
   (Bertsekas–Shreve, Prop. 7.50(b), pp. 184–186): prove that `attainmentSet D f` is
   `UniversallyMeasurableSet` (`IsLowerSemianalytic.universallyMeasurableSet_attainmentSet`) and
   that there exists a single `UniversallyMeasurable` selector `g : X → Y` attaining
   `f (x, g x) = partialInf D f x` for every `x ∈ attainmentSet D f` while satisfying the `ε` and
   `b` bounds everywhere on `Prod.fst '' D`
   (`IsLowerSemianalytic.exists_universallyMeasurable_exact_on_attainmentSet`).
3. **One-step Polish Bellman preservation and policy selection** (Bertsekas–Shreve, Ch. 8, §8.2):
   for Polish Borel `X, A` (`[Nonempty A]`), analytic `D ⊆ X × A`, Borel Markov kernel
   `q : Kernel (X × A) X`, lower semianalytic `c` and `J`, and `α ≥ 0`, prove that
   `bellmanInf D q c α J` is `IsLowerSemianalytic` and admits a `UniversallyMeasurable` policy
   `π : X → A` that is exact on its attainment set and `ε`-optimal (with `⊥`-fallback `b`) on
   `Prod.fst '' D` (`IsLowerSemianalytic.bellmanInf_and_exists_policy`).

**Proof route.**

- For `IsLowerSemianalytic.exists_analyticSigmaAlgebra_measurable_eps_optimal`
  (`{(x, y) ∈ D | f(x, y) < f*(x) + ε}` need not be analytic because `-f*` is upper semianalytic),
  partition `{x ∈ Prod.fst '' D | f* x ≠ ⊥ ∧ f* x ≠ ⊤}` into the countably many disjoint
  `analyticSigmaAlgebra X`-measurable strips
  `A_k = {x ∈ Prod.fst '' D | (k * (ε / 2) : EReal) ≤ f* x ∧ f* x < ((k + 1 : ℤ) * (ε / 2) : EReal)}`
  (`k : ℤ`). Apply `AnalyticSet.exists_measurable_uniformization` to `D` (for `f* = ⊤`), to
  `{(x, y) ∈ D | f (x, y) < (b x : EReal)}` (for `f* = ⊥`), and to each analytic slice
  `D_k = {(x, y) ∈ D | f (x, y) < ((k + 1 : ℤ) * (ε / 2) : EReal)}`, and glue across the countable
  `analyticSigmaAlgebra X`-measurable partition.
- For `universallyMeasurableSet_attainmentSet` and
  `exists_universallyMeasurable_exact_on_attainmentSet`, form the non-strict epigraph
  `E = {((x, r), y) : (X × ℝ) × Y | (x, y) ∈ D ∧ f (x, y) ≤ (r : EReal)}`, which is analytic in
  `(X × ℝ) × Y` by §3.1. Pulling the analytic projection `π_{X × ℝ}(E)` back along the
  `UniversallyMeasurable` map `x ↦ (x, (partialInf D f x).toReal)` via `UniversallyMeasurable.comp`
  (§2.1), and uniting with `Prod.fst '' {(x, y) ∈ D | f (x, y) = ⊥}` and
  `{f* = ⊤} ∩ Prod.fst '' D`, proves `UniversallyMeasurableSet (attainmentSet D f)`. Applying
  `AnalyticSet.exists_measurable_uniformization` once to `E` gives an
  `analyticSigmaAlgebra (X × ℝ)`-measurable uniformizer `Ψ : X × ℝ → Y`; by
  `UniversallyMeasurable.comp` (§2.1), `x ↦ Ψ (x, (partialInf D f x).toReal)` is
  `UniversallyMeasurable` and attains `f*(x)` on `attainmentSet D f ∩ {⊥ < f* < ⊤}`. Gluing with
  the `f = ⊥` uniformizer and part (a) completes the proof.
- `bellmanInf_and_exists_policy` chains `IsLowerSemianalytic.erealIntegral_kernel` (§3.3),
  `IsLowerSemianalytic.const_mul_of_nonneg` and `isLowerSemianalytic_erealUpperAdd` (§3.1),
  `isLowerSemianalytic_partialInf` (§3.2), and `exists_universallyMeasurable_exact_on_attainmentSet`.

*Needs:* §1.3, §2.1, §3.1, §3.2, §3.3; Tau Ceti
`MeasureTheory.AnalyticSet.exists_measurable_uniformization`, `MeasureTheory.AnalyticSet.inter`,
`MeasureTheory.AnalyticSet.union`.

**Checks.**

- The `partialInf D f x = ⊥` fallback `b` is necessary in `EReal`: because `⊥ + (ε : EReal) = ⊥`,
  on `D = ℝ × ℝ` with `f(x, y) = y` we have `partialInf D f x = ⊥ < f(x, y)` everywhere, whereas
  `f(x, g x) ≤ b x` is satisfied by `g x = b x`.
- Part (a) achieves `analyticSigmaAlgebra X` measurability whereas Part (b) requires
  `UniversallyMeasurable`: exact selection composes two `analyticSigmaAlgebra`-measurable maps
  (`Ψ` and `x ↦ (x, f*(x))`), leaving `σ(Σ¹₁)` and landing in `𝒰(X)` (Bertsekas–Shreve,
  pp. 185–186).

### 4.2 Exact and `ε`-optimal Borel selection under semicontinuity and inf-compactness

Tau Ceti's `Continuous.exists_measurable_isMinOn` requires joint continuity and compact sections.
This section upgrades Borel selection to lower semicontinuous `K`-inf-compact objectives (including
compact action spaces) and proves Borel `ε`-optimal selection for upper semicontinuous objectives
on open domains.

**Definitions.**

- `IsInfCompact D f : Prop := ∀ (K : Set X), IsCompact K → ∀ c : ℝ, IsCompact {p : X × Y | p ∈ D ∧ p.1 ∈ K ∧ f p ≤ (c : EReal)}`
  (`K`-inf-compactness; Feinberg–Kasyanov–Zadoianchuk, Thm. 2.1; generalizing Bertsekas–Shreve,
  Prop. 7.33).

**Targets.**

1. **Inf-compact exact Borel selection** (`IsInfCompact.exists_measurable_minimizer`): for
   metrizable Borel `X`, Polish Borel `Y`, `IsInfCompact D f`, and finite fiberwise infima
   `∀ x, ∃ y, (x, y) ∈ D ∧ f (x, y) < ⊤`, prove that `partialInf D f` is `LowerSemicontinuous` on
   `X` and admits an exact Borel measurable minimizer `g : X → Y` with
   `∀ x, (x, g x) ∈ D ∧ f (x, g x) = partialInf D f x`.
2. **Compact action space exact Borel selection** (Bertsekas–Shreve, Prop. 7.33, pp. 153–154): for
   metrizable Borel `X`, compact Polish Borel `Y`, closed `D ⊆ X × Y` with nonempty vertical
   sections, and lower semicontinuous `f : X × Y → EReal` (with no `< ⊤` restriction), prove that
   `partialInf D f` is `LowerSemicontinuous` and admits an exact Borel measurable minimizer
   `g : X → Y` (`LowerSemicontinuous.exists_measurable_minimizer_of_compactSpace`).
3. **Upper semicontinuous `ε`-optimal Borel selection on open domains** (Bertsekas–Shreve,
   Prop. 7.34, p. 155): for `[OpensMeasurableSpace X]`, separable metrizable Borel `Y`
   (`[Nonempty Y]`), open `D ⊆ X × Y`, upper semicontinuous `f : X × Y → EReal`, `ε > 0`, and Borel
   fallback `b : X → ℝ`, prove that `partialInf D f` is globally `UpperSemicontinuous` on `X` and
   admits an `ε`-optimal Borel measurable selector `g : X → Y` on `Prod.fst '' D`
   (`UpperSemicontinuous.exists_measurable_eps_optimal_of_isOpen`).

**Proof route.**

- Under `IsInfCompact D f`, for any sequence `x_n → x` with `partialInf D f x_n ≤ c`, putting
  `K = insert x (Set.range x_n)` (compact) traps minimizing points `(x_n, y_n)` inside the compact
  slice `{p ∈ D | p.1 ∈ K ∧ f p ≤ c + 1}`, yielding a limit `(x, y) ∈ D` with `f (x, y) ≤ c`.
  The same argument proves lower semicontinuity of `partialInf (D ∩ (univ ×ˢ F)) f` for every
  closed `F ⊆ Y`, and the minimizer correspondence `M x = {y | (x, y) ∈ D ∧ f (x, y) = partialInf D f x}`
  has nonempty compact values satisfying `M x ∩ F ≠ ∅ ↔ partialInf (D ∩ (univ ×ˢ F)) f x = partialInf D f x`,
  which is Borel. Expressing every open `U ⊆ Y` as a countable union of closed sets yields weak
  Borel measurability of `M`, and Tau Ceti's Kuratowski–Ryll-Nardzewski theorem
  (`TauCeti.exists_measurable_forall_mem`) produces the exact Borel selector `g`.
- `LowerSemicontinuous.exists_measurable_minimizer_of_compactSpace` applies target 1 on the Borel
  set `{x | partialInf D f x < ⊤}` and Tau Ceti's `IsClosed.exists_measurable_forall_mem` on
  `{x | partialInf D f x = ⊤}`.
- For `UpperSemicontinuous.exists_measurable_eps_optimal_of_isOpen`, for every `c : EReal`,
  `{x | partialInf D f x < c} = Prod.fst '' (D ∩ {p | f p < c})` is open by `isOpenMap_fst`, giving
  global `UpperSemicontinuous (partialInf D f)` on `X` (hence `Measurable` under
  `[OpensMeasurableSpace X]`). Picking a countable dense sequence `(y_n)` in `Y`
  (`TopologicalSpace.exists_dense_seq`) and selecting at each `x ∈ Prod.fst '' D` the least `n`
  with `(x, y_n) ∈ D` satisfying the `ε`/`b` bound yields a Borel measurable selector.

*Needs:* §3.2; Mathlib `LowerSemicontinuous`, `UpperSemicontinuous`, `IsCompact`, `isOpenMap_fst`,
`TopologicalSpace.exists_dense_seq`; Tau Ceti `TauCeti.exists_measurable_forall_mem`,
`IsClosed.exists_measurable_forall_mem`.

**Checks.**

- The `< ⊤` hypothesis in `IsInfCompact.exists_measurable_minimizer` cannot be dropped: for a
  closed `D ⊆ (ℕ → ℕ) × (ℕ → ℕ)` with nonempty sections admitting no Borel uniformization and
  `f ≡ ⊤`, every real sublevel slice is empty (hence compact), so `IsInfCompact D f` holds vacuously
  yet no Borel selector exists.
- On `Y = [0, 1]`, `D = univ`, `f(x, y) = 1_{y > 0}` (lower semicontinuous, discontinuous),
  `LowerSemicontinuous.exists_measurable_minimizer_of_compactSpace` succeeds where
  `Continuous.exists_measurable_isMinOn` does not, selecting `g x = 0`.
- `UpperSemicontinuous.exists_measurable_eps_optimal_of_isOpen` needs no compactness of `Y`: on
  `X = Y = ℝ`, `D = univ`, `f(x, y) = -arctan (y - x)` (infimum `-π / 2` never attained), it yields
  an `ε`-optimal Borel selector.

### 4.3 Universal Sainte-Beuve–Aumann measurable selection and Castaing representations

Sainte-Beuve's refinement of Aumann's selection theorem constructs a single universally measurable
selector on an arbitrary measurable space `(Ω, mΩ)`—with no topology, no countable-generation
hypothesis, and no reference measure—valid simultaneously for all probability measures on `Ω`.

**Targets.**

1. **Sainte-Beuve universal projection** (`MeasurableSet.universallyMeasurableSet_image_fst`,
   Sainte-Beuve, Thm. 4, p. 121; Cohn, Prop. 8.4.4): for an arbitrary measurable space `(Ω, mΩ)`
   and a standard Borel space `Y`, `Prod.fst '' S` is universally measurable for every
   product-measurable `S ⊆ Ω × Y`.
2. **Universal Sainte-Beuve measurable selection** (`MeasurableSet.exists_universallyMeasurable_mem`,
   Sainte-Beuve, Thm. 3, p. 119; Castaing–Valadier, Thm. III.22, p. 74): for arbitrary `(Ω, mΩ)`
   and nonempty standard Borel `Y`, every product-measurable `S ⊆ Ω × Y` admits a single
   `UniversallyMeasurable` selector `g : Ω → Y` with `(ω, g ω) ∈ S` for every `ω ∈ Prod.fst '' S`.
3. **Universal Castaing representation** (`exists_universallyMeasurable_castaing_representation`,
   Castaing–Valadier, Thms. III.9 and III.22): for arbitrary `(Ω, mΩ)`, nonempty Polish Borel `Y`,
   and closed-valued `Γ : Ω → Set Y` with nonempty values and product-measurable graph, prove
   existence of a sequence `φ : ℕ → Ω → Y` of universally measurable selections with
   `closure (Set.range fun n ↦ φ n ω) = Γ ω` for every `ω`.
4. **Aumann a.e. and complete-measure selection** (`MeasurableSet.exists_measurable_ae_mem`,
   `MeasurableSet.exists_measurable_mem_of_isComplete`, Cohn, Thm. 8.5.3, p. 277): for an s-finite
   measure `μ` on `(Ω, mΩ)`, every product-measurable `S ⊆ Ω × Y` admits an `mΩ`-measurable
   `g : Ω → Y` selecting `S` for `μ`-a.e. `ω ∈ Prod.fst '' S`; when `[μ.IsComplete]`, `Prod.fst '' S`
   is `mΩ`-measurable and `g` selects `S` at every `ω ∈ Prod.fst '' S`.

**Proof route.**

- `MeasurableSet.universallyMeasurableSet_image_fst` unfolds
  `universallyMeasurableSet_iff_forall_probabilityMeasure` (§2.1) and applies Tau Ceti's
  `MeasurableSet.nullMeasurableSet_image_snd` after `Prod.swap` to every `P : ProbabilityMeasure Ω`.
- For `MeasurableSet.exists_universallyMeasurable_mem`, extract a Boolean coordinate map
  `q : Ω → (ℕ → Bool)` and a Borel set `S₀ ⊆ (ℕ → Bool) × Y` with `S = (Prod.map q id) ⁻¹' S₀` via
  Tau Ceti's `Measurable.exists_eq_measurable_comp_prodMap` (or
  `Set.Countable.exists_measurable_comap_eq_generateFrom`). Upgrading `Y` with
  `upgradeStandardBorel Y`, `S₀` is Borel (hence analytic) in `(ℕ → Bool) × Y`; Tau Ceti's
  `AnalyticSet.exists_measurable_uniformization` gives a universally measurable `g₀ : (ℕ → Bool) → Y`
  uniformizing `S₀`, and `UniversallyMeasurable.comp` (§2.1) makes `g = g₀ ∘ q` universally
  measurable.
- `exists_universallyMeasurable_castaing_representation` applies
  `MeasurableSet.exists_universallyMeasurable_mem` to `{(ω, y) | y ∈ Γ ω ∩ ball (u n) (k + 1)⁻¹}`
  for a dense sequence `(u n)` in `Y`, filling empty fibers with a base universal selection of `Γ`.
- `exists_measurable_ae_mem` replaces the `μ`-null-measurable universal selector `g` by a `μ`-a.e.
  equal `mΩ`-measurable map using `StandardBorelSpace Y`; under `[μ.IsComplete]`,
  `NullMeasurable.measurable_of_complete` makes `g` itself `mΩ`-measurable everywhere.

*Needs:* §2.1; Mathlib `upgradeStandardBorel`, `TopologicalSpace.exists_dense_seq`,
`Measure.IsComplete`, `NullMeasurable.measurable_of_complete`; Tau Ceti
`MeasurableSet.nullMeasurableSet_image_snd`, `Measurable.exists_eq_measurable_comp_prodMap`,
`Set.Countable.exists_measurable_comap_eq_generateFrom`,
`MeasureTheory.AnalyticSet.exists_measurable_uniformization`.

**Checks.**

- Even when `Ω` is an uncountable set with the countable-cocountable σ-algebra (not countably
  generated and carrying no topology), `MeasurableSet.exists_universallyMeasurable_mem` produces
  one selector valid for every measure on `Ω`.
- `UniversallyMeasurable g` cannot be strengthened to `Measurable g` without `[μ.IsComplete]`: if
  `S ⊆ [0, 1] × [0, 1]` is Borel with non-Borel projection `Prod.fst '' S`, any total Borel
  selector `g` would satisfy `Prod.fst '' S = (fun ω ↦ (ω, g ω)) ⁻¹' S`, forcing `Prod.fst '' S`
  to be Borel.

## Layer 5: Lusin, Suslin, and Blackwell spaces

### 5.1 Topological Lusin and Suslin spaces

Topological Lusin and Suslin spaces extend Polish spaces to non-metrizable Hausdorff spaces (such
as separable Banach spaces under their weak topology or spaces of distributions) while preserving
standard Borel structure, inner regularity of finite Borel measures, and the analytic graph theorem.

**Definitions.**

- `IsSuslinTopSpace X`: class on `[TopologicalSpace X]` asserting `T2Space X` and
  `AnalyticSet (Set.univ : Set X)` (Dellacherie–Meyer, Ch. III, Def. 16, p. 58).
- `IsLusinTopSpace X`: class on `[τ : TopologicalSpace X]` asserting `T2Space X` and
  `∃ τ' : TopologicalSpace X, τ' ≤ τ ∧ @PolishSpace X τ'` (`PolishSpace.instIsLusinTopSpace`,
  `IsLusinTopSpace.instIsSuslinTopSpace`; Dellacherie–Meyer, Ch. III, Def. 16, p. 58).

**Targets.**

1. **Hierarchy, analytic subspaces, and Hausdorff images** (Dellacherie–Meyer, Ch. III, §§16–20,
   pp. 58–60; Schwartz, Part I, Ch. II; Bogachev, Vol. II, §§6.6–6.7):
   - every `IsLusinTopSpace` is `IsSuslinTopSpace` (`isSuslinTopSpace_of_isLusinTopSpace`);
   - for a subset `A` of a Hausdorff space `Y`, `IsSuslinTopSpace A ↔ AnalyticSet A`
     (`isSuslinTopSpace_subtype_iff_analyticSet`);
   - continuous Hausdorff surjections preserve `IsSuslinTopSpace` and continuous Hausdorff
     bijections preserve `IsLusinTopSpace` (`isSuslinTopSpace_and_isLusinTopSpace_image`).
2. **Equivalence of topological Lusin Borel spaces and standard Borel spaces** (Dellacherie–Meyer,
   Ch. III, Thm. 18 and §20, pp. 59–60; Bogachev, Vol. II, Thm. 6.7.4): every `IsLusinTopSpace`
   Borel space is a `StandardBorelSpace` (`IsLusinTopSpace.standardBorelSpace`), so a measurable
   space admits a compatible Lusin topology iff it is `StandardBorelSpace`
   (`exists_isLusinTopSpace_borelSpace_iff_standardBorelSpace`).
3. **Countable separation and inner regularity on topological Suslin spaces** (Dellacherie–Meyer,
   Ch. III, Thms. 18–20): every `IsSuslinTopSpace` Borel space is `CountablySeparated`, and every
   finite Borel measure on it is inner regular by compact sets
   (`countablySeparated_and_innerRegular_of_isSuslinTopSpace`).
4. **Analytic graph theorem on topological Suslin spaces** (Dellacherie–Meyer, Ch. III, Thm. 21):
   between `IsSuslinTopSpace` Borel spaces `X, Y`,
   `AnalyticSet {p : X × Y | p.2 = f p.1} ↔ Measurable f`
   (`analyticSet_graph_iff_measurable_of_isSuslinTopSpace`).

**Proof route.**

- `IsLusinTopSpace.standardBorelSpace` applies `MeasureTheory.measurableSet_range_of_continuous_injective`
  to every open set of the finer Polish topology `τ' ≤ τ`, forcing `borel τ' = borel τ`.
- `countablySeparated_and_innerRegular_of_isSuslinTopSpace` writes nonempty `X` as the continuous
  image of `ℕ → ℕ` under `f`, separates disjoint pairs of cylinder images `f '' C_s` and `f '' C_t`
  by Borel sets via `AnalyticSet.measurablySeparable` to obtain countable separation, and deduces
  inner regularity of finite Borel measures from Tau Ceti's Choquet capacitability
  (`TauCeti.IsChoquetCapacity.analyticSet_eq_biSup_isCompact`) since every Borel subset of a
  topological Suslin space is analytic.
- `analyticSet_graph_iff_measurable_of_isSuslinTopSpace` writes `{p | p.2 = f p.1} = Set.range g`
  for continuous `g : (ℕ → ℕ) → X × Y`; for any Borel `B ⊆ Y`, `f ⁻¹' B` and `f ⁻¹' Bᶜ` are
  complementary analytic sets in `X`, hence Borel by `AnalyticSet.measurableSet_of_compl`.

*Needs:* Mathlib `MeasureTheory.AnalyticSet`, `AnalyticSet.measurablySeparable`,
`AnalyticSet.measurableSet_of_compl`, `MeasureTheory.measurableSet_range_of_continuous_injective`,
`PolishSpace.exists_nat_nat_continuous_surjective`, `Measure.InnerRegularCompactLTTop`; Tau Ceti
`TauCeti.IsChoquetCapacity.analyticSet_eq_biSup_isCompact`, `TauCeti.IsChoquetCapacity.measure`.

**Checks.**

- An infinite-dimensional separable Hilbert space with its weak topology is `IsLusinTopSpace` (its
  norm topology is finer and Polish) and therefore `StandardBorelSpace` despite being non-metrizable.
- A non-Borel analytic subset `A ⊆ ℝ` with the subspace topology is `IsSuslinTopSpace` and not
  `IsLusinTopSpace` (otherwise Lusin–Souslin would force `A` to be Borel in `ℝ`).
- The Hausdorff axiom cannot be dropped: an uncountable indiscrete space of cardinality `≤ 𝔠` is a
  continuous image of `ℕ → ℕ` yet is not `CountablySeparated`.

### 5.2 Analytic measurable spaces and Souslin image preservation

Forgetting topologies isolates the pure measurable-space class of analytic (Suslin) measurable
spaces, characterized intrinsically by countable separation and measurable surjection from Baire
space, closed under products and Souslin images, and supporting Sainte-Beuve universal selection.

**Definitions.**

- `AnalyticMeasurableSpace X`: class on `[MeasurableSpace X]` asserting `CountablySeparated X` and
  `IsEmpty X ∨ ∃ f : (ℕ → ℕ) → X, Measurable f ∧ Surjective f` (Cohn, §8.6, p. 281;
  Dellacherie–Meyer, Ch. III, Def. 20, p. 60).

**Targets.**

1. **Cantor-analytic and topological-Suslin characterizations** (Cohn, §8.6, p. 281;
   Dellacherie–Meyer, Ch. III, Def. 20 and Thms. 21–22, pp. 60–61):
   - `AnalyticMeasurableSpace X` holds iff `X` is measurably isomorphic (`≃ᵐ`) to an analytic
     subset of Cantor space `ℕ → Bool`
     (`analyticMeasurableSpace_iff_exists_measurableEquiv_analyticSet`), and iff `X` admits a
     compatible `IsSuslinTopSpace` topology (`analyticMeasurableSpace_iff_exists_isSuslinTopSpace`);
   - every `IsSuslinTopSpace` Borel space and every `StandardBorelSpace` is `AnalyticMeasurableSpace`
     (`analyticMeasurableSpace_of_isSuslinTopSpace`, `IsSuslinTopSpace.instAnalyticMeasurableSpace`,
     `analyticMeasurableSpace_of_standardBorelSpace`,
     `StandardBorelSpace.instAnalyticMeasurableSpace`).
2. **Structure, products, and Souslin image preservation** (Cohn, §8.6; Dellacherie–Meyer, Ch. III,
   Thms. 21–22, pp. 60–61): every `AnalyticMeasurableSpace` is `CountablyGenerated` and
   `SeparatesPoints` (`AnalyticMeasurableSpace.countablyGenerated_and_separatesPoints`), binary
   products preserve `AnalyticMeasurableSpace` across arbitrary universes
   (`AnalyticMeasurableSpace.prod`), and every countably separated measurable surjective image of
   an `AnalyticMeasurableSpace` is `AnalyticMeasurableSpace`
   (`AnalyticMeasurableSpace.of_measurable_surjective`).
3. **Sainte-Beuve universal selection for analytic measurable targets**
   (`exists_universallyMeasurable_selection_of_analyticMeasurableSpace`, Sainte-Beuve, Thm. 3,
   p. 119): for an arbitrary measurable space `(Ω, mΩ)`, a nonempty `AnalyticMeasurableSpace X`,
   and a product-measurable `G ⊆ Ω × X`, `Prod.fst '' G` is universally measurable and admits a
   single `UniversallyMeasurable` selector `φ : Ω → X` on `Prod.fst '' G`.

**Proof route.**

- For `analyticMeasurableSpace_iff_exists_measurableEquiv_analyticSet`, embed `[CountablySeparated X]`
  measurably into `ℕ → Bool` via `MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated`
  (`j : X ↪ ℕ → Bool`). Composing with the measurable surjection `f : (ℕ → ℕ) → X` makes
  `j '' E = (j ∘ f) '' (f ⁻¹' E)` and `j '' Eᶜ` disjoint analytic subsets of `ℕ → Bool` for every
  measurable `E ⊆ X`; Lusin separation (`AnalyticSet.measurablySeparable`) provides Borel `B` with
  `E = j ⁻¹' B`, showing `j` is a measurable isomorphism onto the analytic set `Set.range j` (and
  transporting the subspace topology of `Set.range j` gives
  `analyticMeasurableSpace_iff_exists_isSuslinTopSpace`).
- `AnalyticMeasurableSpace.prod` and `AnalyticMeasurableSpace.of_measurable_surjective` compose
  measurable surjections from `(ℕ → ℕ) × (ℕ → ℕ) ≃ᵐ (ℕ → ℕ)` and `ℕ → ℕ` across universes.
- `exists_universallyMeasurable_selection_of_analyticMeasurableSpace` picks a measurable surjection
  `f : (ℕ → ℕ) → X`, applies §4.3 (`MeasurableSet.exists_universallyMeasurable_mem`) to the
  pullback `(Prod.map id f) ⁻¹' G ⊆ Ω × (ℕ → ℕ)` to obtain `ψ : Ω → (ℕ → ℕ)`, and sets `φ = f ∘ ψ`
  via `UniversallyMeasurable.comp` (§2.1).

*Needs:* §2.1, §4.3, §5.1; Mathlib `MeasurableSpace.CountablySeparated`,
`MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated`,
`AnalyticSet.measurablySeparable`, `MeasurableSet.analyticSet_image`.

**Checks.**

- Countable separation on the codomain `Y` is necessary in
  `AnalyticMeasurableSpace.of_measurable_surjective`: the identity
  `(ℝ, borel ℝ) → (ℝ, countable-cocountable)` is a measurable surjection onto a point-separating
  space that is not countably generated and hence not `AnalyticMeasurableSpace`.
- Every `StandardBorelSpace` is `AnalyticMeasurableSpace`, while any non-Borel analytic subset
  `A ⊆ ℝ` with its trace Borel σ-algebra is `AnalyticMeasurableSpace` and not `StandardBorelSpace`.

### 5.3 Blackwell and strongly Blackwell spaces, atom determination, and the Borel graph theorem

Blackwell and strongly Blackwell spaces isolate the sub-σ-algebra rigidity behind measurable
bijection isomorphism, quotient measurable factorization, and the Borel graph theorem.

**Definitions.**

- `SameMeasurableAtoms m₁ m₂`: `∀ x : X, @measurableAtom X m₁ x = @measurableAtom X m₂ x`
  (Cohn, §8.6, p. 284).
- `IsAtomSaturated m s`: `∀ x : X, x ∈ s → @measurableAtom X m x ⊆ s`.
- `IsBlackwellSpace X`: class on `[m : MeasurableSpace X]` extending `CountablyGenerated X` such
  that every countably generated `m' ≤ m` with `SameMeasurableAtoms m' m` satisfies `m' = m`
  (Blackwell, 1956; Cohn, §8.6, p. 284; Dellacherie–Meyer, Ch. III, Def. 24, p. 62).
- `IsStronglyBlackwellSpace X`: class on `[m : MeasurableSpace X]` extending `CountablyGenerated X`
  such that for every countably generated `m' ≤ m`, every `m`-measurable `m'`-atom-saturated set
  belongs to `m'` (`IsStronglyBlackwellSpace.instIsBlackwellSpace`; Maitra, 1970; Srivastava, §4.2).

**Targets.**

1. **Measurable atoms and strong Blackwell equivalence** (Cohn, §8.6, p. 284; Srivastava,
   Def. 3.3.7, p. 102):
   - in any point-separating measurable space, `measurableAtom x = {x}`
     (`measurableAtom_eq_singleton_of_separatesPoints`);
   - in any countably generated σ-algebra `m'`, a countable `m'`-measurable family separates all
     distinct `m'`-atoms (`exists_countable_measurableSet_separating_atoms`);
   - `IsStronglyBlackwellSpace X` holds iff `CountablyGenerated X` and any two countably generated
     sub-σ-algebras `m₁, m₂ ≤ m` with `SameMeasurableAtoms m₁ m₂` coincide
     (`isStronglyBlackwellSpace_iff_eq_of_sameMeasurableAtoms`).
2. **Blackwell's sub-σ-algebra theorem and Mackey–Blackwell uniqueness** (Blackwell, 1956,
   Thms. 1 and 4–5; Cohn, Thm. 8.6.7; Dellacherie–Meyer, Ch. III, Thm. 26, p. 63): every
   `AnalyticMeasurableSpace` is `IsStronglyBlackwellSpace`
   (`isStronglyBlackwellSpace_of_analyticMeasurableSpace`,
   `AnalyticMeasurableSpace.instIsStronglyBlackwellSpace`), and every countably generated
   point-separating sub-σ-algebra of an `AnalyticMeasurableSpace` equals the ambient σ-algebra
   (`eq_of_countablyGenerated_separatesPoints`).
3. **Bijections, unrestricted quotient factorization, and Borel graph theorems** (Cohn, §8.6;
   Dellacherie–Meyer, Ch. III, Thms. 26–28, pp. 63–64):
   - every measurable bijection from a Blackwell space onto a countably generated, point-separating
     space promotes to a `MeasurableEquiv` (`IsBlackwellSpace.isMeasurableEquiv_of_bijective`);
   - if `p : X → Y` is a measurable surjection from a strongly Blackwell space `X` onto a countably
     generated, point-separating space `Y`, then any map `h : Y → Z` into an arbitrary measurable
     space `Z` (with no countability or separation assumption on `Z`) satisfying `Measurable (h ∘ p)`
     is `Measurable` (`IsStronglyBlackwellSpace.factorsThrough_measurable`);
   - if `X` is countably generated and point-separating and the graph subtype
     `{p : X × Y // p.2 = f p.1}` is `IsBlackwellSpace`, then `f` is `Measurable`
     (`IsBlackwellSpace.measurable_of_isBlackwellSpace_graph`); consequently, between any two
     `AnalyticMeasurableSpace`s `X, Y`, `MeasurableSet {p : X × Y | p.2 = f p.1} ↔ Measurable f`
     (`AnalyticMeasurableSpace.measurableSet_graph_iff_measurable`).

**Proof route.**

- `exists_countable_measurableSet_separating_atoms` uses Mathlib's
  `MeasurableSpace.measurableAtom_eq_countablyGeneratedAtom_natGeneratingSequence` to separate
  distinct atoms via `natGeneratingSequence` and complements.
- For `isStronglyBlackwellSpace_of_analyticMeasurableSpace`, let `m' ≤ m` be countably generated
  and `s ∈ m` be `m'`-atom-saturated; the Marczewski map `q = mapNatBool` of `m'` pulls `m'` back
  from `ℕ → Bool` and has fibers equal to the `m'`-atoms. Because `s` and `sᶜ` are `m`-measurable
  unions of `q`-fibers in the `AnalyticMeasurableSpace` `X`, `q '' s` and `q '' sᶜ` are disjoint
  analytic subsets of `ℕ → Bool`; Lusin separation yields Borel `C ⊆ ℕ → Bool` with `s = q ⁻¹' C ∈ m'`.
- `IsBlackwellSpace.isMeasurableEquiv_of_bijective` observes that `mY.comap f ≤ mX` is countably
  generated and has singleton atoms (as `f` is injective and `Y` separates points), forcing
  `SameMeasurableAtoms (mY.comap f) mX` and hence `mY.comap f = mX`.
- `IsStronglyBlackwellSpace.factorsThrough_measurable` takes arbitrary `B ∈ mZ`: then
  `s = (h ∘ p) ⁻¹' B ∈ mX` is `(mY.comap p)`-atom-saturated because `Y` separates points (so
  `(mY.comap p)`-atoms are fibers of `p`, on which `h ∘ p` is constant); `IsStronglyBlackwellSpace X`
  forces `s ∈ mY.comap p`, and surjectivity of `p` yields `h ⁻¹' B ∈ mY`.
- `IsBlackwellSpace.measurable_of_isBlackwellSpace_graph` promotes `Prod.fst` on the graph subtype
  to a `MeasurableEquiv` via `isMeasurableEquiv_of_bijective` and composes its inverse with
  `Prod.snd`; `AnalyticMeasurableSpace.measurableSet_graph_iff_measurable` combines this with
  `AnalyticMeasurableSpace.prod` (§5.2) and `natGeneratingSequence Y`.

*Needs:* §5.2; Mathlib `measurableAtom`,
`MeasurableSpace.measurableAtom_eq_countablyGeneratedAtom_natGeneratingSequence`,
`MeasurableSpace.CountablyGenerated`, `MeasurableSpace.SeparatesPoints`,
`MeasurableSpace.mapNatBool`, `AnalyticSet.measurablySeparable`; Tau Ceti
`MeasurableSpace.CountablyGenerated.iSup`.

**Checks.**

- For any non-Borel `V ⊆ [0, 1]`, `m = borel [0, 1] ⊔ generateFrom {V}` is countably generated and
  separates points, yet `borel [0, 1] < m` has the same singleton atoms, so `([0, 1], m)` is not
  `IsBlackwellSpace`.
- Maitra (1970) constructs a coanalytic (`Π¹₁`) subset `C ⊆ [0, 1]²` whose Borel space is not
  `IsBlackwellSpace`, proving Blackwell rigidity does not extend to `Π¹₁` spaces.
- Countable generation in `eq_of_countablyGenerated_separatesPoints` cannot be dropped: on
  uncountable standard Borel `X`, the countable-cocountable σ-algebra separates points and lies
  strictly below the Borel σ-algebra.

## Worked examples

1. **Discounted Borel-space dynamic programming on Polish spaces (Bertsekas–Shreve, Chs. 7–8).**
   Let `X = ℝ` (inventory), `A = [0, ∞)` (order quantity), `D = {(x, a) | 0 ≤ x + a}` (closed,
   hence analytic in `ℝ × [0, ∞)`), and `q (x, a) = (ν : Measure ℝ).map (fun w ↦ x + a - w)` for a
   demand law `ν : ProbabilityMeasure ℝ`. By §1.1, `ProbabilityMeasure ℝ` is Polish. For any lower
   semianalytic terminal penalty `J : ℝ → EReal` and Borel stage cost `c : ℝ × [0, ∞) → EReal`,
   §3.3 (`IsLowerSemianalytic.erealIntegral_kernel`) proves `(x, a) ↦ erealIntegral (q (x, a)) J`
   is lower semianalytic and §3.2 (`isLowerSemianalytic_partialInf`) proves `bellmanInf D q c α J`
   is lower semianalytic. By §4.1 (`IsLowerSemianalytic.bellmanInf_and_exists_policy`), there is a
   universally measurable policy `π : ℝ → [0, ∞)` that is exact on its attainment set and
   `ε`-optimal everywhere. Section §2.3 (`umTrajMeasure`) integrates an infinite sequence of
   universally measurable policies into a Borel trajectory law on `ℕ → ℝ`, whose total cost
   integrates via §2.2. When `c` and `J` are lower semicontinuous, bounded below, and coercive in
   `a` with finite feasible cost at every `x`, the parametric integration bound of §1.3 makes the
   one-step objective lower semicontinuous and
   `IsInfCompact D (fun xa ↦ erealUpperAdd (c xa) ((α : EReal) * erealIntegral (q xa) J))` holds,
   so §4.2 (`IsInfCompact.exists_measurable_minimizer`) upgrades the policy to an exact Borel
   minimizer.
2. **Belief-state filtering and simultaneous randomized rules.** When hidden states lie in a Polish
   space `X`, belief states live in `ProbabilityMeasure X` (Polish and standard Borel by §1.1),
   Bayes updates are Borel measurable by §1.2 (`condProbabilityMeasure`), and laws over beliefs
   admit iterated disintegration (`exists_disintegration_probabilityMeasure`) and weakly continuous
   barycenters (`continuous_barycenter`). On an abstract statistical experiment `(Ω, ℱ, {P_θ})` with
   no topology on `Ω`, a product-measurable posterior constraint `S ⊆ Ω × ProbabilityMeasure ℝ`
   admits one `UniversallyMeasurable` randomized rule `g : Ω → ProbabilityMeasure ℝ` by §4.3
   (`MeasurableSet.exists_universallyMeasurable_mem`), valid simultaneously for every `P_θ`.

## Scope and ownership

This roadmap is complete when every target in Layers 1–5 is proved in Tau Ceti at the stated
generality, every owned definition and typeclass carries its stated structural instances and
equivalences, and every target theorem in `Suggested.lean` is discharged without `sorry`.

**Owned here.**

- **Layer 1 (§§1.1–1.3):** Lévy–Prokhorov completeness, `PolishSpace` and `StandardBorelSpace` on
  `ProbabilityMeasure`, weak `Gδ` embeddings, weak continuity of `ProbabilityMeasure.convexComb`
  and `barycenter`, measure-valued Markov kernels and disintegrations, and parametric `EReal`
  integration (`erealUpperAdd`, `erealIntegral`).
- **Layer 2 (§§2.1–2.3):** `universallyMeasurableSpace`, `analyticSigmaAlgebra`, `universalExtension`
  with s-finite uniqueness and raw-measure integration agreement, composition stability, `UMKernel`
  lifting, composition, and composition-product with Fubini–Tonelli, and universally measurable
  Ionescu–Tulcea (`umTraj`, `umTrajMeasure`) with a.e. Borel realization.
- **Layer 3 (§§3.1–3.3):** Descriptive `IsLowerSemianalytic` and `IsUpperSemianalytic`, lattice
  and algebraic closure, `partialInf`/`partialSup` preservation, measure-set analyticity, and
  Borel-kernel integration preservation.
- **Layer 4 (§§4.1–4.3):** Semianalytic `ε`-optimal and exact universally measurable selection
  (Bertsekas–Shreve Prop. 7.50) with `bellmanInf`, `IsInfCompact` and compact-action exact Borel
  selection (Bertsekas–Shreve Prop. 7.33), open-domain upper semicontinuous `ε`-optimal Borel
  selection (Bertsekas–Shreve Prop. 7.34), and universal Sainte-Beuve–Aumann selection with
  Castaing representations.
- **Layer 5 (§§5.1–5.3):** `IsSuslinTopSpace`, `IsLusinTopSpace`, `AnalyticMeasurableSpace`,
  `IsBlackwellSpace`, `IsStronglyBlackwellSpace`, `SameMeasurableAtoms`, `IsAtomSaturated`,
  Souslin image preservation, Blackwell and Mackey–Blackwell theorems, codomain-unrestricted
  quotient factorization, Borel graph theorems, and Sainte-Beuve selection into analytic targets.

**Not owned here.**

- **Already in Tau Ceti:** All probability-measure, analytic-set, capacitability, projection,
  Kuratowski–Ryll-Nardzewski, Jankov–von Neumann, and kernel suppliers listed in
  [Exact supplier contracts](#exact-supplier-contracts), plus Souslin's operation
  (`TauCeti.souslinOperation`), are consumed directly without duplication.
- **Real-analytic geometry:** `TauCeti.IsSemianalytic` in
  `TauCeti.Geometry.RealAnalytic.Semianalytic.Basic` is an unrelated real-analytic geometric notion
  and is out of scope.
- **Neighboring roadmaps:** [OptimalTransport](../OptimalTransport/README.md) owns couplings,
  Kantorovich duality, and Wasserstein geometry;
  [GeneralTheoryOfProcesses](../GeneralTheoryOfProcesses/README.md) owns continuous-time filtrations,
  paving capacities, debut theorems, and the single-measure section theorem
  `IsPavingAnalytic.exists_measurable_section_*` (§1.7);
  [MarkovDecisionProcesses](../MarkovDecisionProcesses/README.md) owns countable-state MDPs and
  reinforcement learning;
  [BorelEquivalenceRelations](../BorelEquivalenceRelations/README.md) and
  [InvariantDescriptiveSetTheory](../InvariantDescriptiveSetTheory/README.md) own Borel
  reducibility, dichotomy theorems, and Polish group actions.

## Exact supplier contracts

### From Mathlib

- **Probability measures, weak convergence, Prokhorov, and Lévy–Prokhorov**
  (`Mathlib/MeasureTheory/Measure/{ProbabilityMeasure,DiracProba,FiniteMeasureProd,Portmanteau,Prokhorov,LevyProkhorovMetric}.lean`):
  `ProbabilityMeasure`, `FiniteMeasure`, `diracProba`, `continuous_diracProba`,
  `ProbabilityMeasure.continuous_map`, `ProbabilityMeasure.continuous_prod`,
  `ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`,
  `ProbabilityMeasure.continuous_integral_boundedContinuousFunction`,
  `ProbabilityMeasure.limsup_measure_closed_le_of_tendsto`,
  `ProbabilityMeasure.le_liminf_measure_open_of_tendsto`, `isTightMeasureSet_singleton`,
  `isCompact_closure_of_isTightMeasureSet`, `LevyProkhorov`,
  `LevyProkhorov.levyProkhorovDist_metricSpace_probabilityMeasure`,
  `LevyProkhorov.probabilityMeasureHomeomorph`, `isProbabilityMeasure_bind`.
- **Polish, standard Borel, and analytic foundations**
  (`Mathlib/Topology/MetricSpace/Polish.lean`,
  `Mathlib/MeasureTheory/Constructions/Polish/Basic.lean`): `PolishSpace`,
  `IsCompletelyMetrizableSpace`, `TopologicalSpace.upgradeIsCompletelyMetrizable`,
  `StandardBorelSpace`, `upgradeStandardBorel`, `eq_borel_upgradeStandardBorel`,
  `PolishSpace.exists_nat_nat_continuous_surjective`, `MeasureTheory.AnalyticSet`,
  `MeasurableSet.analyticSet`, `MeasurableSet.analyticSet_image`, `AnalyticSet.iUnion`,
  `AnalyticSet.iInter`, `AnalyticSet.image_of_continuous`, `AnalyticSet.measurablySeparable`,
  `AnalyticSet.measurableSet_of_compl`, `MeasureTheory.measurableSet_range_of_continuous_injective`.
- **Completions, trimming, measurable spaces, kernels, disintegration, and Ionescu–Tulcea**
  (`Mathlib/MeasureTheory/Measure/{NullMeasurable,Trim}.lean`,
  `Mathlib/MeasureTheory/MeasurableSpace/{Constructions,CountablyGenerated}.lean`,
  `Mathlib/Probability/Kernel/{Defs,CondDistrib,MeasurableLIntegral,Composition/Comp,Composition/CompProd,Disintegration/Basic,Disintegration/StandardBorel,Disintegration/Unique,IonescuTulcea/Maps,IonescuTulcea/PartialTraj,IonescuTulcea/Traj}.lean`,
  `Mathlib/MeasureTheory/Constructions/ProjectiveFamilyContent.lean`): `NullMeasurableSpace`,
  `NullMeasurableSet`, `NullMeasurable.measurable_of_complete`, `Measure.completion`,
  `Measure.IsComplete`, `Measure.trim`, `MeasureTheory.trim_measurableSet_eq`,
  `MeasureTheory.lintegral_trim`, `exists_isFiniteMeasure_absolutelyContinuous`, `measurableAtom`,
  `MeasurableSpace.measurableAtom_eq_countablyGeneratedAtom_natGeneratingSequence`,
  `MeasurableSpace.CountablyGenerated`, `MeasurableSpace.SeparatesPoints`,
  `MeasurableSpace.CountablySeparated`, `MeasurableSpace.mapNatBool`,
  `MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated`, `ProbabilityTheory.Kernel`,
  `IsMarkovKernel`, `IsFiniteKernel`, `IsSFiniteKernel`, `ProbabilityTheory.IsSFiniteKernel.sfinite`,
  `Kernel.comp`, `Kernel.seq`, `Measure.compProd`, `Measurable.lintegral_kernel_prod_right`,
  `ProbabilityTheory.condDistrib`, `Measure.condKernel`, `Measure.condKernel.instIsCondKernel`,
  `Measure.disintegrate`, `ProbabilityTheory.eq_condKernel_of_measure_eq_compProd`, `Kernel.traj`,
  `Kernel.trajMeasure`, `IicProdIoc`, `MeasurableEquiv.piSingleton`, `frestrictLe`, `frestrictLe₂`,
  `MeasureTheory.measurableCylinders`, `MeasureTheory.projectiveFamilyContent`,
  `MeasureTheory.AddContent.measure`.

### From Tau Ceti

- **Probability measures, weak Borel structure, and semicontinuity**
  (`TauCeti/MeasureTheory/Measure/ProbabilityMeasure/{Convex,Separable,Borel}.lean`,
  `TauCeti/MeasureTheory/Measure/{LevyProkhorovMetric,LowerSemicontinuousLintegral}.lean`):
  `MeasureTheory.ProbabilityMeasure.convexComb`,
  `MeasureTheory.ProbabilityMeasure.instSeparableSpace`,
  `MeasureTheory.ProbabilityMeasure.instSecondCountableTopology`,
  `TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace`,
  `Topology.IsInducing.borelSpace_probabilityMeasure`,
  `MeasureTheory.Measure.levyProkhorovEDist_map_le_of_edist_le`,
  `TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure`.
- **Analytic closure, capacitability, graph theorem, projection, selection, and uniformization**
  (`TauCeti/MeasureTheory/Constructions/Polish/{Analytic,Capacitability,Graph}.lean`,
  `TauCeti/MeasureTheory/MeasurableSpace/{Analytic,CountablyGenerated,Projection,Selection,Uniformization}.lean`):
  `MeasureTheory.AnalyticSet.inter`, `MeasureTheory.AnalyticSet.union`,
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
- **Kernels, disintegration, and Ionescu–Tulcea**
  (`TauCeti/Probability/Kernel/{ProbabilityMeasure,Disintegration/SigmaFinite,IonescuTulcea/Traj}.lean`):
  `ProbabilityTheory.Kernel.probabilityMeasure`,
  `ProbabilityTheory.Kernel.probabilityMeasure_toMeasure`,
  `ProbabilityTheory.Kernel.measurable_probabilityMeasure`, `TauCeti.Probability.samplingKernel`,
  `MeasureTheory.Measure.sigmaFiniteCondKernel`, `ProbabilityTheory.Kernel.eq_trajMeasure`.

## References

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete-Time Case*,
  Mathematics in Science and Engineering, vol. 139, Academic Press, New York, 1978 (reprinted by
  Athena Scientific, Belmont, MA, 1996). Used: Ch. 7 — Prop. 7.20, p. 127; Lem. 7.21, p. 129;
  Prop. 7.23, p. 131; Prop. 7.27 and Cor. 7.27.2, pp. 139–142; Prop. 7.29, p. 144; Prop. 7.30,
  p. 145; §7.4.4, pp. 146–147; Prop. 7.31, p. 148; Prop. 7.33, pp. 153–154; Prop. 7.34, p. 155;
  Def. 7.18, pp. 164–165; Lems. 7.26–7.27, p. 165; Prop. 7.42 and Cor. 7.42.1, pp. 165–166;
  Def. 7.19, Prop. 7.43, and Prop. 7.44, p. 166; Lem. 7.28 and Prop. 7.45, pp. 167–168;
  Prop. 7.46, pp. 168–169; §7.7, pp. 169–170; Def. 7.21 and Lem. 7.30, pp. 177–178; Prop. 7.47,
  p. 179; Prop. 7.48, pp. 180–182; Prop. 7.50, pp. 184–186; Ch. 8, §8.2.
- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, New York, 1999. Used: §6,
  Thm. 6.8, pp. 72–74.
- D. Blackwell, *On a class of probability spaces*, Proceedings of the Third Berkeley Symposium on
  Mathematical Statistics and Probability (1954–1955), vol. II, University of California Press,
  Berkeley, 1956, pp. 1–6. Used: Thms. 1, 4, and 5, pp. 2–5.
- V. I. Bogachev, *Measure Theory*, vol. II, Springer, Berlin, 2007. Used: §6.6, pp. 24–30; §6.7,
  Thm. 6.7.4, p. 32.
- C. Castaing and M. Valadier, *Convex Analysis and Measurable Multifunctions*, Lecture Notes in
  Mathematics, vol. 580, Springer-Verlag, Berlin, 1977. Used: Ch. III, Thm. III.9, p. 67, and
  Thm. III.22, p. 74.
- D. L. Cohn, *Measure Theory*, 2nd ed., Birkhäuser Advanced Texts, Birkhäuser / Springer, New
  York, 2013. Used: §8.4 (Thm. 8.4.1, Prop. 8.4.4), pp. 269–273; §8.5 (Thm. 8.5.3), p. 277; §8.6
  (Thm. 8.6.7), pp. 281–287; §10.4, pp. 348–354.
- C. Dellacherie and P.-A. Meyer, *Probabilities and Potential*, North-Holland Mathematics Studies,
  vol. 29, North-Holland, Amsterdam, 1978. Used: Ch. III, §§16–23 (Def. 16, Thm. 18, Def. 20,
  Thms. 21–22), pp. 58–61; §§24–28 (Def. 24, Thms. 26–28), pp. 62–64.
- E. A. Feinberg, P. O. Kasyanov, and N. V. Zadoianchuk, *Average cost Markov decision processes
  with weakly continuous transition probabilities*, Mathematics of Operations Research **37**
  (2012), no. 4, 591–607. Used: Thm. 2.1, pp. 594–595.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, Cham, 2021. Used: Ch. 8,
  Thm. 8.5.
- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics, vol. 156,
  Springer-Verlag, New York, 1995. Used: Thm. 17.20, p. 110; Thm. 17.23, p. 111; Thm. 29.26,
  p. 232; Ex. 37.3, p. 313.
- A. Maitra, *Coanalytic sets that are not Blackwell spaces*, Fundamenta Mathematicae **67**
  (1970), 251–254. Used: main counterexample and graph characterization, pp. 251–253.
- M.-F. Sainte-Beuve, *On the extension of von Neumann–Aumann's theorem*, Journal of Functional
  Analysis **17** (1974), no. 1, 112–129. Used: Thm. 3, p. 119; Thm. 4, p. 121.
- L. Schwartz, *Radon Measures on Arbitrary Topological Spaces and Cylindrical Measures*, Oxford
  University Press, London, 1973. Used: Part I, Ch. II, §§1–2, pp. 94–105.
- S. M. Srivastava, *A Course on Borel Sets*, Graduate Texts in Mathematics, vol. 180,
  Springer-Verlag, New York, 1998. Used: §3.3, Def. 3.3.7, p. 102; §4.2, pp. 136–142.
