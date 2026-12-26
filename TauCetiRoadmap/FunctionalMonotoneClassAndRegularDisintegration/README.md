# Roadmap: functional monotone class theorems, completed products, Vitali–Hahn–Saks and regular disintegration

**Summary.** This roadmap specifies functional monotone class theorems, completed product integration, Vitali–Hahn–Saks and σ-finite Dunford–Pettis compactness, and regular conditional probabilities and disintegrations beyond standard Borel spaces.

Headline theorems:

- *Functional monotone class theorems.* A real vector space of functions containing 1 and closed under bounded nonnegative increasing pointwise limits is closed under uniform limits. If it contains the indicators of a π-system or a multiplicative class of bounded real functions, it contains all bounded functions measurable for the generated σ-algebra; on a pseudometric space, bounded continuous functions generate all bounded Borel functions. Global and localized monotone cones capture all measurable nonnegative extended-real functions, yielding uniqueness and measurability induction principles for measures, products, finite kernels, conditional expectations, and predictable processes.
- *Completed product measures and completed Fubini–Tonelli.* The product of completed σ-algebras lies inside the completion of the product σ-algebra; for an s-finite second factor, both product measures agree on all subsets and share the same completion. On the Lebesgue plane this inclusion is strict, witnessed by a vertical slice carrying a Vitali set. For s-finite factors, completed Tonelli (for nonnegative extended-real functions) and completed Bochner Fubini (for integrable functions with separable range or second-countable target) give almost-everywhere slice measurability, completed-first-factor measurability of the inner integral, and equality with both iterated completed integrals.
- *Vitali–Hahn–Saks and σ-finite Dunford–Pettis compactness.* The symmetric-difference space of finite-measure sets is complete and Baire for every measure. Any setwise Cauchy sequence of Banach-valued finite-variation measures (including all real or complex vector measures) absolutely continuous with respect to an arbitrary reference measure is uniformly absolutely continuous and converges setwise to a countably additive measure; without a reference measure, setwise convergent sequences satisfy uniform countable additivity along decreasing sequences with empty intersection (Nikodým convergence), and setwise bounded scalar families have uniformly bounded variation (Nikodým boundedness). For any measure, a subset of scalar L¹ is relatively weakly compact if and only if it is norm bounded, uniformly integrable, and uniformly tight outside sets of finite measure; every weakly Cauchy sequence in L¹ converges weakly, and on a σ-finite measure weak convergence to a limit is equivalent to setwise Cauchy convergence of integrals on all measurable sets.
- *Regular conditional probabilities and disintegrations beyond standard Borel spaces.* Every nonzero finite measure space admits a lower density and a positive linear lifting of L∞ into null-measurable representatives. On any nonempty Suslin Hausdorff Borel space, Choquet capacitability makes every finite Borel measure Radon and supported on a σ-compact standard Borel carrier, giving an uncompleted almost-everywhere unique Radon disintegration over any σ-finite base. More generally, for finite joint measures with Radon or compact-approximable second marginal on a nonempty fiber space, Pachl's theorem gives Radon and compact-approximable disintegrations over the completed base without metrizability, descending with almost-everywhere uniqueness when the fiber σ-algebra is countably generated (uniqueness fails without countable generation). Regular conditional probabilities given countably generated sub-σ-algebras are almost everywhere proper and concentrate on atoms, whereas none is almost everywhere proper for Lebesgue measure given the countable-cocountable σ-algebra on the unit interval.

Mathlib supplies the set-level π-λ theorem, uncompleted product integration, spaces of measured sets, vector measures, uniform integrability, and standard Borel disintegration. Tau Ceti supplies finite-measure Dunford–Pettis compactness (from [BanachSpaceTheory](../BanachSpaceTheory/README.md)), finite-measure symmetric-difference spaces and completion invariance (from [BochnerSpaces](../BochnerSpaces/README.md)), Choquet capacitability, and σ-finite standard Borel disintegration. This roadmap feeds [GeneralTheoryOfProcesses](../GeneralTheoryOfProcesses/README.md) and [SemimartingaleIntegration](../SemimartingaleIntegration/README.md) with functional monotone class inductions, completed product integration, and σ-finite weak compactness in L¹, and supplies Radon and Suslin conditional distributions beyond standard Borel spaces.

The four layers are independent tracks: Layer 1 develops bounded, multiplicative, and conical monotone class theorems and induction principles; Layer 2 compares completed products and proves completed Tonelli and Bochner Fubini; Layer 3 proves completeness of measured sets, Vitali–Hahn–Saks and Nikodým theorems, and general-measure Dunford–Pettis compactness and weak sequential completeness of L¹; Layer 4 develops Suslin Radon regularity, positive linear liftings, Pachl and Suslin disintegrations, properness on countably generated sub-σ-algebras, and conditional distributions.

## Conventions

- **Measurable spaces and completions.** For `μ : Measure α`, its completion is Mathlib's `μ.completion : Measure (NullMeasurableSpace α μ)` on `NullMeasurableSpace.instMeasurableSpace (μ := μ)` (whose measurable sets are `NullMeasurableSet s μ`). Whenever two σ-algebras on the same carrier interact (such as `m ≤ m₀` or `completionProdMeasurableSpace μ ν ≤ prodCompletionMeasurableSpace μ ν`), explicit `MeasurableSpace` parameters, `@`-qualified predicates/kernels, and `Measure[m₀]` prevent instance shadowing.
- **Scalar fields and vector measures.** Real and complex vector-measure and `L¹` statements are stated over `[RCLike 𝕜]`, covering Mathlib's `SignedMeasure α` (`𝕜 = ℝ`) and `ComplexMeasure α` (`𝕜 = ℂ`), while Baire-category and Vitali–Hahn–Saks cores are formulated for general normed groups `[NormedAddCommGroup E]`. Total variation is Mathlib's `VectorMeasure.variation` (finite for scalar measures via Tau Ceti's `VectorMeasure.isFiniteMeasure_variation`), and absolute continuity against a positive measure `lam` is `ν ≪ᵥ lam.toENNRealVectorMeasure` (or `ν.variation ≪ lam`).
- **Weak compactness in `L¹`.** Relative weak compactness in scalar `L¹(μ)` is `IsCompact (closure (toWeakSpace 𝕜 (Lp 𝕜 1 μ) '' A))`, matching Tau Ceti's `WeakCompact.lean`. Uniform integrability uses Mathlib's `UnifIntegrable` and `UniformIntegrable` at exponent `1`.
- **Topological regularity and kernels.** A finite Radon measure on a Hausdorff space with measurable open sets uses Mathlib's `[ν.InnerRegularCompactLTTop]` (equivalent to `[ν.InnerRegular]` for finite measures). Suslin Hausdorff spaces use Mathlib's `AnalyticSet (Set.univ : Set Y)` with `[T2Space Y] [BorelSpace Y]`. Disintegrations use Mathlib's `ProbabilityTheory.Kernel`, `IsMarkovKernel`, and `Measure.IsCondKernel`.
- **Prototyped signatures.** Suggested Lean signatures for all layers live in [Suggested.lean](Suggested.lean).

## Layer 1: Functional monotone class theorems

### 1.1 Bounded monotone function classes and the π-system theorem

Bounded real-valued functional monotone class theory (Dellacherie–Meyer, Ch. I, §§I.19–I.22) over Mathlib's set-level π-λ theorem (Cohn §1.6, Theorem 1.6.2).

**Definitions.**
- `IsBoundedMonotoneClass` for `H : Set (X → ℝ)`: a real vector space of functions containing `1` (`one_mem`, `add_mem`, `smul_mem`) closed under bounded nonnegative monotone increasing pointwise limits (`monotone_limit_mem`). Uniform-limit closure is proved, not a field.
- `generatedBoundedMonotoneClass`: the intersection of all bounded monotone classes containing `S : Set (X → ℝ)`.

**Targets.**
1. Vector-space closure lemmas `IsBoundedMonotoneClass.zero_mem`, `IsBoundedMonotoneClass.const_mem`, `IsBoundedMonotoneClass.neg_mem`, `IsBoundedMonotoneClass.sub_mem`, and `IsBoundedMonotoneClass.sum_mem`, together with `isBoundedMonotoneClass_generated` and `isBoundedMonotoneClass_of_bounded_tendsto`.
2. `IsBoundedMonotoneClass.mem_of_tendstoUniformly`: every bounded monotone class is closed under uniform limits (`TendstoUniformly`). Proof route: extract a subsequence `(f (k n))` with `|f (k n) x - g x| ≤ 4⁻ⁿ`, then apply `monotone_limit_mem` to the bounded nonnegative increasing sequence `u n x = f (k n) x - f (k 0) x - 2 · 4⁻ⁿ + 4` converging pointwise to `g x - f (k 0) x + 4`.
3. `IsBoundedMonotoneClass.mem_of_monotone_bounded` and `IsBoundedMonotoneClass.mem_of_antitone_bounded`: closure under arbitrary bounded increasing and decreasing pointwise limits by shifting and negating.
4. `IsBoundedMonotoneClass.mem_of_measurable_bounded` and the `@[elab_as_elim]` eliminator `measurable_bounded_piSystem_induction`: **bounded π-system functional monotone class theorem**. If `IsPiSystem C`, `IsBoundedMonotoneClass H`, and `s.indicator 1 ∈ H` for all `s ∈ C`, then every bounded `generateFrom C`-measurable `f : X → ℝ` lies in `H` (with `measurable_bounded_piSystem_induction` carrying `Measurable[m]` and boundedness into every closure step). Proof route: apply Mathlib's `MeasurableSpace.induction_on_inter` to `{s | s.indicator 1 ∈ H}`, pass to simple functions by linearity, shift bounded `f` to `f + M ≥ 0`, and approximate uniformly from below by dyadic simple functions.
5. `IsBoundedMonotoneClass.mem_complex_of_measurable_bounded` and `IsBoundedMonotoneClass.mem_boundedBorelFunction_of_isPiSystem`: complex-valued corollary and specialization to `TauCeti.BoundedBorelFunction` via real and imaginary parts.

*Needs:* Mathlib `IsPiSystem`, `MeasurableSpace.induction_on_inter`, `MeasureTheory.SimpleFunc`, `TendstoUniformly`; Tau Ceti `TauCeti.BoundedBorelFunction`, `TauCeti.BoundedBorelFunction.indicator`.

**Checks.**
- Dropping `one_mem` breaks the theorem: on `Bool`, `{f : Bool → ℝ | f true = 0}` is a vector space closed under all bounded pointwise limits containing the indicator of the π-system `{{false}}` (which generates `⊤`), yet misses `1`.
- Restricting `IsBoundedMonotoneClass.mem_of_measurable_bounded` to indicator functions recovers `MeasurableSpace.induction_on_inter` for predicates stated via indicator membership.

### 1.2 Multiplicative functional monotone class theorem

Multiplicative functional monotone class theorem (Dellacherie–Meyer, Ch. I, Theorems I.21–I.22), replacing a generating π-system of sets by a multiplicative class of bounded real functions.

**Definitions.**
- `IsMultiplicativeClass` for `M : Set (X → ℝ)`: every element of `M` is uniformly bounded (`bounded`), and `M` is closed under pointwise multiplication (`mul_mem`). Constants need not belong to `M`.
- `generateFromFunctions`: the σ-algebra `⨆ f ∈ M, MeasurableSpace.comap f inferInstance` generated by any family `M : Set (X → β)` into a measurable space `β`.

**Targets.**
1. Lattice API for `generateFromFunctions`: `measurable_of_mem_generateFromFunctions`, `generateFromFunctions_le_iff`, `generateFromFunctions_mono`, `generateFromFunctions_empty`, and `generateFromFunctions_image_indicator` (identifying `generateFromFunctions` of unit indicators of `C` with `MeasurableSpace.generateFrom C`).
2. `generatedBoundedMonotoneClass_mul_mem`: if `IsMultiplicativeClass M`, then `generatedBoundedMonotoneClass M` is closed under pointwise multiplication. Proof route: every function in `H₁ = generatedBoundedMonotoneClass M` is bounded (bounded functions form a bounded monotone class containing `M`); shift `g ∈ M` by `c ≥ 0` so `g + c ≥ 0` (making `{f | f * (g + c) ∈ H₁}` a bounded monotone class containing `M`), deduce `f * g ∈ H₁` for `f ∈ H₁, g ∈ M`, and repeat the shift for `f ∈ H₁`.
3. `generatedBoundedMonotoneClass_abs_mem`: if `IsMultiplicativeClass M`, then `generatedBoundedMonotoneClass M` is closed under pointwise `|·|`, by Weierstrass polynomial approximation of `t ↦ |t|` on `[-C, C]` together with `generatedBoundedMonotoneClass_mul_mem` and `IsBoundedMonotoneClass.mem_of_tendstoUniformly`.
4. `IsBoundedMonotoneClass.mem_of_multiplicativeClass` and the `@[elab_as_elim]` eliminator `measurable_bounded_mul_induction`: **multiplicative functional monotone class theorem**. If `IsMultiplicativeClass M`, `IsBoundedMonotoneClass H`, and `M ⊆ H`, then `H` contains every bounded `generateFromFunctions M`-measurable `f : X → ℝ`. Proof route: `{s | s.indicator 1 ∈ H₁}` is a σ-algebra by multiplication and monotone limits, and contains `{x | c < f x}` for every `f ∈ M` via `min (n · max (f - c) 0) 1 ↑ 1_{f > c}`; apply `IsBoundedMonotoneClass.mem_of_measurable_bounded`.
5. `IsBoundedMonotoneClass.mem_of_boundedContinuousFunction`: on `[PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]`, any bounded monotone class containing all bounded continuous real functions (`BoundedContinuousFunction X ℝ`) contains all bounded Borel measurable real functions, using `x ↦ min (Metric.infDist x F) 1` to generate closed sets.

*Needs:* §1.1; Mathlib `Polynomial` Weierstrass approximation, `BoundedContinuousFunction`, `Metric.infDist`, `BorelSpace`.

**Checks.**
- Dropping `mul_mem` breaks the theorem: on `Set.Icc (0 : ℝ) 1`, `{id}` generates the Borel σ-algebra, yet the affine space `{a + b · id | a, b : ℝ}` is a bounded monotone class containing `{id}` that misses `fun x ↦ x ^ 2`.
- On `ℝ`, applying `IsBoundedMonotoneClass.mem_of_boundedContinuousFunction` to `generatedBoundedMonotoneClass (Set.range (fun f : BoundedContinuousFunction ℝ ℝ ↦ (f : ℝ → ℝ)))` (with `{f | Measurable f}` giving the reverse inclusion) shows the smallest bounded monotone class over `C_b(ℝ, ℝ)` equals the bounded Borel functions.

### 1.3 Conical `ℝ≥0∞`-valued monotone class theorem

Global and localized (σ-finite) conical `ℝ≥0∞`-valued monotone class theorems (Dellacherie–Meyer, Ch. I, §§I.19–I.22).

**Definitions.**
- `IsMonotoneCone` for `K : Set (X → ℝ≥0∞)`: contains `1`, closed under addition, `ℝ≥0`-scaling, unit complementation `1 - f` for `[0, 1]`-valued members (`sub_one_mem`), and countable monotone suprema (`iSup_mem`).
- `IsLocalizedMonotoneCone` for a spanning sequence `A : ℕ → Set X` and `K : Set (X → ℝ≥0∞)`: contains `0`, closed under addition, `ℝ≥0`-scaling, countable monotone suprema, and proper subtraction `g - f` whenever `f ≤ g ≤ (A n).indicator 1` for some `n`. This handles σ-finite measures and s-finite kernels where `∫⁻ 1 = ∞` prevents global subtraction.

**Targets.**
1. `IsMonotoneCone.zero_mem` and `IsMonotoneCone.ennreal_smul_mem`: every monotone cone contains `0` and is closed under scaling by arbitrary `c : ℝ≥0∞`, including `∞` (approximated monotonically by `(n : ℝ≥0)`).
2. `IsMonotoneCone.mem_of_measurable` and the `@[elab_as_elim]` eliminator `measurable_ennreal_piSystem_induction`: **global conical monotone class theorem**. If `IsPiSystem C`, `IsMonotoneCone K`, and `s.indicator 1 ∈ K` for all `s ∈ C`, then every `generateFrom C`-measurable `f : X → ℝ≥0∞` (including unbounded and `∞`-valued functions) belongs to `K`. Proof route: `MeasurableSpace.induction_on_inter` yields all `generateFrom C`-measurable indicators (with complementation via `sub_one_mem`), `IsMonotoneCone.ennreal_smul_mem` supplies `c • 1_s`, and `Measurable.ennreal_induction` concludes.
3. `IsLocalizedMonotoneCone.mem_of_measurable`: **localized (σ-finite) conical monotone class theorem**. If `IsPiSystem C`, `∀ n, A n ∈ C`, `⋃ n, A n = Set.univ`, `IsLocalizedMonotoneCone A K`, and `s.indicator 1 ∈ K` for all `s ∈ C`, then every `generateFrom C`-measurable `f : X → ℝ≥0∞` belongs to `K`. Proof route: for each `n`, apply `MeasurableSpace.induction_on_inter` to `{s | (s ∩ A n).indicator 1 ∈ K}`, disjointify `B n = A n \ ⋃ k < n, A k` using localized subtraction on `A n`, sum disjoint pieces via `iSup_mem`, and finish by `Measurable.ennreal_induction`.
4. `IsMonotoneCone.mem_of_multiplicativeClass`: if `IsMultiplicativeClass M` consists of nonnegative bounded functions and `ENNReal.ofReal ∘ f ∈ K` for all `f ∈ M`, then `K` contains every `generateFromFunctions M`-measurable `g : X → ℝ≥0∞`. Proof route: apply §1.2 to `H = {f | ∃ C ≥ 0, (∀ x, |f x| ≤ C) ∧ ofReal ∘ (f + C) ∈ K ∧ ofReal ∘ (C - f) ∈ K}`, using the double-reflection identity `f = C · (1 - (C - f) / C)` from `sub_one_mem` to recover `ofReal ∘ f ∈ K` for nonnegative `f ∈ H`, then conclude by `Measurable.ennreal_induction`.

*Needs:* §1.1, §1.2; Mathlib `IsPiSystem`, `MeasurableSpace.induction_on_inter`, `Measurable.ennreal_induction`.

**Checks.**
- Dropping `sub_one_mem` breaks `IsMonotoneCone.mem_of_measurable`: on `Bool` with `C = {{false}, Set.univ}`, `K = {f : Bool → ℝ≥0∞ | f true ≤ f false}` contains `1` and all indicators of `C` and is closed under `+`, `ℝ≥0`-scaling, and countable `⨆`, yet misses `{true}.indicator 1`.
- On `(ℝ, volume)` with `C = {Ioc a b | a ≤ b}` and `A n = Ioc (-n : ℝ) n`, `K = {f | ∫⁻ f ∂μ = ∫⁻ f ∂ν}` satisfies `IsLocalizedMonotoneCone A K` whenever `μ` and `ν` agree on `C` and are finite on each `A n`, even though `∫⁻ 1 ∂μ = ∞` violates global `sub_one_mem`.

### 1.4 Application templates: measures, products, kernels, conditional expectations and processes

Uniqueness and measurability corollaries of §§1.1–1.3.

**Targets.**
1. `measure_eq_of_integral_eq_on_mulClass` and `measure_ext_of_sigmaFinite_integral_eq_of_mul`: two finite measures of equal total mass whose integrals agree on a generating multiplicative class `M` are equal; more generally, if `w : α → ℝ` is strictly positive, measurable, and integrable against both `μ` and `ν` (without assuming `w` bounded), then equality of `∫ w` and `∫ f * w` across `f ∈ M` implies `μ = ν` by weighting to finite measures `withDensity (ofReal ∘ w)`.
2. `measure_prod_eq_of_integral_mul`: two finite measures `ρ₁, ρ₂` on `α × β` of equal total mass whose integrals agree on all elementary products `(x, y) ↦ f x * g y` of bounded measurable functions are equal.
3. `lintegral_eq_of_eq_on_piSystem_spanning`: two measures agreeing and finite on a countable spanning sequence `A n ∈ C` inside a generating π-system `C` have equal Lebesgue integrals on every measurable `f : α → ℝ≥0∞`.
4. `kernel_eq_of_integral_eq_on_mulClass`: two finite kernels `κ, η : Kernel α β` with matching total mass `κ a Set.univ = η a Set.univ` whose integrals agree pointwise on a generating multiplicative class `M` are equal.
5. `condExp_ae_eq_of_integral_mul_eq_on_mulClass`: for a finite measure `μ : Measure[m₀] Ω` and `m ≤ m₀` generated by a multiplicative class `M`, integrable `X, Y : Ω → ℝ` satisfy `μ[X | m] =ᵐ[μ] μ[Y | m]` whenever `∫ X ∂μ = ∫ Y ∂μ` and `∫ g * X ∂μ = ∫ g * Y ∂μ` for every `g ∈ M`.
6. `measurable_integral_kernel_of_mulClass`: for a finite kernel `κ : Kernel α β` and any sub-σ-algebra `m ≤ mα.prod mβ` generated by a multiplicative class `M`, `a ↦ ∫ b, f (a, b) ∂κ a` is measurable for every bounded `m`-measurable `f` as soon as it is measurable for every `f ∈ M`.
7. `predictable_bounded_induction` and `predictable_bounded_Ioc_induction`: `@[elab_as_elim]` bounded-monotone-class induction eliminators for `Filtration.predictable` on `ι × Ω` from `{⊥} ×ˢ A` and `Ioi s ×ˢ A` (for any `[LinearOrder ι] [OrderBot ι]`), and from bounded predictable rectangles `{⊥} ×ˢ A` and `Ioc s t ×ˢ A` whenever `[(atTop : Filter ι).IsCountablyGenerated]` (via Tau Ceti's `Filtration.isPiSystem_elementarySets` and `Filtration.predictable_eq_generateFrom_elementarySets`).

*Needs:* §§1.1–1.3; Mathlib `MeasureTheory.Measure`, `ProbabilityTheory.Kernel`, `MeasureTheory.condExp`, `MeasureTheory.Filtration.predictable`, `MeasureTheory.tendsto_integral_of_dominated_convergence`, `generateFrom_prod`, `isPiSystem_prod`; Tau Ceti `MeasureTheory.Filtration.isPiSystem_elementarySets`, `MeasureTheory.Filtration.predictable_eq_generateFrom_elementarySets`.

**Checks.**
- On `ℝ × ℝ`, `measure_prod_eq_of_integral_mul` combined with `IsBoundedMonotoneClass.mem_of_boundedContinuousFunction` shows two probability measures agree whenever they integrate `f x * g y` identically for all `f, g ∈ C_b(ℝ, ℝ)`.
- Countable cofinality `[(atTop : Filter ι).IsCountablyGenerated]` cannot be dropped from `predictable_bounded_Ioc_induction`: on the first uncountable ordinal `ω₁`, every countable union of bounded intervals `Ioc s t` is bounded above and cannot recover `Ioi ⊥`.

## Layer 2: Completed product measures and completed Fubini–Tonelli

### 2.1 Comparing the product of completions and the completion of the product

Compare `μ.completion.prod ν.completion` and `(μ.prod ν).completion` (Folland, §2.6, Theorem 2.39; Cohn §5.2).

**Definitions.**
- `prodCompletionMeasurableSpace`: the completed product σ-algebra `(ℱ ⊗ 𝒢)_{μ × ν}` on `α × β`, defined as `NullMeasurableSpace.instMeasurableSpace (μ := μ.prod ν)`.
- `completionProdMeasurableSpace`: the product of the completed σ-algebras `ℱ_μ ⊗ 𝒢_ν` on `α × β`.
- `toCompletionProd`: the identity map `NullMeasurableSpace (α × β) (μ.prod ν) → NullMeasurableSpace α μ × NullMeasurableSpace β ν`.

**Targets.**
1. `sigmaFinite_completion` and `sFinite_completion`: completing a σ-finite (respectively s-finite) measure preserves `SigmaFinite` (respectively `SFinite`).
2. `completionProdMeasurableSpace_le_prodCompletionMeasurableSpace` and `measurable_toCompletionProd`: for arbitrary measures `μ` and `ν`, `ℱ_μ ⊗ 𝒢_ν ≤ (ℱ ⊗ 𝒢)_{μ × ν}` and `toCompletionProd μ ν` is measurable. Proof route: if `A =ᵐ[μ] A₀` and `B =ᵐ[ν] B₀` with `A₀, B₀` measurable, then `(A ×ˢ B) ∆ (A₀ ×ˢ B₀)` is covered by measurable strips `(toMeasurable μ (A ∆ A₀)) ×ˢ univ` and `univ ×ˢ (toMeasurable ν (B ∆ B₀))`, both of `(μ.prod ν)`-measure zero.
3. `measurePreserving_toCompletionProd`, `prod_completion_apply_eq_prod`, and `nullMeasurableSet_prod_completion_iff`: assuming only `[SFinite ν]`, `toCompletionProd μ ν` is measure-preserving from `(μ.prod ν).completion` to `μ.completion.prod ν.completion`, the two product measures agree as outer measures on every subset `s : Set (α × β)`, and they share the same null-measurable sets (so completing `μ.completion.prod ν.completion` yields `(μ.prod ν).completion`).
4. `completionProdMeasurableSpace_lt_of_not_nullMeasurableSet`: whenever `μ` admits a non-null-measurable set `V` and `ν` admits a nonempty null set `B`, `V ×ˢ B` is `(μ.prod ν)`-null (hence in `prodCompletionMeasurableSpace μ ν`) yet fails to lie in `completionProdMeasurableSpace μ ν` because its horizontal section at any `b ∈ B` is `V`.
5. `exists_not_nullMeasurableSet_volume_real`, `not_isComplete_volume_completion_prod`, and `completionProdMeasurableSpace_lt_prodCompletionMeasurableSpace_real`: constructing a Vitali set `V ⊆ [0, 1]` yields that `volume.completion.prod volume.completion` is not complete and `ℒ(ℝ) ⊗ ℒ(ℝ) < (ℬ(ℝ) ⊗ ℬ(ℝ))_{vol × vol}` is strict.

*Needs:* Mathlib `MeasureTheory.NullMeasurableSet`, `MeasureTheory.Measure.completion`, `MeasureTheory.Measure.prod`, `MeasureTheory.MeasurePreserving`; Tau Ceti `MeasureTheory.Measure.completion.isFiniteMeasure`, `MeasureTheory.sigmaFinite_iff_of_forall_apply_eq`.

**Checks.**
- On finite discrete spaces (where every subset is measurable), `completionProdMeasurableSpace μ ν` equals `prodCompletionMeasurableSpace μ ν` and `μ.completion.prod ν.completion` is complete.
- On `ℝ × ℝ` with Lebesgue measure, `V ×ˢ {0}` and `{0} ×ˢ V` witness that `completionProdMeasurableSpace volume volume` is strictly coarser than `prodCompletionMeasurableSpace volume volume`.

### 2.2 Null sections and the completed Tonelli theorem

Completed Tonelli theorem and null-section measurability for `(μ.prod ν).completion` (Folland, Theorem 2.39, p. 68; Cohn §5.2).

**Targets.**
1. `exists_measurable_ae_eq_of_nullMeasurable`: for any `[CountablyGenerated γ]`, every `ρ`-null-measurable function `f : α → γ` agrees `ρ`-a.e. with a measurable `f₀ : α → γ`. Proof route: on the complement of a single measurable null set `N = ⋃ n, N_n` covering all symmetric differences `(f ⁻¹' B_n) ∆ A_n` along a countable generating family `(B_n)` of `γ`, `f` itself has measurable preimages of every `B_n`; replace `f` by a constant on `N` (handling empty `γ` vacuously).
2. `lintegral_completion_eq`, `integrable_completion_iff`, and `integral_completion_eq`: for any measure `μ`, completing `μ` leaves every `lintegral`, Bochner `Integrable` predicate (`[NormedAddCommGroup E]`), and Bochner `integral` (`[NormedSpace ℝ E]`, without `[CompleteSpace E]`) unchanged, via `MeasureTheory.Measure.measurePreserving_id_completion` and `TauCeti.MeasureTheory.stronglyMeasurable_nullMeasurableSpace_iff` (applied to a strongly measurable representative `g =ᵐ[μ.completion] f` using `g.isSeparable_range` and `Measure.ae_completion`).
3. `ae_measure_prodMk_left_eq_zero_of_null`, `ae_nullMeasurableSet_prodMk_left`, `nullMeasurable_measure_prodMk_left`, and `completion_prod_apply`: assuming only `[SFinite ν]`, almost every vertical section of a `(μ.prod ν)`-null set is `ν`-null, almost every vertical section of a `(μ.prod ν)`-null-measurable set `s` is `ν`-null-measurable, `x ↦ ν.completion (Prod.mk x ⁻¹' s)` is `μ`-null-measurable, and `(μ.prod ν).completion s = ∫⁻ x, ν.completion (Prod.mk x ⁻¹' s) ∂μ.completion`.
4. `NullMeasurable.ae_prodMk_left_ennreal`, `NullMeasurable.lintegral_prod_right_completion`, `lintegral_completion_prod` (`[SFinite ν]` only), and `lintegral_completion_prod_symm` (`[SFinite μ] [SFinite ν]`): **completed Tonelli theorem**. Proof route: apply `exists_measurable_ae_eq_of_nullMeasurable` (`γ = ℝ≥0∞`) to get product-measurable `g =ᵐ[μ.prod ν] f`, then combine Mathlib's `lintegral_prod` and `ae_ae_of_ae_prod` with `lintegral_completion_eq`.

*Needs:* §2.1; Mathlib `MeasureTheory.lintegral_prod`, `MeasureTheory.Measure.ae_ae_of_ae_prod`, `MeasureTheory.Measure.measure_prod_null`, `MeasurableSpace.CountablyGenerated`; Tau Ceti `TauCeti.MeasureTheory.stronglyMeasurable_nullMeasurableSpace_iff`, `MeasureTheory.Measure.measurePreserving_id_completion`, `MeasureTheory.Measure.ae_ae_snd_of_ae_prod`.

**Checks.**
- Slice measurability holds only `μ`-a.e., not everywhere: for a Vitali set `V ⊆ ℝ`, `f = ({0} ×ˢ V).indicator 1` is `NullMeasurable` for `volume.prod volume` with completed integral `0`, yet `y ↦ f (0, y) = V.indicator 1 y` is not `volume`-null-measurable.
- Dropping `[SFinite μ]` breaks `lintegral_completion_prod_symm` (while `lintegral_completion_prod` holds under `[SFinite ν]` alone): with `μ = Measure.count` and `ν = volume` on `ℝ`, the diagonal has `∫⁻ x, ν {x} ∂μ = 0` while `∫⁻ y, μ {y} ∂ν = ∞`.

### 2.3 Completed Fubini theorem for Bochner integrals

Completed Fubini theorem for Bochner integrals (Folland, Theorem 2.39, p. 68; Cohn §5.2).

**Targets.**
1. `StronglyMeasurable.ae_prodMk_left_completion` and `StronglyMeasurable.integral_prod_right_completion`: for an arbitrary `[NormedAddCommGroup E] [NormedSpace ℝ E]`, `[SFinite ν]`, and `f : NullMeasurableSpace (α × β) (μ.prod ν) → E` strongly measurable (hence with separable range), almost every slice `y ↦ f (x, y)` is strongly measurable on `NullMeasurableSpace β ν`, and `x ↦ ∫ y, f (x, y) ∂ν.completion` is strongly measurable on `NullMeasurableSpace α μ` (since Bochner integrals of functions into a closed separable subspace remain in that subspace, and Tau Ceti's `stronglyMeasurable_nullMeasurableSpace_iff` applies inside that separable subspace).
2. `stronglyMeasurable_and_integrable_completion_integral_prod_right`: for `[SecondCountableTopology E]` and `[SFinite ν]`, `Integrable f (μ.prod ν).completion` (without pointwise `StronglyMeasurable f`) yields `μ.completion`-a.e. `StronglyMeasurable` and `Integrable` vertical slices together with `StronglyMeasurable` and `Integrable` partial integral `x ↦ ∫ y, f (x, y) ∂ν.completion`.
3. `integrable_completion_prod_iff`, `integral_completion_prod` (`[SFinite ν]` only), `integral_completion_prod_symm`, and `integral_completion_integral_swap` (`[SFinite μ] [SFinite ν]`): **completed Fubini theorem** for arbitrary real normed spaces `E`.
4. `integral_completion_prod_real`: real-valued specialization (`[SFinite ν]`) giving `μ`-a.e. `ν`-null-measurability and integrability of slices, `μ`-null-measurability of `x ↦ ∫ y, f (x, y) ∂ν.completion`, and iterated integral equality from `NullMeasurable f (μ.prod ν)` and completed-product integrability.

*Needs:* §2.2; Mathlib `MeasureTheory.integral_prod`, `MeasureTheory.integrable_prod_iff`; Tau Ceti `TauCeti.MeasureTheory.stronglyMeasurable_nullMeasurableSpace_iff`.

**Checks.**
- `[SecondCountableTopology E]` cannot be dropped from `stronglyMeasurable_and_integrable_completion_integral_prod_right`: on `[0, 1] × [0, 1]` with `volume`, `E = lp (fun _ : ℝ ↦ ℝ) 2` (orthonormal basis `(e_x)`), and the uncountable Cantor null set `C ⊆ [0, 1]`, `f (x, y) = if x ∈ C then e_x else 0` is `0` a.e. (hence `Integrable` on the completed product), yet `x ↦ ∫ y, f (x, y) ∂volume.completion` takes the non-separable uncountable discrete range `{0} ∪ {e_x | x ∈ C}` and fails `StronglyMeasurable`.
- Integrability cannot be dropped: on `(0, 1) × (0, 1)` with Lebesgue measure, `(x^2 - y^2) / (x^2 + y^2)^2` has iterated integrals `π / 4` and `-π / 4`.

## Layer 3: Vitali–Hahn–Saks theorem and σ-finite Dunford–Pettis compactness

### 3.1 Completeness and the Baire property of the space of measured sets

Completeness and Baire property of `MeasuredSets μ` and `TauCeti.FiniteMeasuredSets μ` (Cohn §4.2).

**Targets.**
1. `exists_tendsto_finiteMeasuredSets_of_tsum_edist_ne_top`: fast-Cauchy Borel–Cantelli convergence in `TauCeti.FiniteMeasuredSets μ` for an arbitrary measure `μ`: if `∑' k, edist (s k) (s (k + 1)) ≠ ∞`, then `t = limsup (fun k ↦ (s k : Set α)) atTop` has finite `μ`-measure (bounded by `μ (s 0) + ∑' k, edist (s k) (s (k + 1)) < ∞`) and `s k → t` in `TauCeti.FiniteMeasuredSets μ`.
2. `completeSpace_finiteMeasuredSets`: for an arbitrary measure `μ`, both `TauCeti.FiniteMeasuredSets μ` and `SeparationQuotient (TauCeti.FiniteMeasuredSets μ)` are complete (hence Baire spaces via `BaireSpace.of_completelyPseudoMetrizable`).
3. `completeSpace_measuredSets` and `baireSpace_measuredSets`: for `[IsFiniteMeasure μ]`, both `MeasuredSets μ` and `SeparationQuotient (MeasuredSets μ)` are complete and `BaireSpace`.
4. `uniformContinuous_vectorMeasure_measuredSets` and `uniformContinuous_scalarVectorMeasure_on_measuredSets`: every normed-group-valued vector measure `ν : VectorMeasure α E` satisfying `ε`–`δ` absolute continuity against finite `lam` (and in particular every scalar `[RCLike 𝕜]` vector measure with `ν ≪ᵥ lam.toENNRealVectorMeasure`, via Tau Ceti's `VectorMeasure.isFiniteMeasure_variation` and `Measure.AbsolutelyContinuous.exists_pos_measure_lt_of_measure_lt`) is uniformly continuous on `MeasuredSets lam`.

*Needs:* Mathlib `MeasureTheory.MeasuredSets`, `BaireSpace.of_completelyPseudoMetrizable`, `SeparationQuotient`; Tau Ceti `TauCeti.FiniteMeasuredSets`, `MeasureTheory.VectorMeasure.isFiniteMeasure_variation`, `MeasureTheory.Measure.AbsolutelyContinuous.exists_pos_measure_lt_of_measure_lt`.

**Checks.**
- On `(ℕ, Measure.count)`, `MeasuredSets count` has `edist ∅ univ = ∞` and is not a pseudometric space, whereas `TauCeti.FiniteMeasuredSets count` is a complete metric space of finite subsets.
- On `([0, 1], volume)`, taking `ν = volume.withDensityᵥ f` for `f ∈ L¹` makes `uniformContinuous_scalarVectorMeasure_on_measuredSets` recover uniform continuity of the indefinite integral `s ↦ ∫ x in s, f x`.

### 3.2 Vitali–Hahn–Saks, Nikodým convergence, and Nikodým boundedness theorems

Banach- and scalar-valued Vitali–Hahn–Saks, Nikodým convergence, and Nikodým boundedness theorems (Dellacherie–Meyer, Ch. II, II.23; Cohn Ch. 4; Dunford–Schwartz III.7.2–4, IV.9.8).

**Definitions.**
- `UniformlyAbsolutelyContinuous` for `μ : ι → VectorMeasure α E` and `lam : Measure α`: for every `ε > 0`, there exists `δ : ℝ≥0∞` with `0 < δ` such that `‖μ i s‖ ≤ ε` for all `i` and measurable `s` with `lam s ≤ δ`.
- `controlMeasure` for `μ : ℕ → VectorMeasure α E`: the finite dominating measure `Measure.sum fun n ↦ (2 ^ (n + 1) * (1 + (μ n).variation Set.univ))⁻¹ • (μ n).variation`.

**Targets.**
1. `isFiniteMeasure_controlMeasure` and `absolutelyContinuous_controlMeasure`: for any sequence of finite-variation vector measures into `[NormedAddCommGroup E]`, `controlMeasure μ` is finite (mass at most `1`), dominates every `(μ n).variation`, and satisfies `controlMeasure μ ≪ lam` whenever every `(μ n).variation ≪ lam`.
2. `uniformlyAbsolutelyContinuous_of_forall_cauchySeq_of_isFiniteMeasure` and `uniformlyAbsolutelyContinuous_of_forall_cauchySeq`: **Banach-valued Vitali–Hahn–Saks**. For finite `lam`, apply `baireSpace_measuredSets` (§3.1) to the closed sets `F_k = {s | ∀ m n ≥ k, ‖μ m s - μ n s‖ ≤ ε}`, obtain a ball `ball s₀ δ₀ ⊆ F_{k₀}`, and decompose small `t` via `s₀ ∪ t` and `s₀ \ t`; lift to arbitrary `lam` via `controlMeasure μ`.
3. `nikodym_convergence_banach`: **Banach-valued Nikodým convergence**. Any setwise Cauchy sequence of finite-variation vector measures into a complete normed group `E` converges setwise to a countably additive `VectorMeasure α E` with uniform countable additivity along decreasing `F k ↓ ∅` (without asserting `IsFiniteMeasure ν.variation`, which fails in infinite-dimensional `E`).
4. `uniformlyAbsolutelyContinuous_iff_variation`, `vitaliHahnSaks`, `nikodym_convergence`, and `tendsto_iSup_norm_of_antitone_empty`: **scalar Vitali–Hahn–Saks and Nikodým convergence** (`[RCLike 𝕜]`), where finite variation of both `μ n` and the limit `ν` holds via `VectorMeasure.isFiniteMeasure_variation`, uniform absolute continuity transfers to `(μ n).variation` via the four-quadrant estimate `ν.variation s ≤ 4 · ⨆ t ⊆ s, ‖ν t‖ₑ`, and `ν ≪ᵥ lam.toENNRealVectorMeasure` holds for arbitrary `lam`.
5. `nikodym_boundedness`: **Nikodým uniform boundedness theorem**. Any indexed family `μ : ι → VectorMeasure α 𝕜` bounded on every measurable set is uniformly bounded in total variation (`∃ C < ∞, ∀ i, (μ i).variation Set.univ ≤ C`).

*Needs:* §3.1; Mathlib `MeasureTheory.VectorMeasure`, `MeasureTheory.SignedMeasure`, `MeasureTheory.ComplexMeasure`, `MeasureTheory.VectorMeasure.variation`; Tau Ceti `MeasureTheory.VectorMeasure.isFiniteMeasure_variation`, `MeasureTheory.VectorMeasure.scalarMeasureRealPart`, `MeasureTheory.VectorMeasure.scalarMeasureImagPart`.

**Checks.**
- Finite variation of the limit fails in general Banach spaces (Dvoretzky–Rogers): on `α = ℕ` and `E = lp (fun _ : ℕ ↦ ℝ) 2`, `μ_n s = ∑_{k ∈ s, k < n} (k + 1)⁻¹ e_k` has finite variation and converges setwise on every `s ⊆ ℕ` to the countably additive vector measure `ν s = ∑'_{k ∈ s} (k + 1)⁻¹ e_k`, yet `ν.variation univ = ∑' k, (k + 1)⁻¹ = ∞`.
- Convergence on a generating algebra does not suffice: on `(ℕ, ⊤)`, `μ_n = δ_n` converges to `0` on finite and cofinite sets, yet `μ_n({2k | k : ℕ})` oscillates and uniform countable additivity fails on `F_k = Ici k`.

### 3.3 Tail tightness in `L¹` and the σ-finite Dunford–Pettis theorem

Extend Tau Ceti's finite-measure Dunford–Pettis criterion (`WeakCompact.lean`) to σ-finite and arbitrary measures by adjoining uniform tightness outside sets of finite measure (Dellacherie–Meyer, Ch. II, II.25; Dunford–Schwartz IV.8.9; Bogachev Vol. I, Theorem 4.7.18).

**Definitions.**
- `HasUniformFiniteMeasureTails` for `A : Set (Lp 𝕜 1 μ)`: for every `ε > 0`, there exists a measurable set `s` with `μ s < ∞` such that `∫ x in sᶜ, ‖(f : α → 𝕜) x‖ ∂μ ≤ ε` for every `f ∈ A`.

**Targets.**
1. `hasUniformFiniteMeasureTails_of_isFiniteMeasure`: on a finite measure space, `HasUniformFiniteMeasureTails A` holds for every `A` (with `s = Set.univ`).
2. `hasUniformFiniteMeasureTails_iff_spanningSets`: on a σ-finite measure space, assuming `UnifIntegrable (fun f : A ↦ (f : α → 𝕜)) 1 μ`, `HasUniformFiniteMeasureTails A` is equivalent to uniform tail decay along Mathlib's `spanningSets μ`: `∀ ε > 0, ∃ n, ∀ f ∈ A, ∫ x in (spanningSets μ n)ᶜ, ‖f x‖ ∂μ ≤ ε`. Proof route: given `ε > 0`, pick finite-measure `s` with tail `≤ ε / 2`, pick `δ > 0` from uniform integrability, and choose `n` with `μ (s ∩ (spanningSets μ n)ᶜ) ≤ δ` by continuity from above on `s`.
3. `isCompact_closure_toWeakSpace_iff_uniformIntegrable_and_tails`: **general Dunford–Pettis theorem**. For an arbitrary measure `μ` and `A : Set (Lp 𝕜 1 μ)`, `IsCompact (closure (toWeakSpace 𝕜 (Lp 𝕜 1 μ) '' A))` holds if and only if `UniformIntegrable (fun f : A ↦ (f : α → 𝕜)) 1 μ` and `HasUniformFiniteMeasureTails A`. Proof route: for sufficiency, restrict to a finite-measure `s` from `HasUniformFiniteMeasureTails A`, apply Tau Ceti's `Lp.isCompact_closure_toWeakSpace_of_uniformIntegrable`, push back via `TauCeti.extendByZeroRestrict`, and invoke Grothendieck's lemma (`TauCeti.isCompact_closure_toWeakSpace_of_forall_exists_isCompact`); for necessity, apply `Lp.uniformIntegrable_of_isCompact_closure_toWeakSpace` (valid for arbitrary `μ`) and derive `HasUniformFiniteMeasureTails A` via Šmulian's theorem (`TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure`) and disjoint tail-shell extraction against `MeasureTheory.tendsto_setIntegral_norm_of_pairwise_disjoint`.
4. `isCompact_closure_toWeakSpace_iff_classical_sigmaFinite`: classical `ε`–`δ` formulation for `[SigmaFinite μ]` in terms of `IsBounded A`, uniform absolute continuity of `∫ x in s, ‖f x‖ ∂μ`, and `HasUniformFiniteMeasureTails A`.

*Needs:* Mathlib `MeasureTheory.UnifIntegrable`, `MeasureTheory.UniformIntegrable`, `MeasureTheory.spanningSets`; Tau Ceti `MeasureTheory.Lp.isCompact_closure_toWeakSpace_of_uniformIntegrable`, `MeasureTheory.Lp.uniformIntegrable_of_isCompact_closure_toWeakSpace`, `TauCeti.isCompact_closure_toWeakSpace_of_forall_exists_isCompact`, `TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure`, `TauCeti.extendByZeroRestrict`, `MeasureTheory.tendsto_setIntegral_norm_of_pairwise_disjoint`.

**Checks.**
- `UnifIntegrable` cannot be dropped from `hasUniformFiniteMeasureTails_iff_spanningSets`: on `(ℝ, volume)`, since `volume (spanningSets volume n)ᶜ = ∞` for every `n`, pick measurable `E_n ⊆ (spanningSets volume n)ᶜ` with `0 < volume E_n ≤ 2⁻ⁿ`, set `S = ⋃ n, E_n` (`volume S ≤ 2 < ∞`), and let `f_n = (volume.real E_n)⁻¹ • E_n.indicator 1`; then `A = {f_n}` satisfies `HasUniformFiniteMeasureTails` (with `s = S`) and `‖f_n‖₁ = 1`, yet `∫ x in (spanningSets volume n)ᶜ, ‖f_n x‖ ∂volume = 1` for every `n`.
- On `(ℝ, volume)`, the sliding unit indicators `{1_{[n, n+1]} | n : ℕ}` are norm bounded and uniformly integrable yet fail `HasUniformFiniteMeasureTails` and have no weak cluster point.

### 3.4 Weak sequential completeness of `L¹` and weak compactness of measure families

Weak sequential completeness of `L¹(μ)` for arbitrary measures, setwise-integral weak convergence on σ-finite measures, and weak compactness of Radon–Nikodym densities (Dunford–Schwartz IV.8.6, IV.8.9–11; Bogachev Vol. I, Theorems 4.7.18, 4.7.20).

**Targets.**
1. `exists_tendsto_toWeakSpace_of_forall_cauchySeq_general`: **weak sequential completeness of `L¹(μ)` for an arbitrary measure `μ`**, generalizing Tau Ceti's finite-measure `MeasureTheory.Lp.exists_tendsto_toWeakSpace_of_forall_cauchySeq`. Proof route: every `u n ∈ L¹(μ)` has σ-finite support `S_n = {x | u n x ≠ 0}`, so `S = ⋃ n, S_n` is measurable with `SigmaFinite (μ.restrict S)`; pull `(u n)` back to `Lp 𝕜 1 (μ.restrict S)` along `MeasureTheory.LpToLpRestrictCLM`, obtain boundedness (`isBounded_range_of_forall_cauchySeq`), uniform integrability (`unifIntegrable_of_forall_cauchySeq_setIntegral`), and tail tightness along `(spanningSets (μ.restrict S) k)ᶜ ↓ ∅` via `tendsto_iSup_norm_of_antitone_empty` (§3.2), apply §3.3 and Šmulian's theorem, and push the weak limit back via `TauCeti.extendByZeroRestrict`.
2. `exists_tendsto_toWeakSpace_iff_forall_cauchySeq_setIntegral_of_sigmaFinite`: on a σ-finite measure space, a sequence `(u n)` in `Lp 𝕜 1 μ` converges weakly if and only if `∫ x in s, u n x ∂μ` is Cauchy for every measurable set `s`. Proof route: apply `vitaliHahnSaks`, `nikodym_boundedness`, and `tendsto_iSup_norm_of_antitone_empty` (§3.2) to `ν_n = μ.withDensityᵥ (u n)` to produce the limit measure `ν ≪ᵥ μ.toENNRealVectorMeasure` and its `L¹` Radon–Nikodym density `VectorMeasure.scalarRNDeriv ν μ`.
3. `tendsto_toWeakSpace_iff_forall_tendsto_setIntegral`: for `[SigmaFinite μ]`, `(u n)` converges weakly to `f` iff `IsBounded (Set.range u)` and `∫ x in s, u n x ∂μ → ∫ x in s, f x ∂μ` for every measurable set `s`, using density of simple functions in `L∞(μ)` and Tau Ceti's duality isomorphism `Lp.toDual` / `Lp.toDual_surjective` (`L¹(μ)⋆ ≅ L∞(μ)`).
4. `isCompact_closure_scalarRNDeriv_iff`: **Dunford–Pettis compactness for `L¹`-density measures**. For `[SigmaFinite μ]` and `F : Set (VectorMeasure α 𝕜)` with `∀ ν ∈ F, ν ≪ᵥ μ.toENNRealVectorMeasure`, the Radon–Nikodym densities of `F` have weakly compact closure in `Lp 𝕜 1 μ` iff `F` is uniformly bounded in total variation, satisfies `UniformlyAbsolutelyContinuous` with respect to `μ`, and is uniformly tight in variation outside sets of finite `μ`-measure.

*Needs:* §3.2, §3.3; Mathlib `MeasureTheory.LpToLpRestrictCLM`; Tau Ceti `MeasureTheory.VectorMeasure.scalarRNDeriv`, `MeasureTheory.VectorMeasure.withDensityᵥ_scalarRNDeriv`, `MeasureTheory.unifIntegrable_of_forall_cauchySeq_setIntegral`, `TauCeti.isBounded_range_of_forall_cauchySeq`, `TauCeti.tendsto_toWeakSpace_of_forall_cauchySeq_of_tendsto_subseq`, `TauCeti.extendByZeroRestrict`, `MeasureTheory.Lp.toDual`, `MeasureTheory.Lp.toDual_surjective`.

**Checks.**
- On `(ℝ, volume)`, `u_n = 1_{[n, n+1]}` has `∫_s u_n → 0` for every finite-measure set `s`, yet fails to converge on `s = Set.univ` and is not weakly Cauchy, showing that all measurable sets (not only finite-measure sets) must be tested.
- On `(ℕ, Measure.count)`, `exists_tendsto_toWeakSpace_of_forall_cauchySeq_general` recovers weak sequential completeness of `ℓ¹(ℕ)`, and on an uncountable discrete space with `Measure.count` it handles non-σ-finite `ℓ¹(I)` via countable support reduction.

## Layer 4: Regular conditional probabilities and proper disintegrations beyond standard Borel spaces

### 4.1 Compact-approximable measures, Suslin Radon regularity, and positive linear liftings

Marczewski compact-approximable measures, Schwartz's Suslin Radon regularity and σ-compact standard Borel carriers via Choquet capacitability, and the von Neumann–Maharam / Ionescu Tulcea positive linear lifting of `L∞` (Schwartz 1973, Part I, Ch. II, §3, Theorem 10; Pachl 1978, §1; Fremlin Vol. 3 §341 Theorem 341K, Vol. 4 §451; Bogachev Vol. II, §10.5, Theorem 10.5.1).

**Definitions.**
- `IsCompactClass`: Marczewski's compact class property — every countable subfamily of `K` with the finite intersection property has nonempty intersection.
- `IsCompactApproximable`: existence of a measurable compact class `K` containing `∅` and closed under finite unions such that `ν.InnerRegularWRT (· ∈ K) MeasurableSet`.
- `LowerDensity`: assigns to each measurable set `s` a `μ`-null-measurable representative `toFun s =ᵐ[μ] s` respecting `∅`, `univ`, `μ`-a.e. equality, and binary intersections.
- `PositiveLinearLifting` (for `[IsFiniteMeasure μ] [NeZero μ]`): assigns to each `f : Lp ℝ ∞ μ` a `μ`-null-measurable representative `toFun f =ᵐ[μ] f` that is linear, nonnegative on `0 ≤ f`, and sends `Lp.const ∞ μ 1` to `fun _ ↦ 1`.

**Targets.**
1. `isCompactClass_isCompact` and `isCompactApproximable_of_innerRegularCompactLTTop`: on any Hausdorff space `Y`, `{K | IsCompact K}` is a compact class, and every finite Radon measure (`[ν.InnerRegularCompactLTTop]`) on `[T2Space Y] [OpensMeasurableSpace Y]` is compact-approximable.
2. `innerRegular_and_regular_of_analyticSet_univ`: **Schwartz's Suslin Radon theorem**. On any `[T2Space Y] [MeasurableSpace Y] [BorelSpace Y]` with `AnalyticSet (Set.univ : Set Y)` (no metrizability or `StandardBorelSpace` hypothesis), every finite Borel measure `ν` is both `InnerRegular` and `Regular`. Proof route: every Borel set `B = univ ∩ B` is analytic by Tau Ceti's `AnalyticSet.inter_measurableSet`, `ν` is a Choquet capacity (`TauCeti.IsChoquetCapacity.measure`), and `TauCeti.IsChoquetCapacity.analyticSet_eq_biSup_isCompact` yields compact inner regularity (and outer open regularity via complements).
3. `exists_pairwise_disjoint_isCompact_ae_iUnion`: every finite Radon measure on `[T2Space Y] [OpensMeasurableSpace Y]` is concentrated on a countable union of pairwise disjoint compact sets.
4. `metrizableSpace_of_isCompact_of_analyticSet_univ` and `exists_sigmaCompact_standardBorel_carrier_of_innerRegular`: every compact subset `K` of a Suslin Hausdorff space is metrizable (a continuous surjection `f : (ℕ → ℕ) → Y` with countable basis `(U_n)` yields the countable closed network `{closure (f '' U_n ∩ K)}` on the compact Hausdorff space `K`, giving a countable basis and hence metrizability by Urysohn), so every finite Radon measure on a Hausdorff Borel space whose compact subsets are metrizable is concentrated on a σ-compact Borel `StandardBorelSpace` carrier `Y₀ ⊆ Y`.
5. `exists_lowerDensity` and `exists_positiveLinearLifting`: **existence of lower densities and positive linear liftings** for every `[IsFiniteMeasure μ] [NeZero μ]` via Ionescu Tulcea's transfinite Zorn extension, using Mathlib's upward martingale convergence `Integrable.tendsto_ae_condExp` and an ultrafilter limit on `ℕ` at countable limit stages, then uniform simple-function approximation to extend to `Lp ℝ ∞ μ`.

*Needs:* Mathlib `MeasureTheory.Measure.InnerRegularCompactLTTop`, `MeasureTheory.Measure.Regular`, `MeasureTheory.AnalyticSet`, `MeasureTheory.Integrable.tendsto_ae_condExp`, `Ultrafilter`, `TopologicalSpace.MetrizableSpace`; Tau Ceti `TauCeti.IsChoquetCapacity`, `TauCeti.IsChoquetCapacity.measure`, `TauCeti.IsChoquetCapacity.analyticSet_eq_biSup_isCompact`, `MeasureTheory.AnalyticSet.inter_measurableSet`.

**Checks.**
- For `μ = Measure.dirac x₀`, `toFun f x = f x₀` is a trivial `PositiveLinearLifting`, whereas for `μ = 0`, `Lp.const ∞ 0 1 = 0`, contradicting linearity against `map_one`; `[NeZero μ]` is necessary.
- On any Polish space `Y`, `AnalyticSet Set.univ` holds by `MeasurableSet.univ.analyticSet` (or `isClosed_univ.analyticSet`), so `innerRegular_and_regular_of_analyticSet_univ` recovers Radon regularity on Polish spaces without repeating metric arguments.

### 4.2 Pachl's disintegration theorem and Suslin Radon disintegrations

Pachl's Radon and compact-approximable disintegrations and uncompleted σ-finite Suslin disintegrations (Pachl 1978, Theorems 2.2, 3.5; Fremlin Vol. 4, §§452I, 452O; Bogachev Vol. II, §10.6, Theorem 10.6.6).

**Definitions.**
- `IsRadonCondKernel` for `ρ : Measure (X × Y)` and `κ : Kernel (NullMeasurableSpace X ρ.fst) Y`: `IsMarkovKernel κ`, every fiber `κ x` is `InnerRegular`, and the pushforward of `ρ.fst.completion ⊗ₘ κ` along `Prod.map id id` equals `ρ`.
- `suslinCondKernel` (with instances `instIsMarkovKernelSuslinCondKernel`, `instIsCondKernelSuslinCondKernel`): chosen uncompleted Radon Markov disintegration kernel `Kernel X Y` for `[SigmaFinite ρ.fst]` and nonempty Suslin Hausdorff `Y`.

**Targets.**
1. `exists_isRadonCondKernel_of_compactSpace`: **compact Hausdorff Radon disintegration** (with regular fibers and no metrizability). Proof route (handling `ρ = 0` by a constant Dirac kernel): apply a `PositiveLinearLifting` of `ρ.fst` (§4.1) to the Radon–Nikodym densities `g_f = d(A ↦ ∫_{A×Y} f dρ)/dρ.fst` for `f ∈ C(Y, ℝ)`, represent each lifted positive normalized functional by a regular probability `κ x` via Riesz–Markov–Kakutani (`RealRMK.rieszMeasure` / `RadonProbability.equivFunctional`), sandwich `κ x U` for open `U` between a countable monotone supremum of lifted continuous integrals and the lifted indicator density using inner regularity of `ρ.snd` to obtain null-measurability and rectangle disintegration on open sets, and extend to all Borel sets by `MeasurableSpace.induction_on_inter`.
2. `exists_isRadonCondKernel`: **Pachl's Radon disintegration theorem** on any nonempty `[T2Space Y] [BorelSpace Y]` with finite `ρ` and `[ρ.snd.InnerRegularCompactLTTop]`, decomposing `ρ.snd` into pairwise disjoint compact sets `K n` (`exists_pairwise_disjoint_isCompact_ae_iUnion`), disintegrating on each `X × K n`, and recombining via Radon–Nikodym weights.
3. `exists_disintegration_of_isCompactApproximable`: **Pachl's abstract compact-approximable disintegration theorem** (Pachl 1978, Theorem 3.5; Fremlin 452I) for any nonempty measurable space `Y` and `IsCompactApproximable ρ.snd` (handling `ρ = 0` via `Measure.dirac y₀` with compact class `{s | MeasurableSet s ∧ (s = ∅ ∨ y₀ ∈ s)}`). Proof route: close the compact class `K` under finite unions and countable intersections, lift set-indexed densities via `PositiveLinearLifting`, extract `K`-inner-regular countably additive probability measures via the Topsøe/Pachl tight-content extension on `K`, and sandwich along countable `K`-approximations inside each measurable `B`.
4. `exists_isCondKernel_of_isComplete`, `exists_isCondKernel_of_countablyGenerated`, and `ae_eq_of_isCondKernel_of_countablyGenerated`: uncompleted `Kernel X Y` disintegrations when `[ρ.fst.IsComplete]` or `[CountablyGenerated Y]`, and `ρ.fst`-a.e. uniqueness for any `[CountablyGenerated Y]`.
5. `exists_isMarkovKernel_innerRegular_compProd_eq_of_analyticSet_univ`, `innerRegular_suslinCondKernel`, `compProd_fst_suslinCondKernel`, and `eq_suslinCondKernel_of_measure_eq_compProd`: **uncompleted σ-finite Suslin Radon disintegration with a.e. uniqueness** (requiring neither base completeness nor `[CountablyGenerated Y]`). Proof route: weight `[SigmaFinite ρ.fst]` to finite `ρ` via Tau Ceti's `Measure.withDensity_fst_compProd_eq_iff`, concentrate `ρ.snd` on a σ-compact `StandardBorelSpace` carrier `Y₀` (§4.1), push forward Mathlib's `Measure.condKernel` on `X × Y₀`, and deduce uniqueness from `∀ᵐ x ∂ρ.fst, κ x Y₀ᶜ = 0` and standard Borel uniqueness on `Y₀`.
6. `exists_ne_disintegrations_of_not_countablyGenerated`: on `Set.Icc (0 : ℝ) 1` with Lebesgue measure and the uncountable Cantor cube `Set.Icc (0 : ℝ) 1 → Bool`, `κ₁ x = δ_0` and `κ₂ x = δ_{e_x}` are distinct everywhere yet disintegrate the same product probability measure.

*Needs:* §4.1; Mathlib `RealRMK.rieszMeasure`, `MeasureTheory.Measure.IsCondKernel`, `MeasureTheory.Measure.condKernel`, `MeasurableSpace.CountablyGenerated`, `MeasurableSpace.induction_on_inter`; Tau Ceti `MeasureTheory.Measure.withDensity_fst_compProd_eq_iff`, `MeasureTheory.Measure.completion.isFiniteMeasure`, `TauCeti.RadonProbability.equivFunctional`.

**Checks.**
- Even with compact Hausdorff `Y` and Dirac (hence `Regular` and `InnerRegularCompactLTTop`) fibers, a.e. uniqueness fails without `[CountablyGenerated Y]` or Suslinity: on `[0, 1]` with Lebesgue measure and either the Alexandroff double arrow `[0, 1] × {0, 1}` (lexicographic order topology) or Helly's compact Hausdorff space of monotone functions `[0, 1] → [0, 1]`, the left- and right-limit Dirac kernels disintegrate the same Borel measure yet differ at every `x ∈ [0, 1]`.
- On a standard Borel space with finite `ρ`, `ae_eq_of_isCondKernel_of_countablyGenerated` forces any Radon disintegration kernel to agree `ρ.fst`-a.e. with Mathlib's `Measure.condKernel`.

### 4.3 Proper regular conditional probabilities and concentration on atoms

Regular conditional probabilities, properness, and atom concentration given a sub-σ-algebra `m ≤ mΩ` (Cohn §10.4, Theorem 10.4.8; Blackwell & Ryll-Nardzewski 1963; Bogachev Vol. II, §10.4).

**Definitions.**
- `IsRegularCondProb` for `μ : Measure[mΩ] Ω` and `κ : @Kernel Ω Ω m mΩ`: `m ≤ mΩ`, `IsMarkovKernel κ`, and `∫⁻ ω in G, κ ω A ∂μ = μ (G ∩ A)` for all `A ∈ mΩ` and `G ∈ m`.
- `IsAEProperRegularCondProb`: `IsRegularCondProb μ m κ` together with `∀ᵐ ω ∂μ, ∀ G, MeasurableSet[m] G → κ ω G = G.indicator 1 ω` (a single `μ`-null set independent of `G`).
- `IsProperRegularCondProb`: `IsRegularCondProb μ m κ` together with `∀ ω, ∀ G, MeasurableSet[m] G → κ ω G = G.indicator 1 ω`.

**Targets.**
1. `isRegularCondProb_iff_compProd`, `isRegularCondProb_iff_condExp`, and `isRegularCondProb_condExpKernel`: equivalence with `(μ.trim hm) ⊗ₘ κ = μ.map Function.diag`, equivalence with `(κ ·).real A =ᵐ[μ] μ[A.indicator 1 | m]`, and `IsRegularCondProb` for Mathlib's `condExpKernel μ m` on nonempty `StandardBorelSpace`.
2. `IsRegularCondProb.condExp_ae_eq_integral` and `IsRegularCondProb.condExp_joint_ae_eq_integral`: any regular conditional probability represents `μ[f | m]` for Banach-integrable `f` and `μ[fun ω ↦ F (ω, ω) | m]` for `(m.prod mΩ)`-strongly measurable `F` (from diagonal disintegration, without properness).
3. `IsAEProperRegularCondProb.ae_integral_mul_eq_mul_integral`: **simultaneous fiber constancy of proper versions** — outside a single `μ`-null set of `ω`, an a.e. proper version satisfies `∫ y, g y * f y ∂(κ ω) = g ω * ∫ y, f y ∂(κ ω)` simultaneously for every `m`-measurable `g : Ω → ℝ` and every `f : Ω → ℝ` (since `κ ω (g ⁻¹' {g ω}) = 1`).
4. `IsProperRegularCondProb.isAEProper` and `exists_isProperRegularCondProb_of_countable_partition`: strict properness implies a.e. properness, and for `m = generateFrom (Set.range E)` generated by a countable measurable partition `E`, every finite `μ` admits a strictly proper regular conditional probability (`κ ω = (μ (E n))⁻¹ • μ.restrict (E n)` on positive-mass cells; on each nonempty null cell `E n`, choose a single point `x_n ∈ E n` and set `κ ω = Measure.dirac x_n` for all `ω ∈ E n`, ensuring `m`-measurability on multi-point null cells).
5. `isAEProperRegularCondProb_of_countablyGenerated` and `isAEProperRegularCondProb_iff_ae_measurableAtom`: **Cohn Theorem 10.4.8 and atom concentration**. For `[@CountablyGenerated Ω m]`, every regular conditional probability given `m` is a.e. proper (collecting the countable union of null failure sets over a countable generating π-system and applying `MeasurableSpace.induction_on_inter`), and a.e. properness is equivalent to `∀ᵐ ω ∂μ, κ ω (@measurableAtom Ω m ω) = 1`.
6. `exists_isRegularCondProb_of_analyticSet_univ` and `exists_isAEProperRegularCondProb_of_innerRegular`: uncompleted Radon regular conditional probability with `(μ.trim hm)`-a.e. uniqueness on Suslin Hausdorff spaces (from §4.2's `suslinCondKernel`), and a.e. proper Radon regular conditional probability on countably generated Hausdorff Borel spaces with finite Radon `μ` and countably generated `m ≤ mΩ`.
7. `ae_condKernel_preimage_singleton_eq_one` and `not_exists_isAEProperRegularCondProb_countableCocountable`: fiber concentration `κ x (X ⁻¹' {x}) = 1` a.e. for measurable `X` into a countably generated space with measurable singletons, and the **Blackwell–Ryll-Nardzewski / Cohn §10.4 counterexample** showing that on `Set.Icc (0 : ℝ) 1` with Lebesgue measure and the countable-cocountable σ-algebra `mCC`, no regular conditional probability is a.e. proper.

*Needs:* §4.2; Mathlib `MeasurableSpace.CountablyGenerated`, `measurableAtom`, `MeasurableSpace.measurableAtom_eq_countablyGeneratedAtom_natGeneratingSequence`, `ProbabilityTheory.condExpKernel`.

**Checks.**
- On `Set.Icc (0 : ℝ) 1` with Lebesgue measure and `mCC`, the constant kernel `κ ω = μ` satisfies `IsRegularCondProb`, yet fails `IsAEProperRegularCondProb.ae_integral_mul_eq_mul_integral` at every `ω` for `g = {ω}.indicator 1`, separating `IsRegularCondProb` from `IsAEProperRegularCondProb`.
- On a two-point null cell `E n = {a, b}`, choosing `Measure.dirac ω` would fail `Measurable[generateFrom (Set.range E)]`, showing that a single witness `x_n ∈ E n` is required in `exists_isProperRegularCondProb_of_countable_partition`.

### 4.4 Conditional distributions on Radon and Suslin spaces

Conditional distributions and conditional-expectation representations on Suslin and Radon spaces, with agreement on standard Borel spaces (Cohn §10.4; Pachl 1978, Theorem 3.5; Bogachev Vol. II, §10.6).

**Definitions.**
- `suslinCondDistrib` (with instance `instIsMarkovKernelSuslinCondDistrib`): chosen uncompleted Radon conditional distribution `Kernel α β` of `Y` given `X` into a nonempty Suslin Hausdorff Borel space `β`, requiring no `[CountablyGenerated β]`.

**Targets.**
1. `compProd_map_and_ae_unique_suslinCondDistrib`: `suslinCondDistrib hβ Y X μ` has `InnerRegular` fibers, disintegrates `μ.map (fun ω ↦ (X ω, Y ω))` over `μ.map X`, and is `(μ.map X)`-a.e. unique among all finite disintegration kernels, requiring no regularity of `μ.map Y`, `[CountablyGenerated β]`, or `StandardBorelSpace`.
2. `exists_radon_condDistrib`: for finite `μ`, measurable `X : Ω → α`, and measurable `Y : Ω → β` into a nonempty countably generated Hausdorff Borel space `β` with `[(μ.map Y).InnerRegularCompactLTTop]`, existence and `(μ.map X)`-a.e. uniqueness of an uncompleted Radon Markov conditional distribution `Kernel α β`.
3. `exists_radon_condDistrib_complete`: dropping `[CountablyGenerated β]`, existence of a Radon Markov disintegration kernel over `NullMeasurableSpace α (μ.map fun ω ↦ (X ω, Y ω)).fst` satisfying `IsRadonCondKernel` (without asserting uniqueness, which fails on non-countably-generated compact Hausdorff codomains by §4.2).
4. `condExp_ae_eq_integral_of_compProd_eq`: for any Banach space `E`, integrable `f : α × β → E` for `μ.map (fun ω ↦ (X ω, Y ω))`, and Markov kernel `κ : Kernel α β` disintegrating `(X, Y)`, `μ[fun ω ↦ f (X ω, Y ω) | mα.comap X] =ᵐ[μ] fun ω ↦ ∫ y, f (X ω, y) ∂κ (X ω)`.
5. `suslinCondDistrib_ae_eq_condDistrib` and `suslinCondKernel_ae_eq_sigmaFiniteCondKernel`: a.e. agreement of `suslinCondDistrib` with Mathlib's `ProbabilityTheory.condDistrib` (via `condDistrib_ae_eq_of_measure_eq_compProd`) and of `suslinCondKernel` with Tau Ceti's `Measure.sigmaFiniteCondKernel` (via `Measure.eq_sigmaFiniteCondKernel_of_measure_eq_compProd`) on nonempty standard Borel Suslin Hausdorff spaces.

*Needs:* §4.1, §4.2, §4.3; Mathlib `ProbabilityTheory.condDistrib`, `ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd`, `MeasureTheory.condExp`, `MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq`; Tau Ceti `MeasureTheory.Measure.sigmaFiniteCondKernel`, `MeasureTheory.Measure.eq_sigmaFiniteCondKernel_of_measure_eq_compProd`, `MeasureTheory.Measure.condExp_ae_eq_integral_of_map_restrict_eq_comp`.

**Checks.**
- When `X` and `Y` are independent under a probability measure `μ`, the constant kernel `x ↦ μ.map Y` disintegrates `μ.map (X, Y)` and is the a.e. unique conditional distribution whenever `β` is Suslin or countably generated.
- When `Y = g ∘ X` for measurable `g : α → β`, `x ↦ Measure.dirac (g x)` disintegrates `μ.map (X, Y)` and `condExp_ae_eq_integral_of_compProd_eq` recovers `μ[f (X, g ∘ X) | X] =ᵐ[μ] f (X, g ∘ X)`.

## Downstream consumers

- **[GeneralTheoryOfProcesses](../GeneralTheoryOfProcesses/README.md):** uses Layer 1's bounded, multiplicative, and conical functional monotone class theorems (§§1.1–1.4, including `predictable_bounded_induction`) for measurability and projection inductions on `ι × Ω`, Layer 2's completed product integration (§§2.2–2.3) under the usual conditions, and Layer 3's Vitali–Hahn–Saks and σ-finite Dunford–Pettis results (§§3.2–3.4) for weak compactness in `L¹` and class-D martingale limits.
- **[SemimartingaleIntegration](../SemimartingaleIntegration/README.md):** uses §1.2 and §1.4 (`measurable_integral_kernel_of_mulClass`, `predictable_bounded_Ioc_induction`, `IsBoundedMonotoneClass.mem_of_multiplicativeClass`) for stochastic-integral associativity, bracket identities, and predictable process inductions in §§4.3–4.4 and Layers 7–8.
- **[BanachSpaceTheory](../BanachSpaceTheory/README.md):** complements §5.7 (finite-measure Dunford–Pettis criterion and Dunford–Pettis property) with σ-finite and general Dunford–Pettis compactness (§3.3), arbitrary-measure weak sequential completeness of `L¹` (§3.4), and Vitali–Hahn–Saks / Nikodým measure convergence (§3.2).
- **[BochnerSpaces](../BochnerSpaces/README.md):** complements its completed-measure strong measurability and `MeasuredSets` separability with completeness of `MeasuredSets` and `TauCeti.FiniteMeasuredSets` (§3.1) and Banach-valued completed Fubini (§2.3).
- **[StochasticCalculus](../StochasticCalculus/README.md), [SpectrallyPositiveLevyProcesses](../SpectrallyPositiveLevyProcesses/README.md), [StableHeightProcess](../StableHeightProcess/README.md), and [OptimalTransport](../OptimalTransport/README.md):** consume §1.4's measure/kernel uniqueness and process induction principles and Layer 4's Radon and Suslin regular conditional distributions (§§4.2–4.4) on non-metrizable or non-standard-Borel spaces.

## Scope and ownership

| Area | Owner | Boundary with this roadmap |
| --- | --- | --- |
| Set-level Dynkin π-λ theorem (`MeasurableSpace.induction_on_inter`) | Mathlib (`PiSystem.lean`) | Consumed by Layer 1. |
| Uncompleted product measures, kernel integration, and Fubini–Tonelli (`Measure.prod`, `lintegral_prod`, `integral_prod`, `StronglyMeasurable.integral_kernel_prod_right'`) | Mathlib (`Measure/Prod.lean`, `Integral/Prod.lean`, `Probability/Kernel/MeasurableIntegral.lean`) | Consumed by Layers 1–2; this roadmap owns completed product comparisons and completed Fubini–Tonelli. |
| Finite-measure Dunford–Pettis criterion and finite-measure weak sequential completeness of `L¹` | Tau Ceti (`WeakCompact.lean`, [BanachSpaceTheory](../BanachSpaceTheory/README.md) §5.7) | Consumed by §3.3; this roadmap owns the σ-finite and arbitrary-measure extension, tail tightness, Vitali–Hahn–Saks, and Nikodým theorems. |
| De la Vallée-Poussin uniform integrability criterion | Tau Ceti (`DeLaValleePoussin.lean`) | Out of scope; owned by Tau Ceti. |
| Metric quotient `TauCeti.FiniteMeasuredSets` and completion invariance | Tau Ceti (`FiniteMeasuredSets.lean`, `MeasuredSets/Completion.lean`, [BochnerSpaces](../BochnerSpaces/README.md)) | Consumed by §3.1; this roadmap adds completeness and the Baire property. |
| Standard Borel disintegration (`Measure.condKernel`, `condDistrib`, `condExpKernel`) and σ-finite standard Borel disintegration (`sigmaFiniteCondKernel`) | Mathlib (`Disintegration/StandardBorel.lean`, `CondDistrib.lean`, `Condexp.lean`) and Tau Ceti (`Disintegration/SigmaFinite.lean`) | Consumed by Layer 4 for standard Borel agreement and σ-finite weighting; this roadmap owns Radon, compact-approximable, and Suslin disintegrations, positive linear liftings, and properness on countably generated sub-σ-algebras. |
| Choquet capacitability and analytic closure properties | Tau Ceti (`Polish/Capacitability.lean`, `Polish/Analytic.lean`) | Consumed by §4.1 to prove Suslin Radon regularity. |

## Exact supplier contracts

### From Mathlib

- `Mathlib/MeasureTheory/PiSystem.lean`, `Mathlib/MeasureTheory/Measure/MeasureSpaceDef.lean`, and `Mathlib/MeasureTheory/MeasurableSpace/Prod.lean`: `IsPiSystem`, `MeasurableSpace.induction_on_inter`, `MeasurableSpace.ae_induction_on_inter`, `generatePiSystem`, `generateFrom_generatePiSystem_eq`, `generateFrom_prod`, `isPiSystem_prod`.
- `Mathlib/MeasureTheory/Function/SimpleFunc.lean`, `Mathlib/MeasureTheory/Function/SimpleFuncDense.lean`, and `Mathlib/Probability/Process/Predictable.lean`: `SimpleFunc`, `Measurable.ennreal_induction`, `SimpleFunc.approxOn`, `MeasureTheory.Filtration.predictable`.
- `Mathlib/MeasureTheory/Measure/NullMeasurable.lean`: `NullMeasurableSpace`, `NullMeasurableSet`, `NullMeasurable`, `Measure.IsComplete`, `Measure.completion`, `Measure.completion.isComplete`, `Measure.completion_apply`, `Measure.ae_completion`, `NullMeasurableSet.exists_measurable_subset_ae_eq`, `NullMeasurableSet.toMeasurable_ae_eq`.
- `Mathlib/MeasureTheory/Measure/Prod.lean`, `Mathlib/MeasureTheory/Integral/Prod.lean`, and `Mathlib/MeasureTheory/Integral/Bochner/Set.lean`: `Measure.prod`, `Measure.prod_prod`, `Measure.ae_ae_of_ae_prod`, `Measure.measure_prod_null`, `lintegral_prod`, `integrable_prod_iff`, `integral_prod`, `MeasureTheory.LpToLpRestrictCLM`.
- `Mathlib/MeasureTheory/Measure/MeasuredSets.lean` and `Mathlib/Topology/Baire/CompleteMetrizable.lean`: `MeasuredSets`, `MeasuredSets.dist_def`, `MeasuredSets.edist_def`, `BaireSpace.of_completelyPseudoMetrizable`.
- `Mathlib/MeasureTheory/VectorMeasure/{Defs,Basic,Relations,TotalVariation,WithDensityVec}.lean`, `Mathlib/MeasureTheory/VectorMeasure/Variation/{Defs,SignedMeasure}.lean`, and `Mathlib/MeasureTheory/Measure/Complex.lean`: `VectorMeasure`, `SignedMeasure`, `ComplexMeasure`, `VectorMeasure.AbsolutelyContinuous` (`≪ᵥ`), `VectorMeasure.variation`, `SignedMeasure.totalVariation_eq_variation`, `Measure.variation_withDensityᵥ`.
- `Mathlib/MeasureTheory/Function/UniformIntegrable.lean`: `UnifIntegrable`, `UniformIntegrable`, `unifIntegrable_iff`, `unifIntegrable_iff'`.
- `Mathlib/MeasureTheory/Measure/Regular.lean` and `Mathlib/MeasureTheory/Integral/RieszMarkovKakutani/Real.lean`: `Measure.InnerRegularWRT`, `Measure.InnerRegular`, `Measure.InnerRegularCompactLTTop`, `Measure.Regular`, `RealRMK.rieszMeasure`.
- `Mathlib/MeasureTheory/MeasurableSpace/Constructions.lean`, `Mathlib/MeasureTheory/MeasurableSpace/CountablyGenerated.lean`, `Mathlib/MeasureTheory/Constructions/Polish/Basic.lean`, and `Mathlib/Probability/Martingale/Convergence.lean`: `measurableAtom`, `MeasurableSpace.CountablyGenerated`, `MeasurableSpace.countableGeneratingSet`, `MeasurableSpace.measurableAtom_eq_countablyGeneratedAtom_natGeneratingSequence`, `MeasurableSpace.measurableSet_measurableAtom`, `AnalyticSet`, `Integrable.tendsto_ae_condExp`.
- `Mathlib/Probability/Kernel/{Defs,Disintegration/Basic,Disintegration/StandardBorel,Disintegration/Unique,CondDistrib,Condexp}.lean`: `Kernel`, `IsMarkovKernel`, `Measure.IsCondKernel`, `Measure.condKernel`, `condDistrib`, `condDistrib_ae_eq_of_measure_eq_compProd`, `condExpKernel`, `eq_condKernel_of_measure_eq_compProd`.

### From Tau Ceti

- `TauCeti/MeasureTheory/Function/BoundedBorel/Basic.lean` and `TauCeti/Probability/Process/Predictable/Basic.lean`: `TauCeti.BoundedBorelFunction`, `TauCeti.BoundedBorelFunction.ofRealFunction`, `TauCeti.BoundedBorelFunction.indicator`, `MeasureTheory.Filtration.isPiSystem_elementarySets`, `MeasureTheory.Filtration.predictable_eq_generateFrom_elementarySets`.
- `TauCeti/MeasureTheory/Function/StronglyMeasurable/Completion.lean` and `TauCeti/MeasureTheory/Function/ConditionalExpectation/Completion.lean`: `TauCeti.MeasureTheory.stronglyMeasurable_nullMeasurableSpace_iff`, `MeasureTheory.Measure.completion.isFiniteMeasure`, `MeasureTheory.Measure.trim_completion`, `MeasureTheory.Measure.measurePreserving_id_completion`.
- `TauCeti/MeasureTheory/Measure/Typeclasses/SFinite.lean` and `TauCeti/MeasureTheory/Measure/Prod.lean`: `MeasureTheory.sigmaFinite_iff_of_forall_apply_eq`, `MeasureTheory.Measure.ae_ae_snd_of_ae_prod`.
- `TauCeti/MeasureTheory/Measure/FiniteMeasuredSets.lean`, `TauCeti/MeasureTheory/Measure/MeasuredSets/Completion.lean`, and `TauCeti/MeasureTheory/Measure/AbsolutelyContinuous.lean`: `TauCeti.FiniteMeasuredSets`, `MeasureTheory.Measure.completionMeasuredSetsIsometryEquiv`, `MeasureTheory.Measure.AbsolutelyContinuous.exists_pos_measure_lt_of_measure_lt`.
- `TauCeti/MeasureTheory/VectorMeasure/ScalarIntegral.lean` and `TauCeti/MeasureTheory/VectorMeasure/Decomposition/RadonNikodym.lean`: `MeasureTheory.VectorMeasure.isFiniteMeasure_variation`, `MeasureTheory.VectorMeasure.scalarMeasureRealPart`, `MeasureTheory.VectorMeasure.scalarMeasureImagPart`, `MeasureTheory.VectorMeasure.scalarRNDeriv`, `MeasureTheory.VectorMeasure.integrable_scalarRNDeriv`, `MeasureTheory.VectorMeasure.withDensityᵥ_scalarRNDeriv`.
- `TauCeti/MeasureTheory/Function/L1Space/WeakCompact.lean`, `TauCeti/MeasureTheory/Integral/Bochner/DisjointSequence.lean`, `TauCeti/MeasureTheory/Function/Lp/{ExtendByZero,Restriction,Duality,Dual}.lean`, `TauCeti/Topology/Algebra/Module/WeakSpace/Basic.lean`, and `TauCeti/Analysis/Normed/Module/WeakSpace/{Approximation,Bounded,SeqCompact}.lean`: `MeasureTheory.Lp.isCompact_closure_toWeakSpace_of_uniformIntegrable`, `MeasureTheory.Lp.uniformIntegrable_of_isCompact_closure_toWeakSpace`, `MeasureTheory.Lp.isCompact_closure_toWeakSpace_iff_uniformIntegrable`, `MeasureTheory.Lp.exists_tendsto_toWeakSpace_of_forall_cauchySeq`, `MeasureTheory.tendsto_setIntegral_norm_of_pairwise_disjoint`, `MeasureTheory.unifIntegrable_of_forall_cauchySeq_setIntegral`, `TauCeti.extendByZeroRestrict`, `Set.LpToL1RestrictCLM`, `MeasureTheory.Lp.restrictOfSubsetL`, `MeasureTheory.Lp.toDual`, `MeasureTheory.Lp.toDual_surjective`, `MeasureTheory.Lp.dualEquiv`, `TauCeti.bochnerDualMap_surjective`, `TauCeti.tendsto_toWeakSpace_of_forall_cauchySeq_of_tendsto_subseq`, `TauCeti.isCompact_closure_toWeakSpace_of_forall_exists_isCompact`, `TauCeti.isBounded_range_of_forall_cauchySeq`, `TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure`.
- `TauCeti/MeasureTheory/Constructions/Polish/Capacitability.lean` and `TauCeti/MeasureTheory/Constructions/Polish/Analytic.lean`: `TauCeti.IsChoquetCapacity`, `TauCeti.IsChoquetCapacity.measure`, `TauCeti.IsChoquetCapacity.analyticSet_eq_biSup_isCompact`, `MeasureTheory.AnalyticSet.inter_measurableSet`.
- `TauCeti/MeasureTheory/Measure/RadonProbability/Basic.lean`, `TauCeti/Probability/Kernel/Disintegration/SigmaFinite.lean`, and `TauCeti/Probability/Kernel/Condexp.lean`: `TauCeti.RadonProbability.equivFunctional`, `MeasureTheory.Measure.withDensity_fst_compProd_eq_iff`, `MeasureTheory.Measure.sigmaFiniteCondKernel`, `MeasureTheory.Measure.eq_sigmaFiniteCondKernel_of_measure_eq_compProd`, `MeasureTheory.Measure.condExp_ae_eq_integral_of_map_restrict_eq_comp`.

## References

- D. L. Cohn, *Measure Theory*, 2nd ed., Birkhäuser, 2013: §1.6 (Theorem 1.6.2, set π-λ theorem), Ch. 3–4 (signed measures, absolute continuity, §4.2, §4.5), §5.2 (completed product measures and completed Fubini–Tonelli), Ch. 7 (§§7.1–7.2, regular Borel measures), §10.4 (regular conditional probabilities and proper versions, Theorem 10.4.8).
- C. Dellacherie and P.-A. Meyer, *Probabilities and Potential* (Part A, Ch. I–IV), North-Holland, 1978: Ch. I (§§I.19–I.22, monotone class theorems), Ch. II (II.23, Vitali–Hahn–Saks; II.25, Dunford–Pettis compactness).
- G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed., Wiley, 1999: §2.6, Theorem 2.39, p. 68 (completed Fubini–Tonelli theorem).
- L. Schwartz, *Radon Measures on Arbitrary Topological Spaces and Cylindrical Measures*, Oxford University Press, 1973: Part I, Ch. II, §3, Theorem 10 (Radon regularity on Suslin Hausdorff spaces).
- J. K. Pachl, *Disintegration and compact measures*, Mathematica Scandinavica **43** (1978), 157–168: §1 (Marczewski compact measures), Theorem 2.2, Theorem 3.5.
- D. H. Fremlin, *Measure Theory*, Vol. 3 (§341, Theorem 341K, lifting theorem) and Vol. 4 (§451, compact measures; §452, Theorems 452I and 452O, disintegration of compact and Radon measures), Torres Fremlin, 2002–2006.
- N. Dunford and J. T. Schwartz, *Linear Operators, Part I: General Theory*, Interscience, 1958: III.7.2–4 (Vitali–Hahn–Saks and Nikodým convergence), IV.8.6 and IV.8.9–11 (weak sequential completeness and Dunford–Pettis theorem for arbitrary measure spaces), IV.9.8 (Nikodým boundedness).
- V. I. Bogachev, *Measure Theory*, Vols. I–II, Springer, 2007: Vol. I, §4.7 (Theorems 4.7.18 and 4.7.20, Dunford–Pettis and weak sequential completeness in `L¹`); Vol. II, §10.4 (regular conditional probabilities), §10.5 (Theorem 10.5.1, von Neumann–Maharam lifting), §10.6 (Theorem 10.6.6, disintegration of Radon measures).
- D. Blackwell and C. Ryll-Nardzewski, *Non-existence of everywhere proper conditional distributions*, Annals of Mathematical Statistics **34** (1963), 223–225.
