module

public import Mathlib
public import TauCeti.MeasureTheory.Constructions.Polish.Analytic
public import TauCeti.MeasureTheory.Constructions.Polish.Capacitability
public import TauCeti.MeasureTheory.Function.BoundedBorel.Basic
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Completion
public import TauCeti.MeasureTheory.Function.L1Space.WeakCompact
public import TauCeti.MeasureTheory.Function.Lp.Dual
public import TauCeti.MeasureTheory.Function.Lp.Duality
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
public import TauCeti.MeasureTheory.Function.StronglyMeasurable.Completion
public import TauCeti.MeasureTheory.Measure.FiniteMeasuredSets
public import TauCeti.MeasureTheory.Measure.Prod
public import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
public import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral
public import TauCeti.Probability.Kernel.Disintegration.SigmaFinite

/-!
# Functional monotone class theorems, completed products, Vitali–Hahn–Saks, and regular disintegration: suggested signatures

These signatures are suggested forms, not an exhaustive checklist. `README.md` is the definitive
roadmap.

The file follows the four layers of `README.md`:
* Layer 1 (§§1.1–1.4): bounded π-system, multiplicative, and conical `ℝ≥0∞`-valued functional
  monotone class theorems, eliminators, and reusable measure, kernel, conditional expectation, and
  predictable-process induction templates.
* Layer 2 (§§2.1–2.3): comparison of `μ.completion.prod ν.completion` with `(μ.prod ν).completion`,
  strict inclusion on the Lebesgue plane, and completed Tonelli and Bochner Fubini theorems.
* Layer 3 (§§3.1–3.4): completeness and Baire property of `MeasuredSets` and
  `TauCeti.FiniteMeasuredSets`, Banach- and scalar-valued Vitali–Hahn–Saks and Nikodým theorems,
  general and σ-finite Dunford–Pettis compactness extending Tau Ceti's finite-measure
  `WeakCompact.lean`, and weak sequential completeness of `L¹` for arbitrary measures.
* Layer 4 (§§4.1–4.4): compact-approximable measures, Suslin Radon regularity via Choquet
  capacitability, positive linear liftings, Pachl's Radon and compact-approximable disintegration
  theorems alongside uncompleted Suslin disintegrations, proper regular conditional probabilities on
  countably generated sub-σ-algebras, and conditional distributions on Radon and Suslin spaces.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bornology Filter Function MeasureTheory MeasurableSpace ProbabilityTheory Set Topology
open scoped ENNReal NNReal symmDiff MeasureTheory ProbabilityTheory

namespace TauCetiRoadmap.FunctionalMonotoneClassAndRegularDisintegration

/-! ## Layer 1: Functional monotone class theorems -/

/-! ### §1.1 Bounded monotone function classes and the π-system theorem -/

section BoundedMonotoneClass

variable {X : Type*}

/-- A bounded monotone class of real functions on `X` is a real vector space of functions
containing the constant function `1` and closed under bounded nonnegative monotone increasing
pointwise limits. Closure under uniform limits follows automatically
(`IsBoundedMonotoneClass.mem_of_tendstoUniformly`). -/
structure IsBoundedMonotoneClass (H : Set (X → ℝ)) : Prop where
  /-- The constant function `1` belongs to `H`. -/
  one_mem : (1 : X → ℝ) ∈ H
  /-- `H` is closed under pointwise addition. -/
  add_mem : ∀ ⦃f g : X → ℝ⦄, f ∈ H → g ∈ H → f + g ∈ H
  /-- `H` is closed under real scalar multiplication. -/
  smul_mem : ∀ (c : ℝ) ⦃f : X → ℝ⦄, f ∈ H → c • f ∈ H
  /-- `H` is closed under pointwise limits of uniformly bounded nonnegative monotone sequences. -/
  monotone_limit_mem : ∀ ⦃f : ℕ → X → ℝ⦄ ⦃g : X → ℝ⦄ (C : ℝ),
    (∀ n, f n ∈ H) → (∀ n x, 0 ≤ f n x) → (∀ n x, f n x ≤ C) → Monotone f →
    (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) → g ∈ H

namespace IsBoundedMonotoneClass

variable {H : Set (X → ℝ)}

/-- A bounded monotone class contains `0`. -/
theorem zero_mem (hH : IsBoundedMonotoneClass H) : (0 : X → ℝ) ∈ H := by
  simpa using hH.smul_mem 0 hH.one_mem

/-- A bounded monotone class contains every constant function. -/
theorem const_mem (hH : IsBoundedMonotoneClass H) (c : ℝ) : (fun _ : X ↦ c) ∈ H := by
  simpa [Pi.smul_def] using hH.smul_mem c hH.one_mem

/-- A bounded monotone class is closed under negation. -/
theorem neg_mem (hH : IsBoundedMonotoneClass H) {f : X → ℝ} (hf : f ∈ H) : -f ∈ H := by
  simpa using hH.smul_mem (-1) hf

/-- A bounded monotone class is closed under subtraction. -/
theorem sub_mem (hH : IsBoundedMonotoneClass H) {f g : X → ℝ} (hf : f ∈ H) (hg : g ∈ H) :
    f - g ∈ H := by
  rw [sub_eq_add_neg]
  exact hH.add_mem hf (hH.neg_mem hg)

/-- A bounded monotone class is closed under finite sums. -/
theorem sum_mem {ι : Type*} (hH : IsBoundedMonotoneClass H) {s : Finset ι} {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, f i ∈ H) : (∑ i ∈ s, f i) ∈ H := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hH.zero_mem
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hH.add_mem (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end IsBoundedMonotoneClass

/-- The smallest bounded monotone class of real functions containing `S`. -/
def generatedBoundedMonotoneClass (S : Set (X → ℝ)) : Set (X → ℝ) :=
  ⋂₀ {H : Set (X → ℝ) | S ⊆ H ∧ IsBoundedMonotoneClass H}

/-- `generatedBoundedMonotoneClass S` is a bounded monotone class containing `S`. -/
theorem isBoundedMonotoneClass_generated (S : Set (X → ℝ)) :
    S ⊆ generatedBoundedMonotoneClass S ∧
      IsBoundedMonotoneClass (generatedBoundedMonotoneClass S) := by
  sorry

/-- A real vector space of functions containing `1` and closed under uniformly bounded pointwise
limits is a bounded monotone class. -/
theorem isBoundedMonotoneClass_of_bounded_tendsto {H : Set (X → ℝ)}
    (hone : (1 : X → ℝ) ∈ H)
    (hadd : ∀ ⦃f g : X → ℝ⦄, f ∈ H → g ∈ H → f + g ∈ H)
    (hsmul : ∀ (c : ℝ) ⦃f : X → ℝ⦄, f ∈ H → c • f ∈ H)
    (hlim : ∀ ⦃f : ℕ → X → ℝ⦄ ⦃g : X → ℝ⦄ (C : ℝ),
      (∀ n, f n ∈ H) → (∀ n x, |f n x| ≤ C) →
      (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) → g ∈ H) :
    IsBoundedMonotoneClass H := by
  sorry

/-- Every bounded monotone class is automatically closed under uniform limits. -/
theorem IsBoundedMonotoneClass.mem_of_tendstoUniformly {H : Set (X → ℝ)}
    (hH : IsBoundedMonotoneClass H) {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ n, f n ∈ H) (hlim : TendstoUniformly f g atTop) : g ∈ H := by
  sorry

/-- A bounded monotone class is closed under arbitrary bounded increasing pointwise limits,
without assuming nonnegativity. -/
theorem IsBoundedMonotoneClass.mem_of_monotone_bounded {H : Set (X → ℝ)}
    (hH : IsBoundedMonotoneClass H) {f : ℕ → X → ℝ} {g : X → ℝ} (C : ℝ)
    (hf : ∀ n, f n ∈ H) (hbdd : ∀ n x, |f n x| ≤ C) (hmono : Monotone f)
    (hlim : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) : g ∈ H := by
  sorry

/-- A bounded monotone class is closed under arbitrary bounded decreasing pointwise limits. -/
theorem IsBoundedMonotoneClass.mem_of_antitone_bounded {H : Set (X → ℝ)}
    (hH : IsBoundedMonotoneClass H) {f : ℕ → X → ℝ} {g : X → ℝ} (C : ℝ)
    (hf : ∀ n, f n ∈ H) (hbdd : ∀ n x, |f n x| ≤ C) (hanti : Antitone f)
    (hlim : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) : g ∈ H := by
  sorry

/-- **Bounded functional monotone class theorem (π-system form).** If a bounded monotone class `H`
contains the indicator of every set in a π-system `C`, then `H` contains every bounded function
measurable with respect to `generateFrom C`. -/
theorem IsBoundedMonotoneClass.mem_of_measurable_bounded {C : Set (Set X)} (hC : IsPiSystem C)
    {H : Set (X → ℝ)} (hH : IsBoundedMonotoneClass H)
    (hCH : ∀ s ∈ C, s.indicator (1 : X → ℝ) ∈ H)
    {f : X → ℝ} (hf : Measurable[generateFrom C] f) (hbdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    f ∈ H := by
  sorry

/-- Complex-valued functional monotone class corollary: a `ℂ`-linear class of functions whose
real-valued slice forms a bounded monotone class containing indicators of a π-system `C` contains
every bounded `generateFrom C`-measurable complex function. -/
theorem IsBoundedMonotoneClass.mem_complex_of_measurable_bounded {C : Set (Set X)}
    (hC : IsPiSystem C) {H : Set (X → ℂ)}
    (hadd : ∀ ⦃f g : X → ℂ⦄, f ∈ H → g ∈ H → f + g ∈ H)
    (hsmul : ∀ (c : ℂ) ⦃f : X → ℂ⦄, f ∈ H → c • f ∈ H)
    (hreal : IsBoundedMonotoneClass {f : X → ℝ | (fun x ↦ (f x : ℂ)) ∈ H})
    (hCH : ∀ s ∈ C, s.indicator (1 : X → ℂ) ∈ H)
    {f : X → ℂ} (hf : Measurable[generateFrom C] f) (hbdd : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) :
    f ∈ H := by
  sorry

/-- Bridge to `TauCeti.BoundedBorelFunction`: a `ℂ`-linear subset of `BoundedBorelFunction X`
containing the indicator symbols of a generating π-system `C` whose real-valued slice forms a
bounded monotone class contains every bounded Borel symbol. -/
theorem IsBoundedMonotoneClass.mem_boundedBorelFunction_of_isPiSystem {mX : MeasurableSpace X}
    {C : Set (Set X)} (hm : mX = generateFrom C) (hC : IsPiSystem C)
    {S : Set (TauCeti.BoundedBorelFunction X)}
    (hadd : ∀ ⦃f g : TauCeti.BoundedBorelFunction X⦄, f ∈ S → g ∈ S → f + g ∈ S)
    (hsmul : ∀ (c : ℂ) ⦃f : TauCeti.BoundedBorelFunction X⦄, f ∈ S → c • f ∈ S)
    (hreal : IsBoundedMonotoneClass {g : X → ℝ | ∃ f ∈ S, ∀ x, f x = (g x : ℂ)})
    (hCS : ∀ s ∈ C, ∀ hs : MeasurableSet s,
      TauCeti.BoundedBorelFunction.indicator s hs 1 ∈ S)
    (f : TauCeti.BoundedBorelFunction X) : f ∈ S := by
  sorry

/-- Eliminator form of the bounded π-system functional monotone class theorem, carrying
measurability and boundedness hypotheses into every closure step. -/
@[elab_as_elim]
theorem measurable_bounded_piSystem_induction {m : MeasurableSpace X}
    {C : Set (Set X)} (hm : m = generateFrom C) (hC : IsPiSystem C)
    {motive : (X → ℝ) → Prop}
    (one : motive 1)
    (indicator : ∀ s ∈ C, motive (s.indicator 1))
    (add : ∀ ⦃f g : X → ℝ⦄, Measurable[m] f → Measurable[m] g →
      (∃ M : ℝ, ∀ x, |f x| ≤ M) → (∃ M : ℝ, ∀ x, |g x| ≤ M) →
      motive f → motive g → motive (f + g))
    (smul : ∀ (c : ℝ) ⦃f : X → ℝ⦄, Measurable[m] f → (∃ M : ℝ, ∀ x, |f x| ≤ M) →
      motive f → motive (c • f))
    (monotone_limit : ∀ ⦃f : ℕ → X → ℝ⦄ ⦃g : X → ℝ⦄ (C : ℝ),
      (∀ n, Measurable[m] (f n)) → (∀ n x, 0 ≤ f n x) → (∀ n x, f n x ≤ C) → Monotone f →
      (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) →
      (∀ n, motive (f n)) → motive g)
    {f : X → ℝ} (hf : Measurable[m] f) (hbdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    motive f := by
  sorry

end BoundedMonotoneClass

/-! ### §1.2 Multiplicative functional monotone class theorem -/

section MultiplicativeMonotoneClass

variable {X β : Type*}

/-- A multiplicative class of bounded real functions on `X` is a set of uniformly bounded functions
closed under pointwise multiplication. -/
structure IsMultiplicativeClass (M : Set (X → ℝ)) : Prop where
  /-- Every function in `M` is uniformly bounded. -/
  bounded : ∀ f ∈ M, ∃ C : ℝ, ∀ x, |f x| ≤ C
  /-- `M` is closed under pointwise multiplication. -/
  mul_mem : ∀ ⦃f g : X → ℝ⦄, f ∈ M → g ∈ M → f * g ∈ M

/-- The σ-algebra on `X` generated by a family `M` of functions `X → β` into a measurable space
`β`, defined as `⨆ f ∈ M, MeasurableSpace.comap f inferInstance`. -/
@[instance_reducible]
def generateFromFunctions [MeasurableSpace β] (M : Set (X → β)) : MeasurableSpace X :=
  ⨆ f ∈ M, MeasurableSpace.comap f inferInstance

/-- Every function in `M` is measurable with respect to `generateFromFunctions M`. -/
theorem measurable_of_mem_generateFromFunctions [MeasurableSpace β] {M : Set (X → β)}
    {f : X → β} (hf : f ∈ M) : Measurable[generateFromFunctions M] f :=
  Measurable.of_comap_le (le_iSup₂ (f := fun g (_ : g ∈ M) ↦ MeasurableSpace.comap g inferInstance)
    f hf)

/-- `generateFromFunctions M ≤ m` holds exactly when every function in `M` is `m`-measurable. -/
theorem generateFromFunctions_le_iff [MeasurableSpace β] {M : Set (X → β)}
    {m : MeasurableSpace X} :
    generateFromFunctions M ≤ m ↔ ∀ f ∈ M, Measurable[m] f := by
  simp [generateFromFunctions, measurable_iff_comap_le]

/-- Monotonicity of `generateFromFunctions` in the generating family of functions. -/
theorem generateFromFunctions_mono [MeasurableSpace β] {M₁ M₂ : Set (X → β)} (h : M₁ ⊆ M₂) :
    generateFromFunctions M₁ ≤ generateFromFunctions M₂ :=
  iSup₂_mono' fun f hf ↦ ⟨f, h hf, le_rfl⟩

/-- The σ-algebra generated by the empty family of functions is `⊥`. -/
@[simp]
theorem generateFromFunctions_empty [MeasurableSpace β] :
    generateFromFunctions (∅ : Set (X → β)) = ⊥ := by
  simp [generateFromFunctions]

/-- The σ-algebra generated by the real unit indicators of a family of sets `C` coincides with
`MeasurableSpace.generateFrom C`. -/
theorem generateFromFunctions_image_indicator (C : Set (Set X)) :
    generateFromFunctions ((fun s : Set X ↦ s.indicator (1 : X → ℝ)) '' C) =
      generateFrom C := by
  sorry

/-- The bounded monotone class generated by a multiplicative class of bounded functions is closed
under pointwise multiplication. -/
theorem generatedBoundedMonotoneClass_mul_mem {M : Set (X → ℝ)} (hM : IsMultiplicativeClass M)
    {f g : X → ℝ} (hf : f ∈ generatedBoundedMonotoneClass M)
    (hg : g ∈ generatedBoundedMonotoneClass M) :
    f * g ∈ generatedBoundedMonotoneClass M := by
  sorry

/-- The bounded monotone class generated by a multiplicative class of bounded functions is closed
under pointwise absolute value. -/
theorem generatedBoundedMonotoneClass_abs_mem {M : Set (X → ℝ)} (hM : IsMultiplicativeClass M)
    {f : X → ℝ} (hf : f ∈ generatedBoundedMonotoneClass M) :
    |f| ∈ generatedBoundedMonotoneClass M := by
  sorry

/-- **Multiplicative functional monotone class theorem** (Dellacherie–Meyer I.21–22). If a bounded
monotone class `H` contains a multiplicative class `M` of bounded real functions, then `H`
contains every bounded function measurable with respect to `generateFromFunctions M`. -/
theorem IsBoundedMonotoneClass.mem_of_multiplicativeClass {M : Set (X → ℝ)}
    (hM : IsMultiplicativeClass M) {H : Set (X → ℝ)} (hH : IsBoundedMonotoneClass H)
    (hMH : M ⊆ H) {f : X → ℝ} (hf : Measurable[generateFromFunctions M] f)
    (hbdd : ∃ C : ℝ, ∀ x, |f x| ≤ C) : f ∈ H := by
  sorry

/-- Eliminator form of Dellacherie–Meyer's multiplicative functional monotone class theorem,
carrying measurability and boundedness hypotheses into every closure step. -/
@[elab_as_elim]
theorem measurable_bounded_mul_induction {m : MeasurableSpace X}
    {M : Set (X → ℝ)} (hm : m = generateFromFunctions M) (hM : IsMultiplicativeClass M)
    {motive : (X → ℝ) → Prop}
    (mem : ∀ f ∈ M, motive f)
    (one : motive 1)
    (add : ∀ ⦃f g : X → ℝ⦄, Measurable[m] f → Measurable[m] g →
      (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
      motive f → motive g → motive (f + g))
    (smul : ∀ (c : ℝ) ⦃f : X → ℝ⦄, Measurable[m] f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      motive f → motive (c • f))
    (monotone_limit : ∀ ⦃f : ℕ → X → ℝ⦄ ⦃g : X → ℝ⦄ (C : ℝ),
      (∀ n, Measurable[m] (f n)) → (∀ n x, 0 ≤ f n x) → (∀ n x, f n x ≤ C) → Monotone f →
      (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) →
      (∀ n, motive (f n)) → motive g)
    {g : X → ℝ} (hg : Measurable[m] g) (hbdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    motive g := by
  sorry

/-- On a pseudometric space with its Borel σ-algebra, every bounded monotone class containing all
bounded continuous real functions contains all bounded Borel measurable real functions. -/
theorem IsBoundedMonotoneClass.mem_of_boundedContinuousFunction
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {H : Set (X → ℝ)} (hH : IsBoundedMonotoneClass H)
    (hcont : ∀ f : BoundedContinuousFunction X ℝ, (f : X → ℝ) ∈ H)
    {f : X → ℝ} (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ x, |f x| ≤ C) : f ∈ H := by
  sorry

end MultiplicativeMonotoneClass

/-! ### §1.3 Conical `ℝ≥0∞`-valued monotone class theorem -/

section ConicalMonotoneClass

variable {X : Type*}

/-- A monotone cone of `ℝ≥0∞`-valued functions on `X` contains `1` and is closed under addition,
`ℝ≥0`-scaling, unit complementation `1 - f` for `[0, 1]`-valued members, and countable monotone
increasing suprema. -/
structure IsMonotoneCone (K : Set (X → ℝ≥0∞)) : Prop where
  /-- The constant function `1` belongs to `K`. -/
  one_mem : (1 : X → ℝ≥0∞) ∈ K
  /-- `K` is closed under pointwise addition. -/
  add_mem : ∀ ⦃f g : X → ℝ≥0∞⦄, f ∈ K → g ∈ K → f + g ∈ K
  /-- `K` is closed under `ℝ≥0` scalar multiplication. -/
  smul_mem : ∀ (c : ℝ≥0) ⦃f : X → ℝ≥0∞⦄, f ∈ K → c • f ∈ K
  /-- `K` is closed under unit complementation `1 - f` of `[0, 1]`-valued members. -/
  sub_one_mem : ∀ ⦃f : X → ℝ≥0∞⦄, f ∈ K → (∀ x, f x ≤ 1) → (fun x ↦ 1 - f x) ∈ K
  /-- `K` is closed under countable monotone increasing suprema. -/
  iSup_mem : ∀ ⦃f : ℕ → X → ℝ≥0∞⦄, (∀ n, f n ∈ K) → Monotone f →
    (fun x ↦ ⨆ n, f n x) ∈ K

namespace IsMonotoneCone

variable {K : Set (X → ℝ≥0∞)}

/-- A monotone cone contains `0`. -/
theorem zero_mem (hK : IsMonotoneCone K) : (0 : X → ℝ≥0∞) ∈ K := by
  simpa using hK.smul_mem 0 hK.one_mem

/-- A monotone cone is closed under scaling by any `c : ℝ≥0∞`, including `∞`. -/
theorem ennreal_smul_mem (hK : IsMonotoneCone K) (c : ℝ≥0∞) {f : X → ℝ≥0∞} (hf : f ∈ K) :
    (fun x ↦ c * f x) ∈ K := by
  sorry

end IsMonotoneCone

/-- A monotone cone localized to a spanning sequence `A : ℕ → Set X`: proper subtraction is only
required for ordered pairs dominated by `(A n).indicator 1`. This accommodates σ-finite measures
and s-finite kernels where global subtraction fails because `∫⁻ 1 = ∞`. -/
structure IsLocalizedMonotoneCone (A : ℕ → Set X) (K : Set (X → ℝ≥0∞)) : Prop where
  /-- The constant function `0` belongs to `K`. -/
  zero_mem : (0 : X → ℝ≥0∞) ∈ K
  /-- `K` is closed under pointwise addition. -/
  add_mem : ∀ ⦃f g : X → ℝ≥0∞⦄, f ∈ K → g ∈ K → f + g ∈ K
  /-- `K` is closed under `ℝ≥0` scalar multiplication. -/
  smul_mem : ∀ (c : ℝ≥0) ⦃f : X → ℝ≥0∞⦄, f ∈ K → c • f ∈ K
  /-- `K` is closed under countable monotone increasing suprema. -/
  iSup_mem : ∀ ⦃f : ℕ → X → ℝ≥0∞⦄, (∀ n, f n ∈ K) → Monotone f →
    (fun x ↦ ⨆ n, f n x) ∈ K
  /-- `K` is closed under proper subtraction for ordered pairs dominated by `(A n).indicator 1`. -/
  tsub_mem : ∀ (n : ℕ) ⦃f g : X → ℝ≥0∞⦄, f ∈ K → g ∈ K → f ≤ g →
    (∀ x, g x ≤ (A n).indicator (1 : X → ℝ≥0∞) x) → (fun x ↦ g x - f x) ∈ K

/-- **Conical `ℝ≥0∞`-valued monotone class theorem (π-system form).** A monotone cone containing the
indicators of a π-system `C` contains every `generateFrom C`-measurable `ℝ≥0∞`-valued function,
including unbounded and `∞`-valued functions. -/
theorem IsMonotoneCone.mem_of_measurable {C : Set (Set X)} (hC : IsPiSystem C)
    {K : Set (X → ℝ≥0∞)} (hK : IsMonotoneCone K)
    (hCK : ∀ s ∈ C, s.indicator (1 : X → ℝ≥0∞) ∈ K)
    {f : X → ℝ≥0∞} (hf : Measurable[generateFrom C] f) : f ∈ K := by
  sorry

/-- **Localized (σ-finite) conical monotone class theorem.** If `A : ℕ → Set X` is a countable cover
of `X` by sets in a π-system `C` and `K` is a localized monotone cone containing the indicators of
`C`, then `K` contains every `generateFrom C`-measurable `ℝ≥0∞`-valued function. -/
theorem IsLocalizedMonotoneCone.mem_of_measurable {C : Set (Set X)} (hC : IsPiSystem C)
    {A : ℕ → Set X} (hAC : ∀ n, A n ∈ C) (hA : ⋃ n, A n = Set.univ)
    {K : Set (X → ℝ≥0∞)} (hK : IsLocalizedMonotoneCone A K)
    (hCK : ∀ s ∈ C, s.indicator (1 : X → ℝ≥0∞) ∈ K)
    {f : X → ℝ≥0∞} (hf : Measurable[generateFrom C] f) : f ∈ K := by
  sorry

/-- Multiplicative-class conical monotone class theorem: if a monotone cone `K` contains
`ENNReal.ofReal ∘ f` for every nonnegative function `f` in a multiplicative class `M`, then `K`
contains every `generateFromFunctions M`-measurable `ℝ≥0∞`-valued function. -/
theorem IsMonotoneCone.mem_of_multiplicativeClass {M : Set (X → ℝ)}
    (hM : IsMultiplicativeClass M) (hM_nonneg : ∀ f ∈ M, ∀ x, 0 ≤ f x)
    {K : Set (X → ℝ≥0∞)} (hK : IsMonotoneCone K)
    (hMK : ∀ f ∈ M, (fun x ↦ ENNReal.ofReal (f x)) ∈ K)
    {g : X → ℝ≥0∞} (hg : Measurable[generateFromFunctions M] g) : g ∈ K := by
  sorry

/-- Eliminator form of the `ℝ≥0∞` conical π-system monotone class theorem, carrying `Measurable[m]`
hypotheses into every closure step. -/
@[elab_as_elim]
theorem measurable_ennreal_piSystem_induction {m : MeasurableSpace X}
    {C : Set (Set X)} (hm : m = generateFrom C) (hC : IsPiSystem C)
    {motive : (X → ℝ≥0∞) → Prop}
    (one : motive 1)
    (indicator : ∀ s ∈ C, motive (s.indicator 1))
    (add : ∀ ⦃f g : X → ℝ≥0∞⦄, Measurable[m] f → Measurable[m] g →
      motive f → motive g → motive (f + g))
    (smul : ∀ (c : ℝ≥0) ⦃f : X → ℝ≥0∞⦄, Measurable[m] f → motive f → motive (c • f))
    (sub_one : ∀ ⦃f : X → ℝ≥0∞⦄, Measurable[m] f → (∀ x, f x ≤ 1) →
      motive f → motive (fun x ↦ 1 - f x))
    (iSup : ∀ ⦃f : ℕ → X → ℝ≥0∞⦄, (∀ n, Measurable[m] (f n)) → Monotone f →
      (∀ n, motive (f n)) → motive (fun x ↦ ⨆ n, f n x))
    {f : X → ℝ≥0∞} (hf : Measurable[m] f) :
    motive f := by
  sorry

end ConicalMonotoneClass

/-! ### §1.4 Application templates: measures, products, kernels, conditional expectations and processes -/

section ApplicationTemplates

/-- Two finite measures of equal total mass whose integrals agree on a multiplicative class `M`
generating the σ-algebra are equal. -/
theorem measure_eq_of_integral_eq_on_mulClass {α : Type*} [mα : MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M : Set (α → ℝ)} (hM : IsMultiplicativeClass M) (hgen : mα = generateFromFunctions M)
    (huniv : μ Set.univ = ν Set.univ)
    (hEq : ∀ f ∈ M, ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν := by
  sorry

/-- σ-finite measure equality from a generating multiplicative class with a strictly positive
integrable weight: if `w : α → ℝ` is strictly positive, measurable, and integrable against both `μ`
and `ν`, then equality of `∫ w ∂μ = ∫ w ∂ν` and `∫ f * w ∂μ = ∫ f * w ∂ν` across `f ∈ M` implies
`μ = ν`. -/
theorem measure_ext_of_sigmaFinite_integral_eq_of_mul {α : Type*} [mα : MeasurableSpace α]
    {μ ν : Measure α} {M : Set (α → ℝ)} (hM : IsMultiplicativeClass M)
    (hgen : mα = generateFromFunctions M)
    {w : α → ℝ} (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (hw_μ : Integrable w μ) (hw_ν : Integrable w ν)
    (hw_eq : ∫ x, w x ∂μ = ∫ x, w x ∂ν)
    (hEq : ∀ f ∈ M, ∫ x, f x * w x ∂μ = ∫ x, f x * w x ∂ν) : μ = ν := by
  sorry

/-- Two finite measures on a product `α × β` of equal total mass whose integrals agree on all
elementary products `(x, y) ↦ f x * g y` of bounded measurable functions are equal. -/
theorem measure_prod_eq_of_integral_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ρ₁ ρ₂ : Measure (α × β)} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (huniv : ρ₁ Set.univ = ρ₂ Set.univ)
    (hEq : ∀ (f : α → ℝ) (g : β → ℝ), Measurable f → Measurable g →
      (∃ C, ∀ x, |f x| ≤ C) → (∃ D, ∀ y, |g y| ≤ D) →
      ∫ p, f p.1 * g p.2 ∂ρ₁ = ∫ p, f p.1 * g p.2 ∂ρ₂) : ρ₁ = ρ₂ := by
  sorry

/-- Two measures that agree and are finite on a countable spanning sequence inside a generating
π-system have equal Lebesgue integrals on every measurable `ℝ≥0∞`-valued function. -/
theorem lintegral_eq_of_eq_on_piSystem_spanning {α : Type*} [mα : MeasurableSpace α]
    {μ ν : Measure α} {C : Set (Set α)} (hC : IsPiSystem C) (hgen : mα = generateFrom C)
    {A : ℕ → Set α} (hAC : ∀ n, A n ∈ C) (hA : ⋃ n, A n = Set.univ)
    (hfin : ∀ n, μ (A n) < ∞) (hEq : ∀ s ∈ C, μ s = ν s)
    {f : α → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, f x ∂μ = ∫⁻ x, f x ∂ν := by
  sorry

/-- Two finite kernels with matching total mass whose integrals agree pointwise on a
multiplicative class generating the target σ-algebra are equal. -/
theorem kernel_eq_of_integral_eq_on_mulClass {α β : Type*} [MeasurableSpace α]
    [mβ : MeasurableSpace β] {κ η : Kernel α β} [IsFiniteKernel κ] [IsFiniteKernel η]
    {M : Set (β → ℝ)} (hM : IsMultiplicativeClass M) (hgen : mβ = generateFromFunctions M)
    (huniv : ∀ a, κ a Set.univ = η a Set.univ)
    (hEq : ∀ a, ∀ f ∈ M, ∫ b, f b ∂κ a = ∫ b, f b ∂η a) : κ = η := by
  sorry

/-- Conditional expectations of two integrable functions given a sub-σ-algebra `m ≤ m₀` generated by
a multiplicative class `M` agree almost everywhere whenever their expectations and all products
with `g ∈ M` have the same integral. -/
theorem condExp_ae_eq_of_integral_mul_eq_on_mulClass {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]
    {M : Set (Ω → ℝ)} (hM : IsMultiplicativeClass M) (hgen : m = generateFromFunctions M)
    {X Y : Ω → ℝ} (hX : Integrable X μ) (hY : Integrable Y μ)
    (hmean : ∫ ω, X ω ∂μ = ∫ ω, Y ω ∂μ)
    (hEq : ∀ g ∈ M, ∫ ω, g ω * X ω ∂μ = ∫ ω, g ω * Y ω ∂μ) :
    μ[X | m] =ᵐ[μ] μ[Y | m] := by
  sorry

/-- Parametrized kernel-integral measurability and stochastic-process induction template: if a
sub-σ-algebra `m` on `α × β` is generated by a multiplicative class `M` of bounded functions and
`κ : Kernel α β` is a finite kernel, then `a ↦ ∫ b, f (a, b) ∂κ a` is measurable for every bounded
`m`-measurable `f` as soon as it is measurable for every `f ∈ M`. -/
theorem measurable_integral_kernel_of_mulClass {α β : Type*} [mα : MeasurableSpace α]
    [mβ : MeasurableSpace β] {m : MeasurableSpace (α × β)} (hm : m ≤ mα.prod mβ)
    (κ : Kernel α β) [IsFiniteKernel κ]
    {M : Set (α × β → ℝ)} (hM : IsMultiplicativeClass M) (hgen : m = generateFromFunctions M)
    (hmeas : ∀ f ∈ M, Measurable (fun a ↦ ∫ b, f (a, b) ∂κ a))
    {f : α × β → ℝ} (hf : Measurable[m] f) (hbdd : ∃ C : ℝ, ∀ p, |f p| ≤ C) :
    Measurable (fun a ↦ ∫ b, f (a, b) ∂κ a) := by
  sorry

/-- **Bounded predictable process induction** on `ι × Ω` for any linearly ordered time index with
bottom element `⊥`: extends a bounded-monotone-class property from predictable rectangles
`{⊥} × F₀` (`F₀ ∈ 𝓕 ⊥`) and `(s, ∞) × F_s` (`F_s ∈ 𝓕 s`) to all bounded predictable real
processes. -/
@[elab_as_elim]
theorem predictable_bounded_induction {ι Ω : Type*} [LinearOrder ι] [OrderBot ι]
    {mΩ : MeasurableSpace Ω} (𝓕 : Filtration ι mΩ)
    {motive : (ι × Ω → ℝ) → Prop}
    (one : motive 1)
    (bot_rect : ∀ ⦃A : Set Ω⦄, MeasurableSet[𝓕 ⊥] A →
      motive (({⊥} ×ˢ A : Set (ι × Ω)).indicator 1))
    (Ioi_rect : ∀ (s : ι) ⦃A : Set Ω⦄, MeasurableSet[𝓕 s] A →
      motive ((Ioi s ×ˢ A : Set (ι × Ω)).indicator 1))
    (add : ∀ ⦃X Y : ι × Ω → ℝ⦄, Measurable[𝓕.predictable] X → Measurable[𝓕.predictable] Y →
      (∃ C : ℝ, ∀ p, |X p| ≤ C) → (∃ C : ℝ, ∀ p, |Y p| ≤ C) →
      motive X → motive Y → motive (X + Y))
    (smul : ∀ (c : ℝ) ⦃X : ι × Ω → ℝ⦄, Measurable[𝓕.predictable] X →
      (∃ C : ℝ, ∀ p, |X p| ≤ C) → motive X → motive (c • X))
    (monotone_limit : ∀ ⦃X : ℕ → ι × Ω → ℝ⦄ ⦃Y : ι × Ω → ℝ⦄ (C : ℝ),
      (∀ n, Measurable[𝓕.predictable] (X n)) → (∀ n p, 0 ≤ X n p) → (∀ n p, X n p ≤ C) →
      Monotone X → (∀ p, Tendsto (fun n ↦ X n p) atTop (𝓝 (Y p))) →
      (∀ n, motive (X n)) → motive Y)
    {X : ι × Ω → ℝ} (hX : Measurable[𝓕.predictable] X) (hbdd : ∃ C : ℝ, ∀ p, |X p| ≤ C) :
    motive X := by
  sorry

/-- **Bounded predictable process induction from bounded predictable rectangles `(s, t] × F_s`**
when `(atTop : Filter ι)` is countably generated (covering `ℕ`, `ℝ≥0`, and compact intervals
`[0, T]`). -/
@[elab_as_elim]
theorem predictable_bounded_Ioc_induction {ι Ω : Type*} [LinearOrder ι] [OrderBot ι]
    [(atTop : Filter ι).IsCountablyGenerated]
    {mΩ : MeasurableSpace Ω} (𝓕 : Filtration ι mΩ)
    {motive : (ι × Ω → ℝ) → Prop}
    (one : motive 1)
    (bot_rect : ∀ ⦃A : Set Ω⦄, MeasurableSet[𝓕 ⊥] A →
      motive (({⊥} ×ˢ A : Set (ι × Ω)).indicator 1))
    (Ioc_rect : ∀ (s t : ι) ⦃A : Set Ω⦄, MeasurableSet[𝓕 s] A →
      motive ((Ioc s t ×ˢ A : Set (ι × Ω)).indicator 1))
    (add : ∀ ⦃X Y : ι × Ω → ℝ⦄, Measurable[𝓕.predictable] X → Measurable[𝓕.predictable] Y →
      (∃ C : ℝ, ∀ p, |X p| ≤ C) → (∃ C : ℝ, ∀ p, |Y p| ≤ C) →
      motive X → motive Y → motive (X + Y))
    (smul : ∀ (c : ℝ) ⦃X : ι × Ω → ℝ⦄, Measurable[𝓕.predictable] X →
      (∃ C : ℝ, ∀ p, |X p| ≤ C) → motive X → motive (c • X))
    (monotone_limit : ∀ ⦃X : ℕ → ι × Ω → ℝ⦄ ⦃Y : ι × Ω → ℝ⦄ (C : ℝ),
      (∀ n, Measurable[𝓕.predictable] (X n)) → (∀ n p, 0 ≤ X n p) → (∀ n p, X n p ≤ C) →
      Monotone X → (∀ p, Tendsto (fun n ↦ X n p) atTop (𝓝 (Y p))) →
      (∀ n, motive (X n)) → motive Y)
    {X : ι × Ω → ℝ} (hX : Measurable[𝓕.predictable] X) (hbdd : ∃ C : ℝ, ∀ p, |X p| ≤ C) :
    motive X := by
  sorry

end ApplicationTemplates

/-! ## Layer 2: Completed product measures and completed Fubini–Tonelli -/

/-! ### §2.1 Comparing the product of completions and the completion of the product -/

section CompletedProductComparison

variable {α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]

/-- The σ-algebra `(ℱ ⊗ 𝒢)_{μ × ν}` of `(μ.prod ν)`-null measurable sets carried on `α × β`. -/
@[instance_reducible]
def prodCompletionMeasurableSpace (μ : Measure α) (ν : Measure β) : MeasurableSpace (α × β) :=
  NullMeasurableSpace.instMeasurableSpace (α := α × β) (μ := μ.prod ν)

/-- The product of the completed σ-algebras `ℱ_μ ⊗ 𝒢_ν` carried on `α × β`. -/
@[instance_reducible]
def completionProdMeasurableSpace (μ : Measure α) (ν : Measure β) : MeasurableSpace (α × β) :=
  @Prod.instMeasurableSpace α β
    (NullMeasurableSpace.instMeasurableSpace (α := α) (μ := μ))
    (NullMeasurableSpace.instMeasurableSpace (α := β) (μ := ν))

/-- The canonical identity map from the completion of the product space to the product of the
completed factor spaces. -/
def toCompletionProd (μ : Measure α) (ν : Measure β)
    (z : NullMeasurableSpace (α × β) (μ.prod ν)) :
    NullMeasurableSpace α μ × NullMeasurableSpace β ν :=
  ((z : α × β).1, (z : α × β).2)

/-- The completion of a σ-finite measure is σ-finite. -/
theorem sigmaFinite_completion (μ : Measure α) [SigmaFinite μ] :
    SigmaFinite μ.completion := by
  sorry

/-- The completion of an s-finite measure is s-finite. -/
theorem sFinite_completion (μ : Measure α) [SFinite μ] :
    SFinite μ.completion := by
  sorry

/-- The product of the completed σ-algebras is contained in the completed product σ-algebra:
`ℱ_μ ⊗ 𝒢_ν ≤ (ℱ ⊗ 𝒢)_{μ × ν}`, for arbitrary measures `μ` and `ν`. -/
theorem completionProdMeasurableSpace_le_prodCompletionMeasurableSpace
    (μ : Measure α) (ν : Measure β) :
    completionProdMeasurableSpace μ ν ≤ prodCompletionMeasurableSpace μ ν := by
  sorry

/-- The canonical map `toCompletionProd μ ν` is measurable for all measures `μ` and `ν`. -/
theorem measurable_toCompletionProd (μ : Measure α) (ν : Measure β) :
    Measurable (toCompletionProd μ ν) := by
  sorry

/-- For s-finite `ν`, `toCompletionProd μ ν` is measure-preserving from `(μ.prod ν).completion` to
`μ.completion.prod ν.completion`: the two product measures agree on `ℱ_μ ⊗ 𝒢_ν`. -/
theorem measurePreserving_toCompletionProd (μ : Measure α) (ν : Measure β) [SFinite ν] :
    MeasurePreserving (toCompletionProd μ ν)
      (μ.prod ν).completion (μ.completion.prod ν.completion) := by
  sorry

/-- For s-finite `ν`, the product of completions `μ.completion.prod ν.completion` agrees as an outer
measure with `μ.prod ν` on every subset of `α × β`. -/
theorem prod_completion_apply_eq_prod (μ : Measure α) (ν : Measure β) [SFinite ν]
    (s : Set (α × β)) :
    (μ.completion.prod ν.completion) s = (μ.prod ν) s := by
  sorry

/-- For s-finite `ν`, the product of completions and the raw product have the exact same null
measurable sets, so completing `μ.completion.prod ν.completion` yields `(μ.prod ν).completion`. -/
theorem nullMeasurableSet_prod_completion_iff (μ : Measure α) (ν : Measure β) [SFinite ν]
    (s : Set (α × β)) :
    @NullMeasurableSet (NullMeasurableSpace α μ × NullMeasurableSpace β ν) _ s
      (μ.completion.prod ν.completion) ↔ NullMeasurableSet s (μ.prod ν) := by
  sorry

/-- **General strict-inclusion criterion.** Whenever `μ` admits a non-null-measurable set `V` and
`ν` admits a nonempty null set `B`, `ℱ_μ ⊗ 𝒢_ν < (ℱ ⊗ 𝒢)_{μ × ν}`, witnessed by `V ×ˢ B`. -/
theorem completionProdMeasurableSpace_lt_of_not_nullMeasurableSet
    {μ : Measure α} {ν : Measure β} {V : Set α} (hV : ¬ NullMeasurableSet V μ)
    {B : Set β} (hBne : B.Nonempty) (hB0 : ν B = 0) :
    completionProdMeasurableSpace μ ν < prodCompletionMeasurableSpace μ ν := by
  sorry

/-- Existence of a Vitali non-Lebesgue-measurable subset of `[0, 1]`. -/
theorem exists_not_nullMeasurableSet_volume_real :
    ∃ V : Set ℝ, V ⊆ Icc 0 1 ∧ ¬ NullMeasurableSet V (volume : Measure ℝ) := by
  sorry

/-- The product of two copies of completed one-dimensional Lebesgue measure is not complete:
for non-Lebesgue-measurable `V ⊆ ℝ`, `{0} ×ˢ V` is null yet not measurable in
`ℒ(ℝ) ⊗ ℒ(ℝ)`. -/
theorem not_isComplete_volume_completion_prod :
    ¬ ((volume : Measure ℝ).completion.prod (volume : Measure ℝ).completion).IsComplete := by
  sorry

/-- The σ-algebra inclusion `ℒ(ℝ) ⊗ ℒ(ℝ) < (ℬ(ℝ) ⊗ ℬ(ℝ))_{vol × vol}` is strict. -/
theorem completionProdMeasurableSpace_lt_prodCompletionMeasurableSpace_real :
    completionProdMeasurableSpace (volume : Measure ℝ) (volume : Measure ℝ) <
      prodCompletionMeasurableSpace (volume : Measure ℝ) (volume : Measure ℝ) := by
  sorry

end CompletedProductComparison

/-! ### §2.2 Null sections and the completed Tonelli theorem -/

section CompletedTonelli

variable {α β γ E : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every `ρ`-null-measurable function into a countably generated measurable space `γ` agrees
`ρ`-almost everywhere with a measurable function. -/
theorem exists_measurable_ae_eq_of_nullMeasurable [CountablyGenerated γ]
    {ρ : Measure α} {f : α → γ} (hf : NullMeasurable f ρ) :
    ∃ f₀ : α → γ, Measurable f₀ ∧ f =ᵐ[ρ] f₀ := by
  sorry

/-- Completing a measure leaves every Lebesgue integral unchanged. -/
theorem lintegral_completion_eq (μ : Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x : NullMeasurableSpace α μ, f x ∂μ.completion = ∫⁻ x, f x ∂μ := by
  sorry

/-- Completing a measure preserves Bochner integrability into any normed group. -/
theorem integrable_completion_iff (μ : Measure α) (f : α → E) :
    Integrable (α := NullMeasurableSpace α μ) f μ.completion ↔ Integrable f μ := by
  sorry

/-- Completing a measure leaves every Bochner integral unchanged. -/
theorem integral_completion_eq (μ : Measure α) (f : α → E) :
    ∫ x : NullMeasurableSpace α μ, f x ∂μ.completion = ∫ x, f x ∂μ := by
  sorry

/-- Almost every vertical section of a `(μ.prod ν)`-null set (not assumed measurable) is `ν`-null.
-/
theorem ae_measure_prodMk_left_eq_zero_of_null {μ : Measure α} {ν : Measure β} [SFinite ν]
    {N : Set (α × β)} (hN : (μ.prod ν) N = 0) :
    ∀ᵐ x ∂μ, ν (Prod.mk x ⁻¹' N) = 0 := by
  sorry

/-- Almost every vertical section of a completed-product measurable set is `ν`-null measurable. -/
theorem ae_nullMeasurableSet_prodMk_left {μ : Measure α} {ν : Measure β} [SFinite ν]
    {s : Set (α × β)} (hs : NullMeasurableSet s (μ.prod ν)) :
    ∀ᵐ x ∂μ, NullMeasurableSet (Prod.mk x ⁻¹' s) ν := by
  sorry

/-- For a completed-product measurable set `s`, the section-measure function
`x ↦ ν.completion (Prod.mk x ⁻¹' s)` is `μ`-null measurable. -/
theorem nullMeasurable_measure_prodMk_left {μ : Measure α} {ν : Measure β} [SFinite ν]
    {s : Set (α × β)} (hs : NullMeasurableSet s (μ.prod ν)) :
    NullMeasurable (fun x : α ↦ ν.completion (Prod.mk x ⁻¹' s)) μ := by
  sorry

/-- The completed product measure of a completed-product measurable set is the completed integral
of its vertical section measures. -/
theorem completion_prod_apply {μ : Measure α} {ν : Measure β} [SFinite ν]
    {s : Set (α × β)} (hs : NullMeasurableSet s (μ.prod ν)) :
    (μ.prod ν).completion s =
      ∫⁻ x : NullMeasurableSpace α μ, ν.completion (Prod.mk x ⁻¹' s) ∂μ.completion := by
  sorry

/-- Almost every vertical slice of a `(μ.prod ν)`-null measurable `ℝ≥0∞`-valued function is
`ν`-null measurable. -/
theorem NullMeasurable.ae_prodMk_left_ennreal {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : α × β → ℝ≥0∞} (hf : NullMeasurable f (μ.prod ν)) :
    ∀ᵐ x ∂μ, NullMeasurable (fun y ↦ f (x, y)) ν := by
  sorry

/-- For a `(μ.prod ν)`-null measurable `ℝ≥0∞`-valued function `f`, the inner completed Lebesgue
integral `x ↦ ∫⁻ y, f (x, y) ∂ν.completion` is `μ`-null measurable. -/
theorem NullMeasurable.lintegral_prod_right_completion {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : α × β → ℝ≥0∞} (hf : NullMeasurable f (μ.prod ν)) :
    NullMeasurable (fun x : α ↦ ∫⁻ y : NullMeasurableSpace β ν, f (x, y) ∂ν.completion) μ := by
  sorry

/-- **Completed Tonelli theorem (right-first form).** Only `[SFinite ν]` is required. -/
theorem lintegral_completion_prod {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : α × β → ℝ≥0∞} (hf : NullMeasurable f (μ.prod ν)) :
    ∫⁻ z : NullMeasurableSpace (α × β) (μ.prod ν), f z ∂(μ.prod ν).completion =
      ∫⁻ x : NullMeasurableSpace α μ,
        ∫⁻ y : NullMeasurableSpace β ν, f (x, y) ∂ν.completion ∂μ.completion := by
  sorry

/-- **Completed Tonelli theorem (symmetric order).** Both `[SFinite μ]` and `[SFinite ν]` are
required. -/
theorem lintegral_completion_prod_symm {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → ℝ≥0∞} (hf : NullMeasurable f (μ.prod ν)) :
    ∫⁻ z : NullMeasurableSpace (α × β) (μ.prod ν), f z ∂(μ.prod ν).completion =
      ∫⁻ y : NullMeasurableSpace β ν,
        ∫⁻ x : NullMeasurableSpace α μ, f (x, y) ∂μ.completion ∂ν.completion := by
  sorry

end CompletedTonelli

/-! ### §2.3 Completed Fubini theorem for Bochner integrals -/

section CompletedFubini

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a function strongly measurable on the completed product space (hence with separable range),
almost every vertical slice is strongly measurable on `NullMeasurableSpace β ν`. -/
theorem StronglyMeasurable.ae_prodMk_left_completion {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : NullMeasurableSpace (α × β) (μ.prod ν) → E} (hf : StronglyMeasurable f) :
    ∀ᵐ x ∂μ.completion,
      StronglyMeasurable (fun y : NullMeasurableSpace β ν ↦ f (x, y)) := by
  sorry

/-- For a function strongly measurable on the completed product space into an arbitrary real normed
space `E`, the vertical Bochner integral `x ↦ ∫ y, f (x, y) ∂ν.completion` is strongly measurable on
`NullMeasurableSpace α μ`. -/
theorem StronglyMeasurable.integral_prod_right_completion {μ : Measure α} {ν : Measure β}
    [SFinite ν] {f : NullMeasurableSpace (α × β) (μ.prod ν) → E} (hf : StronglyMeasurable f) :
    StronglyMeasurable
      (fun x : NullMeasurableSpace α μ ↦
        ∫ y : NullMeasurableSpace β ν, f (x, y) ∂ν.completion) := by
  sorry

/-- For a second-countable target space `E`, mere completed-product integrability (without
pointwise `StronglyMeasurable f`) guarantees `μ`-a.e. slice strong measurability and integrability
together with `NullMeasurableSpace α μ`-strong measurability and integrability of the partial
Bochner integral. -/
theorem stronglyMeasurable_and_integrable_completion_integral_prod_right
    [SecondCountableTopology E] {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : NullMeasurableSpace (α × β) (μ.prod ν) → E}
    (hf : Integrable f (μ.prod ν).completion) :
    (∀ᵐ x ∂μ.completion,
      StronglyMeasurable (fun y : NullMeasurableSpace β ν ↦ f (x, y)) ∧
        Integrable (fun y : NullMeasurableSpace β ν ↦ f (x, y)) ν.completion) ∧
      StronglyMeasurable
        (fun x : NullMeasurableSpace α μ ↦
          ∫ y : NullMeasurableSpace β ν, f (x, y) ∂ν.completion) ∧
      Integrable
        (fun x : NullMeasurableSpace α μ ↦
          ∫ y : NullMeasurableSpace β ν, f (x, y) ∂ν.completion) μ.completion := by
  sorry

/-- Completed Fubini integrability criterion: an a.e. strongly measurable function on the completed
product is integrable iff almost every vertical slice is `ν.completion`-integrable and its norm
integral is `μ.completion`-integrable. -/
theorem integrable_completion_prod_iff {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : NullMeasurableSpace (α × β) (μ.prod ν) → E}
    (hf : AEStronglyMeasurable f (μ.prod ν).completion) :
    Integrable f (μ.prod ν).completion ↔
      (∀ᵐ x ∂μ.completion, Integrable (fun y : NullMeasurableSpace β ν ↦ f (x, y)) ν.completion) ∧
      Integrable (fun x : NullMeasurableSpace α μ ↦
        ∫ y : NullMeasurableSpace β ν, ‖f (x, y)‖ ∂ν.completion) μ.completion := by
  sorry

/-- **Completed Fubini theorem (right-first Bochner integral).** Only `[SFinite ν]` is required. -/
theorem integral_completion_prod {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : NullMeasurableSpace (α × β) (μ.prod ν) → E}
    (hf : Integrable f (μ.prod ν).completion) :
    ∫ z : NullMeasurableSpace (α × β) (μ.prod ν), f z ∂(μ.prod ν).completion =
      ∫ x : NullMeasurableSpace α μ,
        ∫ y : NullMeasurableSpace β ν, f (x, y) ∂ν.completion ∂μ.completion := by
  sorry

/-- **Completed Fubini theorem (symmetric order).** -/
theorem integral_completion_prod_symm {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : NullMeasurableSpace (α × β) (μ.prod ν) → E}
    (hf : Integrable f (μ.prod ν).completion) :
    ∫ z : NullMeasurableSpace (α × β) (μ.prod ν), f z ∂(μ.prod ν).completion =
      ∫ y : NullMeasurableSpace β ν,
        ∫ x : NullMeasurableSpace α μ, f (x, y) ∂μ.completion ∂ν.completion := by
  sorry

/-- **Completed Fubini swap of iterated integrals.** -/
theorem integral_completion_integral_swap {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : NullMeasurableSpace (α × β) (μ.prod ν) → E}
    (hf : Integrable f (μ.prod ν).completion) :
    ∫ x : NullMeasurableSpace α μ,
        ∫ y : NullMeasurableSpace β ν, f (x, y) ∂ν.completion ∂μ.completion =
      ∫ y : NullMeasurableSpace β ν,
        ∫ x : NullMeasurableSpace α μ, f (x, y) ∂μ.completion ∂ν.completion := by
  sorry

/-- **Completed Fubini theorem for real-valued null-measurable functions** (Folland Theorem 2.39;
Cohn §5.2): slice null-measurability, outer-integral null-measurability, and iterated integral
equality. -/
theorem integral_completion_prod_real {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → ℝ} (hf : NullMeasurable f (μ.prod ν))
    (hint : Integrable (α := NullMeasurableSpace (α × β) (μ.prod ν)) f (μ.prod ν).completion) :
    (∀ᵐ x ∂μ, NullMeasurable (fun y ↦ f (x, y)) ν ∧
      Integrable (α := NullMeasurableSpace β ν) (fun y ↦ f (x, y)) ν.completion) ∧
    NullMeasurable (fun x : α ↦ ∫ y : NullMeasurableSpace β ν, f (x, y) ∂ν.completion) μ ∧
    ∫ z : NullMeasurableSpace (α × β) (μ.prod ν), f z ∂(μ.prod ν).completion =
      ∫ x : NullMeasurableSpace α μ,
        ∫ y : NullMeasurableSpace β ν, f (x, y) ∂ν.completion ∂μ.completion := by
  sorry

end CompletedFubini

/-! ## Layer 3: Vitali–Hahn–Saks theorem and σ-finite Dunford–Pettis compactness -/

/-! ### §3.1 Completeness and the Baire property of the space of measured sets -/

section MeasuredSetsComplete

variable {α E 𝕜 : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [RCLike 𝕜]

/-- **Fast-Cauchy Borel–Cantelli convergence in symmetric difference.** If `(s_k)` in
`TauCeti.FiniteMeasuredSets μ` satisfies `∑' k, edist (s k) (s (k + 1)) ≠ ∞`, then `limsup` of the
sets lies in `TauCeti.FiniteMeasuredSets μ` and is the limit of `s`. -/
theorem exists_tendsto_finiteMeasuredSets_of_tsum_edist_ne_top {μ : Measure α}
    (s : ℕ → TauCeti.FiniteMeasuredSets μ)
    (hsum : (∑' k, edist (s k) (s (k + 1))) ≠ ∞) :
    ∃ t : TauCeti.FiniteMeasuredSets μ, (t : Set α) = limsup (fun k ↦ (s k : Set α)) atTop ∧
      Tendsto s atTop (𝓝 t) := by
  sorry

/-- For a finite measure `μ`, `MeasuredSets μ` and its `SeparationQuotient` are complete
pseudometric/metric spaces. -/
theorem completeSpace_measuredSets (μ : Measure α) [IsFiniteMeasure μ] :
    CompleteSpace (MeasuredSets μ) ∧ CompleteSpace (SeparationQuotient (MeasuredSets μ)) := by
  sorry

/-- For a finite measure `μ`, `MeasuredSets μ` and its `SeparationQuotient` are Baire spaces. -/
theorem baireSpace_measuredSets (μ : Measure α) [IsFiniteMeasure μ] :
    BaireSpace (MeasuredSets μ) ∧ BaireSpace (SeparationQuotient (MeasuredSets μ)) := by
  sorry

/-- For an arbitrary measure `μ`, `TauCeti.FiniteMeasuredSets μ` and its `SeparationQuotient` are
complete pseudometric/metric spaces (hence Baire spaces). -/
theorem completeSpace_finiteMeasuredSets (μ : Measure α) :
    CompleteSpace (TauCeti.FiniteMeasuredSets μ) ∧
      CompleteSpace (SeparationQuotient (TauCeti.FiniteMeasuredSets μ)) := by
  sorry

/-- Every normed-group-valued vector measure `ν : VectorMeasure α E` satisfying `ε`–`δ` absolute
continuity with respect to a finite measure `lam` is uniformly continuous on `MeasuredSets lam`. -/
theorem uniformContinuous_vectorMeasure_measuredSets {lam : Measure α} [IsFiniteMeasure lam]
    (ν : VectorMeasure α E)
    (hν : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ s, MeasurableSet s → lam s ≤ δ → ‖ν s‖ ≤ ε) :
    UniformContinuous (fun s : MeasuredSets lam ↦ ν (s : Set α)) := by
  sorry

/-- Every scalar vector measure absolutely continuous with respect to a finite measure `lam` is
uniformly continuous on `MeasuredSets lam`. -/
theorem uniformContinuous_scalarVectorMeasure_on_measuredSets {lam : Measure α}
    [IsFiniteMeasure lam] {ν : VectorMeasure α 𝕜} (hν : ν ≪ᵥ lam.toENNRealVectorMeasure) :
    UniformContinuous (fun s : MeasuredSets lam ↦ ν (s : Set α)) := by
  sorry

end MeasuredSetsComplete

/-! ### §3.2 Vitali–Hahn–Saks, Nikodým convergence, and Nikodým boundedness theorems -/

section VitaliHahnSaks

variable {ι α E 𝕜 : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [RCLike 𝕜]

/-- A family of normed-group-valued vector measures is uniformly absolutely continuous with respect
to a reference measure `lam` when `‖μ i s‖` is uniformly small on measurable sets of small
`lam`-measure. -/
def UniformlyAbsolutelyContinuous (μ : ι → VectorMeasure α E) (lam : Measure α) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
    ∀ i s, MeasurableSet s → lam s ≤ δ → ‖μ i s‖ ≤ ε

/-- The canonical finite control measure dominating a sequence of finite-variation vector measures:
`∑' n, (2 ^ (n + 1) * (1 + (μ n).variation Set.univ))⁻¹ • (μ n).variation`. -/
def controlMeasure (μ : ℕ → VectorMeasure α E) : Measure α :=
  Measure.sum fun n : ℕ ↦
    (((2 : ℝ≥0∞) ^ (n + 1) * (1 + (μ n).variation Set.univ))⁻¹) • (μ n).variation

/-- The canonical control measure of any sequence of finite-variation vector measures is finite. -/
theorem isFiniteMeasure_controlMeasure (μ : ℕ → VectorMeasure α E)
    [∀ n, IsFiniteMeasure (μ n).variation] :
    IsFiniteMeasure (controlMeasure μ) := by
  sorry

/-- Each member of a sequence of finite-variation vector measures has variation dominated by
`controlMeasure μ`, and `controlMeasure μ ≪ lam` whenever every `(μ n).variation ≪ lam`. -/
theorem absolutelyContinuous_controlMeasure (μ : ℕ → VectorMeasure α E)
    [∀ n, IsFiniteMeasure (μ n).variation] (lam : Measure α) :
    (∀ n, (μ n).variation ≪ controlMeasure μ) ∧
      ((∀ n, (μ n).variation ≪ lam) → controlMeasure μ ≪ lam) := by
  sorry

/-- **Vitali–Hahn–Saks theorem on a finite reference measure** (Baire-category core on
`MeasuredSets lam`, valid for any normed group `E`). -/
theorem uniformlyAbsolutelyContinuous_of_forall_cauchySeq_of_isFiniteMeasure
    {lam : Measure α} [IsFiniteMeasure lam] {μ : ℕ → VectorMeasure α E}
    (hac : ∀ n, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ s, MeasurableSet s → lam s ≤ δ → ‖μ n s‖ ≤ ε)
    (hcauchy : ∀ s, MeasurableSet s → CauchySeq (fun n ↦ μ n s)) :
    UniformlyAbsolutelyContinuous μ lam := by
  sorry

/-- **Banach-valued Vitali–Hahn–Saks theorem** for an arbitrary reference measure `lam` and a
sequence of finite-variation vector measures. -/
theorem uniformlyAbsolutelyContinuous_of_forall_cauchySeq {lam : Measure α}
    {μ : ℕ → VectorMeasure α E} [∀ n, IsFiniteMeasure (μ n).variation]
    (hac : ∀ n, (μ n).variation ≪ lam)
    (hcauchy : ∀ s, MeasurableSet s → CauchySeq (fun n ↦ μ n s)) :
    UniformlyAbsolutelyContinuous μ lam := by
  sorry

/-- **Banach-valued Nikodým convergence theorem.** A setwise Cauchy sequence of finite-variation
vector measures into a complete normed group `E` converges setwise to a countably additive
`VectorMeasure α E` with uniform countable additivity along decreasing sequences with empty
intersection (note that the limit `ν` need not have finite variation in infinite-dimensional `E`).
-/
theorem nikodym_convergence_banach [CompleteSpace E] {μ : ℕ → VectorMeasure α E}
    [∀ n, IsFiniteMeasure (μ n).variation]
    (hcauchy : ∀ s, MeasurableSet s → CauchySeq (fun n ↦ μ n s)) :
    ∃ ν : VectorMeasure α E,
      (∀ s, MeasurableSet s → Tendsto (fun n ↦ μ n s) atTop (𝓝 (ν s))) ∧
      (∀ F : ℕ → Set α, (∀ k, MeasurableSet (F k)) → Antitone F → (⋂ k, F k = ∅) →
        Tendsto (fun k ↦ ⨆ n : ℕ, ‖μ n (F k)‖) atTop (𝓝 0)) := by
  sorry

/-- Uniform absolute continuity of scalar vector measures is equivalent to uniform absolute
continuity of their variation measures. -/
theorem uniformlyAbsolutelyContinuous_iff_variation {μ : ι → VectorMeasure α 𝕜} {lam : Measure α} :
    UniformlyAbsolutelyContinuous μ lam ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
        ∀ i s, MeasurableSet s → lam s ≤ δ → (μ i).variation s ≤ ε := by
  sorry

/-- **Vitali–Hahn–Saks theorem for scalar measures** (Dellacherie–Meyer II.23; Dunford–Schwartz
III.7.2). Let `μ : ℕ → VectorMeasure α 𝕜` be scalar (real or complex) measures absolutely
continuous with respect to an arbitrary measure `lam`. If `(μ n s)` converges for every measurable
set `s`, then `(μ n)` is uniformly absolutely continuous with respect to `lam` and its setwise
limit is a countably additive scalar vector measure absolutely continuous with respect to `lam`. -/
theorem vitaliHahnSaks {μ : ℕ → VectorMeasure α 𝕜} {lam : Measure α}
    (hac : ∀ n, μ n ≪ᵥ lam.toENNRealVectorMeasure)
    (hconv : ∀ s, MeasurableSet s → ∃ L : 𝕜, Tendsto (fun n ↦ μ n s) atTop (𝓝 L)) :
    UniformlyAbsolutelyContinuous μ lam ∧
      ∃ ν : VectorMeasure α 𝕜, ν ≪ᵥ lam.toENNRealVectorMeasure ∧
        ∀ s, MeasurableSet s → Tendsto (fun n ↦ μ n s) atTop (𝓝 (ν s)) := by
  sorry

/-- **Nikodým convergence theorem for scalar measures.** If a sequence of scalar vector measures
converges setwise on every measurable set, then the setwise limit is a countably additive scalar
vector measure (automatically of finite variation). -/
theorem nikodym_convergence {μ : ℕ → VectorMeasure α 𝕜}
    (hconv : ∀ s, MeasurableSet s → ∃ L : 𝕜, Tendsto (fun n ↦ μ n s) atTop (𝓝 L)) :
    ∃ ν : VectorMeasure α 𝕜,
      ∀ s, MeasurableSet s → Tendsto (fun n ↦ μ n s) atTop (𝓝 (ν s)) := by
  sorry

/-- **Uniform countable additivity** along decreasing sequences of measurable sets with empty
intersection, for a setwise convergent sequence of scalar vector measures. -/
theorem tendsto_iSup_norm_of_antitone_empty {μ : ℕ → VectorMeasure α 𝕜}
    (hconv : ∀ s, MeasurableSet s → ∃ L : 𝕜, Tendsto (fun n ↦ μ n s) atTop (𝓝 L))
    {F : ℕ → Set α} (hFm : ∀ k, MeasurableSet (F k)) (hanti : Antitone F)
    (hempty : ⋂ k, F k = ∅) :
    Tendsto (fun k ↦ ⨆ n : ℕ, ‖μ n (F k)‖) atTop (𝓝 0) := by
  sorry

/-- **Nikodým boundedness theorem** (Dunford–Schwartz IV.9.8). An arbitrarily indexed family of
scalar vector measures that is bounded on every measurable set is uniformly bounded in total
variation. -/
theorem nikodym_boundedness {μ : ι → VectorMeasure α 𝕜}
    (hbdd : ∀ s, MeasurableSet s → ∃ M : ℝ, ∀ i, ‖μ i s‖ ≤ M) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ i, (μ i).variation Set.univ ≤ C := by
  sorry

end VitaliHahnSaks

/-! ### §3.3 Tail tightness in `L¹` and the σ-finite Dunford–Pettis theorem -/

section SigmaFiniteDunfordPettis

variable {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]

/-- A subset `A` of scalar `L¹(μ)` is uniformly tight outside sets of finite measure when for every
`ε > 0` there is a measurable set `s` of finite `μ`-measure outside which every `f ∈ A` has
`L¹`-norm at most `ε`. -/
def HasUniformFiniteMeasureTails {μ : Measure α} (A : Set (Lp 𝕜 1 μ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s : Set α, MeasurableSet s ∧ μ s < ∞ ∧
    ∀ f ∈ A, ∫ x in sᶜ, ‖(f : α → 𝕜) x‖ ∂μ ≤ ε

/-- On a finite measure space, every subset of `L¹(μ)` has uniform finite-measure tails. -/
theorem hasUniformFiniteMeasureTails_of_isFiniteMeasure {μ : Measure α} [IsFiniteMeasure μ]
    (A : Set (Lp 𝕜 1 μ)) : HasUniformFiniteMeasureTails A := by
  sorry

/-- On a σ-finite measure space, for a uniformly integrable family `A ⊆ L¹(μ)`, uniform
finite-measure tails are equivalent to uniform tail decay along the canonical finite-measure
exhaustion `spanningSets μ`. Uniform integrability is necessary for the forward implication. -/
theorem hasUniformFiniteMeasureTails_iff_spanningSets {μ : Measure α} [SigmaFinite μ]
    {A : Set (Lp 𝕜 1 μ)} (hui : UnifIntegrable (fun f : A ↦ (f : α → 𝕜)) 1 μ) :
    HasUniformFiniteMeasureTails A ↔
      ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ f ∈ A, ∫ x in (spanningSets μ n)ᶜ, ‖(f : α → 𝕜) x‖ ∂μ ≤ ε := by
  sorry

/-- **General Dunford–Pettis theorem** (Dellacherie–Meyer II.25; Dunford–Schwartz IV.8.9). For an
arbitrary measure `μ`, a subset `A` of scalar `L¹(μ)` has weakly compact closure if and only if it
is bounded and uniformly integrable (`UniformIntegrable`) and uniformly tight outside sets of
finite measure (`HasUniformFiniteMeasureTails`). -/
theorem isCompact_closure_toWeakSpace_iff_uniformIntegrable_and_tails {μ : Measure α}
    (A : Set (Lp 𝕜 1 μ)) :
    IsCompact (closure (toWeakSpace 𝕜 (Lp 𝕜 1 μ) '' A)) ↔
      UniformIntegrable (fun f : A ↦ (f : α → 𝕜)) 1 μ ∧ HasUniformFiniteMeasureTails A := by
  sorry

/-- **σ-finite Dunford–Pettis theorem (classical `ε`–`δ` form).** For a σ-finite measure `μ`, a
subset `A ⊆ L¹(μ)` is relatively weakly compact iff it is norm bounded, has uniformly absolutely
continuous integrals, and has uniform finite-measure tails. -/
theorem isCompact_closure_toWeakSpace_iff_classical_sigmaFinite {μ : Measure α} [SigmaFinite μ]
    (A : Set (Lp 𝕜 1 μ)) :
    IsCompact (closure (toWeakSpace 𝕜 (Lp 𝕜 1 μ) '' A)) ↔
      IsBounded A ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ f ∈ A, ∀ s, MeasurableSet s →
        μ s ≤ ENNReal.ofReal δ → ∫ x in s, ‖(f : α → 𝕜) x‖ ∂μ ≤ ε) ∧
      HasUniformFiniteMeasureTails A := by
  sorry

end SigmaFiniteDunfordPettis

/-! ### §3.4 Weak sequential completeness of `L¹` and weak compactness of measure families -/

section WeakSequentialCompleteness

variable {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]

/-- **Weak sequential completeness of `L¹(μ)` for an arbitrary measure `μ`** (Dunford–Schwartz
IV.8.6; Bogachev Vol. I, Theorem 4.7.18), removing `[IsFiniteMeasure μ]` from Tau Ceti's
`MeasureTheory.Lp.exists_tendsto_toWeakSpace_of_forall_cauchySeq`. -/
theorem exists_tendsto_toWeakSpace_of_forall_cauchySeq_general {μ : Measure α}
    {u : ℕ → Lp 𝕜 1 μ}
    (hu : ∀ φ : StrongDual 𝕜 (Lp 𝕜 1 μ), CauchySeq fun n ↦ φ (u n)) :
    ∃ f : Lp 𝕜 1 μ, Tendsto (fun n ↦ toWeakSpace 𝕜 (Lp 𝕜 1 μ) (u n)) atTop
      (𝓝 (toWeakSpace 𝕜 (Lp 𝕜 1 μ) f)) := by
  sorry

/-- **Setwise-Cauchy characterization of weak convergence in `L¹(μ)` for σ-finite `μ`**
(Dunford–Schwartz IV.8.9–11; Bogachev Vol. I, Theorem 4.7.20): a sequence in `L¹(μ)` converges
weakly iff its set integrals form a Cauchy sequence on every measurable set `s`. -/
theorem exists_tendsto_toWeakSpace_iff_forall_cauchySeq_setIntegral_of_sigmaFinite
    {μ : Measure α} [SigmaFinite μ] {u : ℕ → Lp 𝕜 1 μ} :
    (∃ f : Lp 𝕜 1 μ, Tendsto (fun n ↦ toWeakSpace 𝕜 (Lp 𝕜 1 μ) (u n)) atTop
      (𝓝 (toWeakSpace 𝕜 (Lp 𝕜 1 μ) f))) ↔
      ∀ s : Set α, MeasurableSet s → CauchySeq (fun n ↦ ∫ x in s, (u n : α → 𝕜) x ∂μ) := by
  sorry

/-- **Setwise characterization of weak convergence to a given limit in `L¹(μ)` for σ-finite `μ`.**
A sequence in `L¹(μ)` converges weakly to `f` iff it is norm bounded and its set integrals converge
to those of `f` on every measurable set. -/
theorem tendsto_toWeakSpace_iff_forall_tendsto_setIntegral {μ : Measure α} [SigmaFinite μ]
    {u : ℕ → Lp 𝕜 1 μ} {f : Lp 𝕜 1 μ} :
    Tendsto (fun n ↦ toWeakSpace 𝕜 (Lp 𝕜 1 μ) (u n)) atTop (𝓝 (toWeakSpace 𝕜 (Lp 𝕜 1 μ) f)) ↔
      IsBounded (Set.range u) ∧
        ∀ s, MeasurableSet s →
          Tendsto (fun n ↦ ∫ x in s, (u n : α → 𝕜) x ∂μ) atTop
            (𝓝 (∫ x in s, (f : α → 𝕜) x ∂μ)) := by
  sorry

/-- **Dunford–Pettis compactness for `L¹`-density measures.** For a σ-finite reference measure `μ`,
a family `F` of scalar vector measures absolutely continuous with respect to `μ` has relatively
weakly compact Radon–Nikodym densities in `L¹(μ)` iff `F` is uniformly bounded in total variation,
uniformly absolutely continuous with respect to `μ`, and uniformly tight outside sets of finite
`μ`-measure. -/
theorem isCompact_closure_scalarRNDeriv_iff {μ : Measure α} [SigmaFinite μ]
    {F : Set (VectorMeasure α 𝕜)}
    (hF : ∀ ν ∈ F, ν ≪ᵥ μ.toENNRealVectorMeasure) :
    IsCompact (closure (toWeakSpace 𝕜 (Lp 𝕜 1 μ) ''
      ((fun ν : VectorMeasure α 𝕜 ↦
        (memLp_one_iff_integrable.2 (VectorMeasure.integrable_scalarRNDeriv ν μ)).toLp
          (VectorMeasure.scalarRNDeriv ν μ)) ''
        F))) ↔
      (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ ν ∈ F, ν.variation Set.univ ≤ C) ∧
      UniformlyAbsolutelyContinuous (fun ν : F ↦ (ν : VectorMeasure α 𝕜)) μ ∧
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ s : Set α, MeasurableSet s ∧ μ s < ∞ ∧
        ∀ ν ∈ F, ν.variation sᶜ ≤ ε) := by
  sorry

end WeakSequentialCompleteness

/-! ## Layer 4: Regular conditional probabilities and proper disintegrations beyond standard Borel spaces -/

/-! ### §4.1 Compact-approximable measures, Suslin Radon regularity, and positive linear liftings -/

section CompactApproximableAndLifting

/-- A Marczewski compact class is a family of sets whose countable subfamilies with the finite
intersection property have nonempty intersection. -/
def IsCompactClass {Y : Type*} (K : Set (Set Y)) : Prop :=
  ∀ F : ℕ → Set Y, (∀ n, F n ∈ K) →
    (∀ N : Finset ℕ, (⋂ n ∈ N, F n).Nonempty) → (⋂ n, F n).Nonempty

/-- A measure `ν` is compact-approximable (compact in Marczewski's sense) if it is inner regular
on measurable sets with respect to a measurable compact class closed under finite unions and
containing `∅`. -/
def IsCompactApproximable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) : Prop :=
  ∃ K : Set (Set Y), IsCompactClass K ∧ ∅ ∈ K ∧ (∀ s ∈ K, MeasurableSet s) ∧
    (∀ s ∈ K, ∀ t ∈ K, s ∪ t ∈ K) ∧ ν.InnerRegularWRT (· ∈ K) MeasurableSet

/-- A lower density for a measure `μ` picks a `μ`-null measurable representative of each measurable
set compatibly with `μ`-a.e. equality, `∅`, `univ`, and binary intersections. -/
structure LowerDensity {X : Type*} [MeasurableSpace X] (μ : Measure X) where
  toFun : Set X → Set X
  nullMeasurableSet : ∀ {s : Set X}, MeasurableSet s → NullMeasurableSet (toFun s) μ
  ae_eq : ∀ {s : Set X}, MeasurableSet s → toFun s =ᵐ[μ] s
  map_empty : toFun ∅ = ∅
  map_univ : toFun Set.univ = Set.univ
  congr_ae : ∀ {s t : Set X}, MeasurableSet s → MeasurableSet t → s =ᵐ[μ] t → toFun s = toFun t
  map_inter : ∀ {s t : Set X}, MeasurableSet s → MeasurableSet t →
    toFun (s ∩ t) = toFun s ∩ toFun t

/-- A positive linear lifting of `L∞(μ)` picks a `μ`-null measurable representative of every
`L∞`-class linearly, positively, and sending `1` to `1`. The `[NeZero μ]` hypothesis ensures
`1 ≠ 0` in `L∞(μ)`. -/
structure PositiveLinearLifting {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] [NeZero μ] where
  toFun : Lp ℝ ∞ μ → (X → ℝ)
  nullMeasurable : ∀ f : Lp ℝ ∞ μ, NullMeasurable (toFun f) μ
  ae_eq : ∀ f : Lp ℝ ∞ μ, toFun f =ᵐ[μ] f
  map_one : toFun (Lp.const ∞ μ (1 : ℝ)) = fun _ ↦ (1 : ℝ)
  map_add : ∀ f g : Lp ℝ ∞ μ, toFun (f + g) = toFun f + toFun g
  map_smul : ∀ (c : ℝ) (f : Lp ℝ ∞ μ), toFun (c • f) = c • toFun f
  nonneg : ∀ f : Lp ℝ ∞ μ, (0 : Lp ℝ ∞ μ) ≤ f → ∀ x, 0 ≤ toFun f x

/-- In a Hausdorff space, the compact subsets form a Marczewski compact class. -/
theorem isCompactClass_isCompact {Y : Type*} [TopologicalSpace Y] [T2Space Y] :
    IsCompactClass {K : Set Y | IsCompact K} := by
  sorry

/-- Every finite Radon measure (`InnerRegularCompactLTTop`) on a Hausdorff space with measurable
open sets is compact-approximable. -/
theorem isCompactApproximable_of_innerRegularCompactLTTop {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop] :
    IsCompactApproximable ν := by
  sorry

/-- **Schwartz's Radon theorem for Suslin Hausdorff spaces via Choquet capacitability.** On a
Suslin Hausdorff Borel space (`AnalyticSet Set.univ`), every finite Borel measure is both
`InnerRegular` and `Regular`, with no metrizability or standard Borel hypothesis. -/
theorem innerRegular_and_regular_of_analyticSet_univ {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (hY : AnalyticSet (Set.univ : Set Y)) (ν : Measure Y) [IsFiniteMeasure ν] :
    ν.InnerRegular ∧ ν.Regular := by
  sorry

/-- Every finite Radon measure on a Hausdorff space with measurable open sets is concentrated on a
countable union of pairwise disjoint compact sets. -/
theorem exists_pairwise_disjoint_isCompact_ae_iUnion {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop] :
    ∃ K : ℕ → Set Y, (∀ n, IsCompact (K n)) ∧ Pairwise (Disjoint on K) ∧
      ν (⋃ n, K n)ᶜ = 0 := by
  sorry

/-- Every compact subset of a Suslin Hausdorff space is metrizable (hence Polish and standard
Borel), via the countable closed network `{closure (f '' U_n ∩ K)}` induced by a continuous
surjection from Baire space. -/
theorem metrizableSpace_of_isCompact_of_analyticSet_univ {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] (hY : AnalyticSet (Set.univ : Set Y))
    {K : Set Y} (hK : IsCompact K) :
    TopologicalSpace.MetrizableSpace K := by
  sorry

/-- Every finite Radon measure on a Hausdorff Borel space whose compact subsets are metrizable
(covering every Suslin Hausdorff space and every metrizable space) is concentrated on a σ-compact
Borel subset that is a `StandardBorelSpace`. -/
theorem exists_sigmaCompact_standardBorel_carrier_of_innerRegular {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop]
    (hmet : ∀ K : Set Y, IsCompact K → TopologicalSpace.MetrizableSpace K) :
    ∃ Y₀ : Set Y, IsSigmaCompact Y₀ ∧ MeasurableSet Y₀ ∧ ν Y₀ᶜ = 0 ∧
      StandardBorelSpace Y₀ := by
  sorry

/-- Existence of a lower density on every nonzero finite measure space. -/
theorem exists_lowerDensity {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] [NeZero μ] : Nonempty (LowerDensity μ) := by
  sorry

/-- **Positive linear lifting theorem (von Neumann–Maharam / Ionescu Tulcea).** Every nonzero finite
measure space admits a positive linear lifting of `L∞(μ)` into `μ`-null measurable functions. -/
theorem exists_positiveLinearLifting {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] [NeZero μ] : Nonempty (PositiveLinearLifting μ) := by
  sorry

end CompactApproximableAndLifting

/-! ### §4.2 Pachl's disintegration theorem and Suslin Radon disintegrations -/

section PachlDisintegration

/-- A Markov kernel `κ : Kernel (NullMeasurableSpace X ρ.fst) Y` is a Radon disintegration of a
joint measure `ρ` on `X × Y` when every fiber `κ x` is inner regular by compact sets and the
pushforward of `ρ.fst.completion ⊗ₘ κ` to `X × Y` recovers `ρ`. -/
def IsRadonCondKernel {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) (κ : Kernel (NullMeasurableSpace X ρ.fst) Y) : Prop :=
  IsMarkovKernel κ ∧ (∀ x, (κ x).InnerRegular) ∧
    @Measure.map (NullMeasurableSpace X ρ.fst × Y) (X × Y) _ _ (Prod.map id id)
      (ρ.fst.completion ⊗ₘ κ) = ρ

/-- **Compact Hausdorff Radon disintegration.** Every finite measure on `X × Y` with compact
Hausdorff nonempty `Y` and Radon second marginal admits a Radon Markov disintegration kernel over
`NullMeasurableSpace X ρ.fst`, with regular fibers and no metrizability hypothesis on `Y`. -/
theorem exists_isRadonCondKernel_of_compactSpace {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] [ρ.snd.InnerRegularCompactLTTop] :
    ∃ κ : Kernel (NullMeasurableSpace X ρ.fst) Y,
      IsRadonCondKernel ρ κ ∧ ∀ x, (κ x).Regular := by
  sorry

/-- **Pachl's Radon disintegration theorem.** Every finite measure on `X × Y` whose second factor
is a nonempty Hausdorff Borel space and whose second marginal is Radon (`InnerRegularCompactLTTop`)
admits a Radon Markov disintegration kernel over `NullMeasurableSpace X ρ.fst`, with no
compactness, metrizability, or standard Borel hypothesis on `Y`. -/
theorem exists_isRadonCondKernel {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] [ρ.snd.InnerRegularCompactLTTop] :
    ∃ κ : Kernel (NullMeasurableSpace X ρ.fst) Y, IsRadonCondKernel ρ κ := by
  sorry

/-- **Pachl's compact-approximable disintegration theorem** (Pachl 1978, Theorem 3.5; Fremlin
Theorem 452I). Every finite measure on `X × Y` (with arbitrary nonempty measurable space `Y`) whose
second marginal is compact-approximable in Marczewski's sense admits a compact-approximable Markov
disintegration kernel over `NullMeasurableSpace X ρ.fst`. -/
theorem exists_disintegration_of_isCompactApproximable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y]
    (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] (hcomp : IsCompactApproximable ρ.snd) :
    ∃ κ : Kernel (NullMeasurableSpace X ρ.fst) Y,
      IsMarkovKernel κ ∧ (∀ x, IsCompactApproximable (κ x)) ∧
        @Measure.map (NullMeasurableSpace X ρ.fst × Y) (X × Y) _ _ (Prod.map id id)
          (ρ.fst.completion ⊗ₘ κ) = ρ := by
  sorry

/-- **Complete-base Radon disintegration.** When `ρ.fst` is complete, Pachl's disintegration yields a
native `Kernel X Y` satisfying Mathlib's `ρ.IsCondKernel κ`. -/
theorem exists_isCondKernel_of_isComplete {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] [ρ.fst.IsComplete] [ρ.snd.InnerRegularCompactLTTop] :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ (∀ x, (κ x).InnerRegular) ∧ ρ.IsCondKernel κ := by
  sorry

/-- **Countably generated Radon disintegration without base completeness.** When the Borel
σ-algebra of the nonempty Hausdorff fiber space `Y` is countably generated, a finite measure with
Radon second marginal admits a native Radon Markov kernel `κ : Kernel X Y` satisfying
`ρ.IsCondKernel κ`, with no completeness assumption on `ρ.fst` and no `StandardBorelSpace`
assumption on `Y`. -/
theorem exists_isCondKernel_of_countablyGenerated {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    [CountablyGenerated Y]
    (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] [ρ.snd.InnerRegularCompactLTTop] :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ (∀ x, (κ x).InnerRegular) ∧ ρ.IsCondKernel κ := by
  sorry

/-- Almost-everywhere uniqueness of disintegration kernels into any countably generated measurable
space (generalizing Mathlib's `StandardBorelSpace` uniqueness). -/
theorem ae_eq_of_isCondKernel_of_countablyGenerated {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [CountablyGenerated Y]
    (ρ : Measure (X × Y)) [SigmaFinite ρ.fst]
    (κ η : Kernel X Y) [IsFiniteKernel κ] [IsFiniteKernel η]
    [ρ.IsCondKernel κ] [ρ.IsCondKernel η] :
    κ =ᵐ[ρ.fst] η := by
  sorry

/-- **Uncompleted σ-finite Suslin Radon disintegration.** For any joint measure `ρ` with σ-finite
first marginal and nonempty Suslin Hausdorff Borel fiber space `Y`, there exists a native uncompleted
Radon Markov disintegration kernel `κ : Kernel X Y`, with no base completeness, no
`[CountablyGenerated Y]`, and no `StandardBorelSpace` hypothesis. -/
theorem exists_isMarkovKernel_innerRegular_compProd_eq_of_analyticSet_univ {X Y : Type*}
    [MeasurableSpace X] [TopologicalSpace Y] [T2Space Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y] (ρ : Measure (X × Y)) [SigmaFinite ρ.fst]
    (hY : AnalyticSet (Set.univ : Set Y)) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ (∀ x, (κ x).InnerRegular) ∧ ρ.fst ⊗ₘ κ = ρ := by
  sorry

/-- Chosen uncompleted Radon Markov disintegration kernel for a joint measure `ρ` with σ-finite
first marginal and nonempty Suslin Hausdorff fiber space `Y`. -/
def suslinCondKernel {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y] [T2Space Y]
    [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y] (ρ : Measure (X × Y)) [SigmaFinite ρ.fst]
    (hY : AnalyticSet (Set.univ : Set Y)) : Kernel X Y :=
  (exists_isMarkovKernel_innerRegular_compProd_eq_of_analyticSet_univ ρ hY).choose

instance instIsMarkovKernelSuslinCondKernel {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : Measure (X × Y)) [SigmaFinite ρ.fst] (hY : AnalyticSet (Set.univ : Set Y)) :
    IsMarkovKernel (suslinCondKernel ρ hY) :=
  (exists_isMarkovKernel_innerRegular_compProd_eq_of_analyticSet_univ ρ hY).choose_spec.1

/-- Every fiber of `suslinCondKernel ρ hY` is compact-inner-regular (`InnerRegular`). -/
theorem innerRegular_suslinCondKernel {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : Measure (X × Y)) [SigmaFinite ρ.fst] (hY : AnalyticSet (Set.univ : Set Y)) (x : X) :
    (suslinCondKernel ρ hY x).InnerRegular :=
  (exists_isMarkovKernel_innerRegular_compProd_eq_of_analyticSet_univ ρ hY).choose_spec.2.1 x

/-- `suslinCondKernel ρ hY` disintegrates `ρ`. -/
theorem compProd_fst_suslinCondKernel {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : Measure (X × Y)) [SigmaFinite ρ.fst] (hY : AnalyticSet (Set.univ : Set Y)) :
    ρ.fst ⊗ₘ suslinCondKernel ρ hY = ρ :=
  (exists_isMarkovKernel_innerRegular_compProd_eq_of_analyticSet_univ ρ hY).choose_spec.2.2

instance instIsCondKernelSuslinCondKernel {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : Measure (X × Y)) [SigmaFinite ρ.fst] (hY : AnalyticSet (Set.univ : Set Y)) :
    ρ.IsCondKernel (suslinCondKernel ρ hY) :=
  ⟨compProd_fst_suslinCondKernel ρ hY⟩

/-- Almost-everywhere uniqueness of disintegration kernels into a Suslin Hausdorff space (requiring
no `[CountablyGenerated Y]` hypothesis, via concentration on a σ-compact `StandardBorelSpace`
carrier). -/
theorem eq_suslinCondKernel_of_measure_eq_compProd {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : Measure (X × Y)) [SigmaFinite ρ.fst] (hY : AnalyticSet (Set.univ : Set Y))
    (κ : Kernel X Y) [IsFiniteKernel κ] (hκ : ρ.fst ⊗ₘ κ = ρ) :
    κ =ᵐ[ρ.fst] suslinCondKernel ρ hY := by
  sorry

/-- **Non-uniqueness without countable generation.** On `[0, 1]` with Lebesgue measure and the
uncountable Cantor cube `Y = Set.Icc (0 : ℝ) 1 → Bool` with its product σ-algebra (not countably
generated), the constant Dirac kernel `κ₁ x = δ_0` and the point-indicator Dirac kernel
`κ₂ x = δ_{e_x}` are both Markov disintegrations of the same product probability measure `ρ`, yet
`κ₁ x ≠ κ₂ x` for every `x`. -/
theorem exists_ne_disintegrations_of_not_countablyGenerated :
    ∃ (ρ : Measure (Set.Icc (0 : ℝ) 1 × (Set.Icc (0 : ℝ) 1 → Bool)))
      (κ₁ κ₂ : Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1 → Bool)),
      IsProbabilityMeasure ρ ∧ IsMarkovKernel κ₁ ∧ IsMarkovKernel κ₂ ∧
      ρ.IsCondKernel κ₁ ∧ ρ.IsCondKernel κ₂ ∧ ∀ x, κ₁ x ≠ κ₂ x := by
  sorry

end PachlDisintegration

/-! ### §4.3 Proper regular conditional probabilities and concentration on atoms -/

section ProperRegularCondProb

/-- A Markov kernel `κ : @Kernel Ω Ω m mΩ` is a regular conditional probability for `μ` given a
sub-σ-algebra `m ≤ mΩ` when `∫⁻ ω in G, κ ω A ∂μ = μ (G ∩ A)` for every `A ∈ mΩ` and `G ∈ m`. -/
structure IsRegularCondProb {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure[mΩ] Ω)
    (m : MeasurableSpace Ω) (κ : @Kernel Ω Ω m mΩ) : Prop where
  /-- `m` is a sub-σ-algebra of `mΩ`. -/
  le : m ≤ mΩ
  /-- Every fiber `κ ω` is a probability measure on `(Ω, mΩ)`. -/
  isMarkovKernel : @IsMarkovKernel Ω Ω m mΩ κ
  /-- Integrating `ω ↦ κ ω A` over `G ∈ m` recovers `μ (G ∩ A)` for every `A ∈ mΩ`. -/
  setLIntegral_eq : ∀ A : Set Ω, MeasurableSet[mΩ] A → ∀ G : Set Ω, MeasurableSet[m] G →
    ∫⁻ ω in G, κ ω A ∂μ = μ (G ∩ A)

/-- A regular conditional probability `κ` given `m` is almost everywhere proper when outside a
single `μ`-null set (independent of `G`), `κ ω G = G.indicator 1 ω` for every `G ∈ m`. -/
def IsAEProperRegularCondProb {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure[mΩ] Ω)
    (m : MeasurableSpace Ω) (κ : @Kernel Ω Ω m mΩ) : Prop :=
  IsRegularCondProb μ m κ ∧
    ∀ᵐ ω ∂μ, ∀ G : Set Ω, MeasurableSet[m] G →
      κ ω G = G.indicator (1 : Ω → ℝ≥0∞) ω

/-- A regular conditional probability `κ` given `m` is strictly proper when `κ ω G = G.indicator 1 ω`
for every `ω : Ω` and every `G ∈ m`. -/
def IsProperRegularCondProb {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure[mΩ] Ω)
    (m : MeasurableSpace Ω) (κ : @Kernel Ω Ω m mΩ) : Prop :=
  IsRegularCondProb μ m κ ∧
    ∀ ω : Ω, ∀ G : Set Ω, MeasurableSet[m] G →
      κ ω G = G.indicator (1 : Ω → ℝ≥0∞) ω

/-- A Markov kernel `κ` is a regular conditional probability for `μ` given `m ≤ mΩ` iff
`(μ.trim hm) ⊗ₘ κ` equals the diagonal pushforward of `μ`. -/
theorem isRegularCondProb_iff_compProd {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (μ : Measure[mΩ] Ω) [IsFiniteMeasure μ] (κ : @Kernel Ω Ω m mΩ) [IsMarkovKernel κ] :
    IsRegularCondProb μ m κ ↔
      @Measure.compProd Ω Ω m mΩ (μ.trim hm) κ =
        @Measure.map Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag μ := by
  sorry

/-- A Markov kernel `κ` is a regular conditional probability for `μ` given `m ≤ mΩ` iff
`ω ↦ (κ ω).real A` is a version of `μ[A.indicator 1 | m]` for every `mΩ`-measurable set `A`. -/
theorem isRegularCondProb_iff_condExp {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (μ : Measure[mΩ] Ω) [IsFiniteMeasure μ] (κ : @Kernel Ω Ω m mΩ) [IsMarkovKernel κ] :
    IsRegularCondProb μ m κ ↔
      ∀ A : Set Ω, MeasurableSet[mΩ] A →
        (fun ω ↦ (κ ω).real A) =ᵐ[μ] μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] := by
  sorry

/-- On a nonempty `StandardBorelSpace`, Mathlib's `ProbabilityTheory.condExpKernel μ m` is a
regular conditional probability for `μ` given `m ≤ mΩ`. -/
theorem isRegularCondProb_condExpKernel {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ) :
    IsRegularCondProb μ m (condExpKernel μ m) := by
  sorry

/-- Every regular conditional probability represents conditional expectations of Bochner-integrable
functions into any Banach space `E`. -/
theorem IsRegularCondProb.condExp_ae_eq_integral {Ω E : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ] {κ : @Kernel Ω Ω m mΩ}
    (hκ : IsRegularCondProb μ m κ) {f : Ω → E} (hf : Integrable f μ) :
    μ[f | m] =ᵐ[μ] fun ω ↦ ∫ y, f y ∂(κ ω) := by
  sorry

/-- Disintegration of conditional expectations of joint `(m.prod mΩ)`-measurable integrands against
any regular conditional probability (no properness assumption is required). -/
theorem IsRegularCondProb.condExp_joint_ae_eq_integral {Ω E : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ] {κ : @Kernel Ω Ω m mΩ}
    (hκ : IsRegularCondProb μ m κ) {F : Ω × Ω → E}
    (hF_meas : @StronglyMeasurable (Ω × Ω) E _ (m.prod mΩ) F)
    (hF_int : Integrable (fun ω ↦ F (ω, ω)) μ) :
    μ[fun ω ↦ F (ω, ω) | m] =ᵐ[μ] fun ω ↦ ∫ y, F (ω, y) ∂(κ ω) := by
  sorry

/-- **Simultaneous fiber constancy of proper versions.** Outside a single `μ`-null set of `ω`, an
almost everywhere proper regular conditional probability pulls every `m`-measurable factor `g` out
of every fiber integral `∫ y, g y * f y ∂(κ ω)`. -/
theorem IsAEProperRegularCondProb.ae_integral_mul_eq_mul_integral {Ω : Type*}
    {m mΩ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω} {κ : @Kernel Ω Ω m mΩ}
    (hκ : IsAEProperRegularCondProb μ m κ) :
    ∀ᵐ ω ∂μ, ∀ (g : Ω → ℝ), Measurable[m] g → ∀ (f : Ω → ℝ),
      ∫ y, g y * f y ∂(κ ω) = g ω * ∫ y, f y ∂(κ ω) := by
  sorry

/-- Every strictly proper regular conditional probability is almost everywhere proper. -/
theorem IsProperRegularCondProb.isAEProper {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure[mΩ] Ω} {κ : @Kernel Ω Ω m mΩ} (hκ : IsProperRegularCondProb μ m κ) :
    IsAEProperRegularCondProb μ m κ := by
  sorry

/-- When `m` is generated by a countable measurable partition `E` of `Ω`, a finite measure admits
a strictly proper regular conditional probability given `m`, with no topological assumptions. -/
theorem exists_isProperRegularCondProb_of_countable_partition {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure[mΩ] Ω) [IsFiniteMeasure μ]
    {E : ℕ → Set Ω} (hEm : ∀ n, MeasurableSet[mΩ] (E n)) (hEd : Pairwise (Disjoint on E))
    (hEu : ⋃ n, E n = Set.univ) :
    let m : MeasurableSpace Ω := generateFrom (Set.range E)
    ∃ κ : @Kernel Ω Ω m mΩ, @IsProperRegularCondProb Ω mΩ μ m κ := by
  sorry

/-- **Properness for countably generated sub-σ-algebras** (Cohn Theorem 10.4.8). Every regular
conditional probability given a countably generated sub-σ-algebra `m ≤ mΩ` is almost everywhere
proper. -/
theorem isAEProperRegularCondProb_of_countablyGenerated {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    [hm_cg : @CountablyGenerated Ω m]
    (μ : Measure[mΩ] Ω) [IsFiniteMeasure μ] {κ : @Kernel Ω Ω m mΩ}
    (hκ : IsRegularCondProb μ m κ) :
    IsAEProperRegularCondProb μ m κ := by
  sorry

/-- **Concentration on atoms.** For a countably generated sub-σ-algebra `m ≤ mΩ`, a regular
conditional probability is almost everywhere proper iff for `μ`-a.e. `ω`, `κ ω` assigns mass `1`
to the `m`-atom of `ω`. -/
theorem isAEProperRegularCondProb_iff_ae_measurableAtom {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    [hm_cg : @CountablyGenerated Ω m]
    (μ : Measure[mΩ] Ω) [IsFiniteMeasure μ] (κ : @Kernel Ω Ω m mΩ) :
    IsAEProperRegularCondProb μ m κ ↔
      IsRegularCondProb μ m κ ∧ ∀ᵐ ω ∂μ, κ ω (@measurableAtom Ω m ω) = 1 := by
  sorry

/-- **Existence and uniqueness of uncompleted Radon regular conditional probabilities on Suslin
Hausdorff spaces** for any sub-σ-algebra `m ≤ mΩ` (automatically a.e. proper whenever `m` is
countably generated). -/
theorem exists_isRegularCondProb_of_analyticSet_univ {Ω : Type*}
    [TopologicalSpace Ω] [T2Space Ω] [Nonempty Ω] [mΩ : MeasurableSpace Ω] [BorelSpace Ω]
    (hΩ : AnalyticSet (Set.univ : Set Ω)) (μ : Measure[mΩ] Ω) [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) :
    ∃ κ : @Kernel Ω Ω m mΩ,
      @IsRegularCondProb Ω mΩ μ m κ ∧ (∀ ω, @Measure.InnerRegular Ω mΩ _ (κ ω)) ∧
      ∀ κ' : @Kernel Ω Ω m mΩ, @IsRegularCondProb Ω mΩ μ m κ' →
        (fun ω ↦ κ' ω) =ᵐ[μ.trim hm] (fun ω ↦ κ ω) := by
  sorry

/-- Existence of an almost everywhere proper Radon regular conditional probability on a countably
generated Hausdorff Borel space with finite Radon measure, given any countably generated
sub-σ-algebra `m ≤ mΩ`. -/
theorem exists_isAEProperRegularCondProb_of_innerRegular {Ω : Type*}
    [TopologicalSpace Ω] [T2Space Ω] [Nonempty Ω] [mΩ : MeasurableSpace Ω] [BorelSpace Ω]
    [CountablyGenerated Ω] (μ : Measure[mΩ] Ω) [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) [hm_cg : @CountablyGenerated Ω m] :
    ∃ κ : @Kernel Ω Ω m mΩ,
      (∀ ω, @Measure.InnerRegular Ω mΩ _ (κ ω)) ∧ @IsAEProperRegularCondProb Ω mΩ μ m κ := by
  sorry

/-- **Fiber concentration.** If `X : Ω → α` is measurable into a countably generated space with
measurable singletons and `κ : Kernel α Ω` disintegrates `μ.map (fun ω ↦ (X ω, ω))`, then for
`μ.map X`-a.e. `x`, `κ x` concentrates full mass on the fiber `X ⁻¹' {x}`. -/
theorem ae_condKernel_preimage_singleton_eq_one {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [CountablyGenerated α] [MeasurableSingletonClass α]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → α} (hX : Measurable X)
    {κ : Kernel α Ω} [IsMarkovKernel κ]
    (hκ : (μ.map X) ⊗ₘ κ = μ.map fun ω ↦ (X ω, ω)) :
    ∀ᵐ x ∂μ.map X, κ x (X ⁻¹' {x}) = 1 := by
  sorry

/-- **Failure of properness without countable generation** (Blackwell–Ryll-Nardzewski / Cohn §10.4).
On `[0, 1]` with restricted Lebesgue measure and the countable-cocountable sub-σ-algebra, no
regular conditional probability is almost everywhere proper. -/
theorem not_exists_isAEProperRegularCondProb_countableCocountable :
    let mCC : MeasurableSpace (Set.Icc (0 : ℝ) 1) :=
      { MeasurableSet' := fun s ↦ s.Countable ∨ sᶜ.Countable
        measurableSet_empty := Or.inl countable_empty
        measurableSet_compl := fun _ h ↦ by simpa only [compl_compl] using h.symm
        measurableSet_iUnion := fun f hf ↦ by
          by_cases h : ∀ n, (f n).Countable
          · exact Or.inl (countable_iUnion h)
          · push Not at h
            obtain ⟨n, hn⟩ := h
            have hnc : (f n)ᶜ.Countable := (hf n).resolve_left hn
            exact Or.inr (hnc.mono (compl_subset_compl.2 (subset_iUnion f n))) }
    let μ : Measure (Set.Icc (0 : ℝ) 1) := volume.comap Subtype.val
    ¬ ∃ κ : @Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) mCC inferInstance,
      IsAEProperRegularCondProb μ mCC κ := by
  sorry

end ProperRegularCondProb

/-! ### §4.4 Conditional distributions on Radon and Suslin spaces -/

section RadonAndSuslinCondDistrib

/-- Chosen uncompleted Radon conditional distribution kernel of `Y` given `X` into a nonempty Suslin
Hausdorff Borel space `β`, extending Mathlib's `ProbabilityTheory.condDistrib` beyond
`StandardBorelSpace` with no `[CountablyGenerated β]` hypothesis. -/
def suslinCondDistrib {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [TopologicalSpace β] [T2Space β] [Nonempty β] [MeasurableSpace β] [BorelSpace β]
    (hβ : AnalyticSet (Set.univ : Set β)) (Y : Ω → β) (X : Ω → α)
    (μ : Measure Ω) [IsFiniteMeasure μ] : Kernel α β :=
  suslinCondKernel (μ.map fun ω ↦ (X ω, Y ω)) hβ

instance instIsMarkovKernelSuslinCondDistrib {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [TopologicalSpace β] [T2Space β] [Nonempty β]
    [MeasurableSpace β] [BorelSpace β]
    (hβ : AnalyticSet (Set.univ : Set β)) (Y : Ω → β) (X : Ω → α)
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsMarkovKernel (suslinCondDistrib hβ Y X μ) := by
  rw [suslinCondDistrib]
  infer_instance

/-- **Existence and uniqueness of conditional distributions on Suslin Hausdorff spaces.**
`suslinCondDistrib hβ Y X μ` has Radon fibers, disintegrates the joint law of `(X, Y)`, and is
`(μ.map X)`-a.e. unique among all finite disintegration kernels (without `[CountablyGenerated β]`).
-/
theorem compProd_map_and_ae_unique_suslinCondDistrib {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [TopologicalSpace β] [T2Space β] [Nonempty β]
    [MeasurableSpace β] [BorelSpace β] (hβ : AnalyticSet (Set.univ : Set β))
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) :
    (∀ x, (suslinCondDistrib hβ Y X μ x).InnerRegular) ∧
    (μ.map X) ⊗ₘ suslinCondDistrib hβ Y X μ = (μ.map fun ω ↦ (X ω, Y ω)) ∧
    ∀ κ : Kernel α β, [IsFiniteKernel κ] →
      (μ.map X) ⊗ₘ κ = (μ.map fun ω ↦ (X ω, Y ω)) →
      κ =ᵐ[μ.map X] suslinCondDistrib hβ Y X μ := by
  sorry

/-- **Existence and uniqueness of Radon conditional distributions** for countably generated
Hausdorff Borel codomains (no metrizability or `StandardBorelSpace` hypothesis). -/
theorem exists_radon_condDistrib {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [TopologicalSpace β] [T2Space β] [Nonempty β] [MeasurableSpace β] [BorelSpace β]
    [CountablyGenerated β]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) [(μ.map Y).InnerRegularCompactLTTop] :
    (∃ κ : Kernel α β, IsMarkovKernel κ ∧ (∀ x, (κ x).InnerRegular) ∧
      (μ.map X) ⊗ₘ κ = μ.map fun ω ↦ (X ω, Y ω)) ∧
    ∀ κ η : Kernel α β, [IsFiniteKernel κ] → [IsFiniteKernel η] →
      (μ.map X) ⊗ₘ κ = (μ.map fun ω ↦ (X ω, Y ω)) →
      (μ.map X) ⊗ₘ η = (μ.map fun ω ↦ (X ω, Y ω)) → κ =ᵐ[μ.map X] η := by
  sorry

/-- **Existence of Radon conditional distributions without countable generation**, over the
completed marginal space `NullMeasurableSpace α (μ.map fun ω ↦ (X ω, Y ω)).fst`. -/
theorem exists_radon_condDistrib_complete {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [TopologicalSpace β] [T2Space β] [Nonempty β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) [(μ.map Y).InnerRegularCompactLTTop] :
    ∃ κ : Kernel (NullMeasurableSpace α (μ.map fun ω ↦ (X ω, Y ω)).fst) β,
      IsRadonCondKernel (μ.map fun ω ↦ (X ω, Y ω)) κ := by
  sorry

/-- **Conditional expectation representation without `StandardBorelSpace`.** Any Markov kernel
disintegrating the joint law of `(X, Y)` computes the conditional expectation of every integrable
Banach-valued function of `(X, Y)` given `X`. -/
theorem condExp_ae_eq_integral_of_compProd_eq {Ω α β E : Type*}
    [MeasurableSpace Ω] [mα : MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y)
    {κ : Kernel α β} [IsMarkovKernel κ]
    (hκ : (μ.map X) ⊗ₘ κ = μ.map fun ω ↦ (X ω, Y ω))
    {f : α × β → E} (hf : Integrable f (μ.map fun ω ↦ (X ω, Y ω))) :
    μ[fun ω ↦ f (X ω, Y ω) | mα.comap X] =ᵐ[μ] fun ω ↦ ∫ y, f (X ω, y) ∂κ (X ω) := by
  sorry

/-- Agreement with Mathlib's `condDistrib`: on a nonempty standard Borel space, any finite
disintegration kernel agrees almost everywhere with `ProbabilityTheory.condDistrib`. -/
theorem ae_eq_condDistrib_of_radon_disintegration {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y)
    {κ : Kernel α β} [IsFiniteKernel κ]
    (hκ : (μ.map X) ⊗ₘ κ = μ.map fun ω ↦ (X ω, Y ω)) :
    κ =ᵐ[μ.map X] condDistrib Y X μ := by
  sorry

/-- Agreement with Tau Ceti's `sigmaFiniteCondKernel`: on a nonempty standard Borel space with
σ-finite first marginal, any finite disintegration kernel agrees almost everywhere with
`Measure.sigmaFiniteCondKernel`. -/
theorem ae_eq_sigmaFiniteCondKernel_of_radon_disintegration {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (ρ : Measure (X × Y)) [SigmaFinite ρ.fst]
    (κ : Kernel X Y) [IsFiniteKernel κ] [ρ.IsCondKernel κ] :
    κ =ᵐ[ρ.fst] ρ.sigmaFiniteCondKernel := by
  sorry

end RadonAndSuslinCondDistrib

end TauCetiRoadmap.FunctionalMonotoneClassAndRegularDisintegration
