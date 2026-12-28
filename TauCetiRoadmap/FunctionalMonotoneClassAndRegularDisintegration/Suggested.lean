module

public import Mathlib
public import TauCeti.MeasureTheory.Function.BoundedBorel.Basic
public import TauCeti.MeasureTheory.Measure.FiniteMeasuredSets
public import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import TauCeti.Probability.Kernel.Disintegration.SigmaFinite

/-!
# Functional monotone class theorems, completed products, Vitali–Hahn–Saks, and regular disintegration: suggested signatures

These signatures are suggested forms, not an exhaustive checklist. `README.md` is the definitive
roadmap.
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

/-- Vector space containing `1` closed under bounded nonnegative monotone limits (D&M A I.19–22). -/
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

/-- A bounded monotone class contains constants. -/
theorem const_mem (hH : IsBoundedMonotoneClass H) (c : ℝ) : (fun _ : X ↦ c) ∈ H := by
  simpa [Pi.smul_def] using hH.smul_mem c hH.one_mem

/-- Closure under negation. -/
theorem neg_mem (hH : IsBoundedMonotoneClass H) {f : X → ℝ} (hf : f ∈ H) : -f ∈ H := by
  simpa using hH.smul_mem (-1) hf

/-- Closure under subtraction. -/
theorem sub_mem (hH : IsBoundedMonotoneClass H) {f g : X → ℝ} (hf : f ∈ H) (hg : g ∈ H) :
    f - g ∈ H := by
  rw [sub_eq_add_neg]
  exact hH.add_mem hf (hH.neg_mem hg)

/-- Closure under finite sums. -/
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

/-- Smallest bounded monotone class containing `S`. -/
def generatedBoundedMonotoneClass (S : Set (X → ℝ)) : Set (X → ℝ) :=
  ⋂₀ {H : Set (X → ℝ) | S ⊆ H ∧ IsBoundedMonotoneClass H}

/-- `generatedBoundedMonotoneClass S` is a bounded monotone class containing `S`. -/
theorem isBoundedMonotoneClass_generated (S : Set (X → ℝ)) :
    S ⊆ generatedBoundedMonotoneClass S ∧
      IsBoundedMonotoneClass (generatedBoundedMonotoneClass S) := by
  sorry

/-- A vector space containing `1` closed under bounded pointwise limits is a bounded monotone class.
-/
theorem isBoundedMonotoneClass_of_bounded_tendsto {H : Set (X → ℝ)}
    (hone : (1 : X → ℝ) ∈ H)
    (hadd : ∀ ⦃f g : X → ℝ⦄, f ∈ H → g ∈ H → f + g ∈ H)
    (hsmul : ∀ (c : ℝ) ⦃f : X → ℝ⦄, f ∈ H → c • f ∈ H)
    (hlim : ∀ ⦃f : ℕ → X → ℝ⦄ ⦃g : X → ℝ⦄ (C : ℝ),
      (∀ n, f n ∈ H) → (∀ n x, |f n x| ≤ C) →
      (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) → g ∈ H) :
    IsBoundedMonotoneClass H := by
  sorry

/-- Closure under uniform limits. -/
theorem IsBoundedMonotoneClass.mem_of_tendstoUniformly {H : Set (X → ℝ)}
    (hH : IsBoundedMonotoneClass H) {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ n, f n ∈ H) (hlim : TendstoUniformly f g atTop) : g ∈ H := by
  sorry

/-- Closure under bounded increasing pointwise limits. -/
theorem IsBoundedMonotoneClass.mem_of_monotone_bounded {H : Set (X → ℝ)}
    (hH : IsBoundedMonotoneClass H) {f : ℕ → X → ℝ} {g : X → ℝ} (C : ℝ)
    (hf : ∀ n, f n ∈ H) (hbdd : ∀ n x, |f n x| ≤ C) (hmono : Monotone f)
    (hlim : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) : g ∈ H := by
  sorry

/-- Closure under bounded decreasing pointwise limits. -/
theorem IsBoundedMonotoneClass.mem_of_antitone_bounded {H : Set (X → ℝ)}
    (hH : IsBoundedMonotoneClass H) {f : ℕ → X → ℝ} {g : X → ℝ} (C : ℝ)
    (hf : ∀ n, f n ∈ H) (hbdd : ∀ n x, |f n x| ≤ C) (hanti : Antitone f)
    (hlim : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) : g ∈ H := by
  sorry

/-- Bounded π-system functional monotone class theorem (D&M A I.19–22; Cohn §1.6 Thm. 1.6.2). -/
theorem IsBoundedMonotoneClass.mem_of_measurable_bounded {C : Set (Set X)} (hC : IsPiSystem C)
    {H : Set (X → ℝ)} (hH : IsBoundedMonotoneClass H)
    (hCH : ∀ s ∈ C, s.indicator (1 : X → ℝ) ∈ H)
    {f : X → ℝ} (hf : Measurable[generateFrom C] f) (hbdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    f ∈ H := by
  sorry

/-- Scalar (`RCLike 𝕜`) π-system functional monotone class theorem. -/
theorem IsBoundedMonotoneClass.mem_rclike_of_measurable_bounded {𝕜 : Type*} [RCLike 𝕜]
    {C : Set (Set X)} (hC : IsPiSystem C) {H : Set (X → 𝕜)}
    (hadd : ∀ ⦃f g : X → 𝕜⦄, f ∈ H → g ∈ H → f + g ∈ H)
    (hsmul : ∀ (c : 𝕜) ⦃f : X → 𝕜⦄, f ∈ H → c • f ∈ H)
    (hreal : IsBoundedMonotoneClass {f : X → ℝ | (fun x ↦ (RCLike.ofReal (f x) : 𝕜)) ∈ H})
    (hCH : ∀ s ∈ C, s.indicator (1 : X → 𝕜) ∈ H)
    {f : X → 𝕜} (hf : Measurable[generateFrom C] f) (hbdd : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) :
    f ∈ H := by
  sorry

/-- π-system functional monotone class theorem for `TauCeti.BoundedBorelFunction`. -/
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

/-- Eliminator for the bounded π-system functional monotone class theorem. -/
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

/-! ### §1.2 Multiplicative and lattice functional monotone class theorems -/

section MultiplicativeMonotoneClass

variable {X β : Type*}

/-- Uniformly bounded family of real functions closed under multiplication (D&M A I.21). -/
structure IsMultiplicativeClass (M : Set (X → ℝ)) : Prop where
  /-- Every function in `M` is uniformly bounded. -/
  bounded : ∀ f ∈ M, ∃ C : ℝ, ∀ x, |f x| ≤ C
  /-- `M` is closed under pointwise multiplication. -/
  mul_mem : ∀ ⦃f g : X → ℝ⦄, f ∈ M → g ∈ M → f * g ∈ M

/-- σ-algebra on `X` generated by `M : Set (X → β)`. -/
@[instance_reducible]
def generateFromFunctions [MeasurableSpace β] (M : Set (X → β)) : MeasurableSpace X :=
  ⨆ f ∈ M, MeasurableSpace.comap f inferInstance

/-- Every `f ∈ M` is `generateFromFunctions M`-measurable. -/
theorem measurable_of_mem_generateFromFunctions [MeasurableSpace β] {M : Set (X → β)}
    {f : X → β} (hf : f ∈ M) : Measurable[generateFromFunctions M] f :=
  Measurable.of_comap_le (le_iSup₂ (f := fun g (_ : g ∈ M) ↦ MeasurableSpace.comap g inferInstance)
    f hf)

/-- `generateFromFunctions M ≤ m` iff every `f ∈ M` is `m`-measurable. -/
theorem generateFromFunctions_le_iff [MeasurableSpace β] {M : Set (X → β)}
    {m : MeasurableSpace X} :
    generateFromFunctions M ≤ m ↔ ∀ f ∈ M, Measurable[m] f := by
  simp [generateFromFunctions, measurable_iff_comap_le]

/-- Monotonicity of `generateFromFunctions`. -/
theorem generateFromFunctions_mono [MeasurableSpace β] {M₁ M₂ : Set (X → β)} (h : M₁ ⊆ M₂) :
    generateFromFunctions M₁ ≤ generateFromFunctions M₂ :=
  iSup₂_mono' fun f hf ↦ ⟨f, h hf, le_rfl⟩

/-- The empty family generates `⊥`. -/
@[simp]
theorem generateFromFunctions_empty [MeasurableSpace β] :
    generateFromFunctions (∅ : Set (X → β)) = ⊥ := by
  simp [generateFromFunctions]

/-- Unit indicators of `C` generate `MeasurableSpace.generateFrom C`. -/
theorem generateFromFunctions_image_indicator (C : Set (Set X)) :
    generateFromFunctions ((fun s : Set X ↦ s.indicator (1 : X → ℝ)) '' C) =
      generateFrom C := by
  sorry

/-- The generated bounded monotone class over a multiplicative class is closed under multiplication.
-/
theorem generatedBoundedMonotoneClass_mul_mem {M : Set (X → ℝ)} (hM : IsMultiplicativeClass M)
    {f g : X → ℝ} (hf : f ∈ generatedBoundedMonotoneClass M)
    (hg : g ∈ generatedBoundedMonotoneClass M) :
    f * g ∈ generatedBoundedMonotoneClass M := by
  sorry

/-- The generated bounded monotone class over a multiplicative class is closed under `|·|`. -/
theorem generatedBoundedMonotoneClass_abs_mem {M : Set (X → ℝ)} (hM : IsMultiplicativeClass M)
    {f : X → ℝ} (hf : f ∈ generatedBoundedMonotoneClass M) :
    |f| ∈ generatedBoundedMonotoneClass M := by
  sorry

/-- Multiplicative functional monotone class theorem (D&M A I.21–22.1). -/
theorem IsBoundedMonotoneClass.mem_of_multiplicativeClass {M : Set (X → ℝ)}
    (hM : IsMultiplicativeClass M) {H : Set (X → ℝ)} (hH : IsBoundedMonotoneClass H)
    (hMH : M ⊆ H) {f : X → ℝ} (hf : Measurable[generateFromFunctions M] f)
    (hbdd : ∃ C : ℝ, ∀ x, |f x| ≤ C) : f ∈ H := by
  sorry

/-- Eliminator for the multiplicative functional monotone class theorem. -/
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

/-- Lattice functional monotone class theorem (D&M A I.22.3). -/
theorem mem_of_lattice_monotone_limits {C H : Set (X → ℝ)}
    (hC_bdd : ∀ f ∈ C, ∃ M : ℝ, ∀ x, |f x| ≤ M)
    (hC_one : (1 : X → ℝ) ∈ C)
    (hC_add : ∀ ⦃f g : X → ℝ⦄, f ∈ C → g ∈ C → f + g ∈ C)
    (hC_smul : ∀ (c : ℝ) ⦃f : X → ℝ⦄, f ∈ C → c • f ∈ C)
    (hC_inf : ∀ ⦃f g : X → ℝ⦄, f ∈ C → g ∈ C → f ⊓ g ∈ C)
    (hCH : C ⊆ H)
    (hH_mono : ∀ ⦃f : ℕ → X → ℝ⦄ ⦃g : X → ℝ⦄ (M : ℝ),
      (∀ n, f n ∈ H) → (∀ n x, |f n x| ≤ M) → Monotone f →
      (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) → g ∈ H)
    (hH_anti : ∀ ⦃f : ℕ → X → ℝ⦄ ⦃g : X → ℝ⦄ (M : ℝ),
      (∀ n, f n ∈ H) → (∀ n x, |f n x| ≤ M) → Antitone f →
      (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) → g ∈ H)
    {f : X → ℝ} (hf : Measurable[generateFromFunctions C] f)
    (hbdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) : f ∈ H := by
  sorry

/-- Bounded continuous functions capture all bounded Borel functions on `HasOuterApproxClosed`
spaces. -/
theorem IsBoundedMonotoneClass.mem_of_boundedContinuousFunction
    [TopologicalSpace X] [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X]
    {H : Set (X → ℝ)} (hH : IsBoundedMonotoneClass H)
    (hcont : ∀ f : BoundedContinuousFunction X ℝ, (f : X → ℝ) ∈ H)
    {f : X → ℝ} (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ x, |f x| ≤ C) : f ∈ H := by
  sorry

/-- Bounded continuous functions generate `borel X` on `HasOuterApproxClosed` spaces. -/
theorem generateFromFunctions_boundedContinuousFunction_eq_borel
    [TopologicalSpace X] [HasOuterApproxClosed X] :
    generateFromFunctions (Set.range fun f : BoundedContinuousFunction X ℝ ↦ (f : X → ℝ)) =
      borel X := by
  sorry

/-- Strict Baire–Borel separation on `Set.Iic (Ordinal.omega 1)` (Bogachev II Ex. 7.1.3). -/
theorem generateFromFunctions_boundedContinuousFunction_lt_borel_Iic_omega1 :
    generateFromFunctions
        (Set.range fun f : BoundedContinuousFunction (Set.Iic (Ordinal.omega 1)) ℝ ↦
          (f : Set.Iic (Ordinal.omega 1) → ℝ)) <
      borel (Set.Iic (Ordinal.omega 1)) := by
  sorry

end MultiplicativeMonotoneClass

/-! ### §1.3 Conical `ℝ≥0∞`-valued monotone class theorem -/

section ConicalMonotoneClass

variable {X : Type*}

/-- Cone of `ℝ≥0∞` functions containing `1`, closed under `+`, `ℝ≥0`-scaling, `1 - f`, and monotone
`⨆`. -/
structure IsMonotoneCone (K : Set (X → ℝ≥0∞)) : Prop where
  /-- The constant function `1` belongs to `K`. -/
  one_mem : (1 : X → ℝ≥0∞) ∈ K
  /-- `K` is closed under pointwise addition. -/
  add_mem : ∀ ⦃f g : X → ℝ≥0∞⦄, f ∈ K → g ∈ K → f + g ∈ K
  /-- `K` is closed under `ℝ≥0` scalar multiplication. -/
  smul_mem : ∀ (c : ℝ≥0) ⦃f : X → ℝ≥0∞⦄, f ∈ K → c • f ∈ K
  /-- `K` is closed under unit complementation `1 - f` of `[0, 1]`-valued members. -/
  sub_one_mem : ∀ ⦃f : X → ℝ≥0∞⦄, f ∈ K → (∀ x, f x ≤ 1) → (fun x ↦ 1 - f x) ∈ K
  /-- `K` is closed under countable monotone suprema. -/
  iSup_mem : ∀ ⦃f : ℕ → X → ℝ≥0∞⦄, (∀ n, f n ∈ K) → Monotone f →
    (fun x ↦ ⨆ n, f n x) ∈ K

namespace IsMonotoneCone

variable {K : Set (X → ℝ≥0∞)}

/-- A monotone cone contains `0`. -/
theorem zero_mem (hK : IsMonotoneCone K) : (0 : X → ℝ≥0∞) ∈ K := by
  simpa using hK.smul_mem 0 hK.one_mem

/-- Closure under `ℝ≥0∞`-scaling. -/
theorem ennreal_smul_mem (hK : IsMonotoneCone K) (c : ℝ≥0∞) {f : X → ℝ≥0∞} (hf : f ∈ K) :
    (fun x ↦ c * f x) ∈ K := by
  sorry

end IsMonotoneCone

/-- Monotone cone localized to spanning `A`, with subtraction below `(A n).indicator 1`. -/
structure IsLocalizedMonotoneCone (A : ℕ → Set X) (K : Set (X → ℝ≥0∞)) : Prop where
  /-- The constant function `0` belongs to `K`. -/
  zero_mem : (0 : X → ℝ≥0∞) ∈ K
  /-- `K` is closed under pointwise addition. -/
  add_mem : ∀ ⦃f g : X → ℝ≥0∞⦄, f ∈ K → g ∈ K → f + g ∈ K
  /-- `K` is closed under `ℝ≥0` scalar multiplication. -/
  smul_mem : ∀ (c : ℝ≥0) ⦃f : X → ℝ≥0∞⦄, f ∈ K → c • f ∈ K
  /-- `K` is closed under countable monotone suprema. -/
  iSup_mem : ∀ ⦃f : ℕ → X → ℝ≥0∞⦄, (∀ n, f n ∈ K) → Monotone f →
    (fun x ↦ ⨆ n, f n x) ∈ K
  /-- `K` is closed under proper subtraction for ordered pairs dominated by `(A n).indicator 1`. -/
  tsub_mem : ∀ (n : ℕ) ⦃f g : X → ℝ≥0∞⦄, f ∈ K → g ∈ K → f ≤ g →
    (∀ x, g x ≤ (A n).indicator (1 : X → ℝ≥0∞) x) → (fun x ↦ g x - f x) ∈ K

/-- Global conical `ℝ≥0∞` monotone class theorem (D&M A I.19–22). -/
theorem IsMonotoneCone.mem_of_measurable {C : Set (Set X)} (hC : IsPiSystem C)
    {K : Set (X → ℝ≥0∞)} (hK : IsMonotoneCone K)
    (hCK : ∀ s ∈ C, s.indicator (1 : X → ℝ≥0∞) ∈ K)
    {f : X → ℝ≥0∞} (hf : Measurable[generateFrom C] f) : f ∈ K := by
  sorry

/-- Localized (σ-finite) conical `ℝ≥0∞` monotone class theorem (D&M A I.19–22). -/
theorem IsLocalizedMonotoneCone.mem_of_measurable {C : Set (Set X)} (hC : IsPiSystem C)
    {A : ℕ → Set X} (hAC : ∀ n, A n ∈ C) (hA : ⋃ n, A n = Set.univ)
    {K : Set (X → ℝ≥0∞)} (hK : IsLocalizedMonotoneCone A K)
    (hCK : ∀ s ∈ C, s.indicator (1 : X → ℝ≥0∞) ∈ K)
    {f : X → ℝ≥0∞} (hf : Measurable[generateFrom C] f) : f ∈ K := by
  sorry

/-- Global multiplicative conical monotone class theorem. -/
theorem IsMonotoneCone.mem_of_multiplicativeClass {M : Set (X → ℝ)}
    (hM : IsMultiplicativeClass M) (hM_nonneg : ∀ f ∈ M, ∀ x, 0 ≤ f x)
    {K : Set (X → ℝ≥0∞)} (hK : IsMonotoneCone K)
    (hMK : ∀ f ∈ M, (fun x ↦ ENNReal.ofReal (f x)) ∈ K)
    {g : X → ℝ≥0∞} (hg : Measurable[generateFromFunctions M] g) : g ∈ K := by
  sorry

/-- Localized multiplicative conical monotone class theorem. -/
theorem IsLocalizedMonotoneCone.mem_of_multiplicativeClass {M : Set (X → ℝ)}
    (hM : IsMultiplicativeClass M) (hM_nonneg : ∀ f ∈ M, ∀ x, 0 ≤ f x)
    {A : ℕ → Set X} (hAm : ∀ n, MeasurableSet[generateFromFunctions M] (A n))
    (hA : ⋃ n, A n = Set.univ)
    {K : Set (X → ℝ≥0∞)} (hK : IsLocalizedMonotoneCone A K)
    (hAK : ∀ n, (A n).indicator (1 : X → ℝ≥0∞) ∈ K)
    (hMK : ∀ n, ∀ f ∈ M, (A n).indicator (fun x ↦ ENNReal.ofReal (f x)) ∈ K)
    {g : X → ℝ≥0∞} (hg : Measurable[generateFromFunctions M] g) : g ∈ K := by
  sorry

/-- Eliminator for the `ℝ≥0∞` conical π-system monotone class theorem. -/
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

/-- Equal-mass finite measures agreeing on a generating multiplicative class are equal. -/
theorem measure_eq_of_integral_eq_on_mulClass {α : Type*} [mα : MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M : Set (α → ℝ)} (hM : IsMultiplicativeClass M) (hgen : mα = generateFromFunctions M)
    (huniv : μ Set.univ = ν Set.univ)
    (hEq : ∀ f ∈ M, ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν := by
  sorry

/-- Measures agreeing on `w` and `f * w` across a generating multiplicative class are equal. -/
theorem measure_ext_of_sigmaFinite_integral_eq_of_mul {α : Type*} [mα : MeasurableSpace α]
    {μ ν : Measure α} {M : Set (α → ℝ)} (hM : IsMultiplicativeClass M)
    (hgen : mα = generateFromFunctions M)
    {w : α → ℝ} (hw_meas : Measurable w) (hw_pos : ∀ x, 0 < w x)
    (hw_μ : Integrable w μ) (hw_ν : Integrable w ν)
    (hw_eq : ∫ x, w x ∂μ = ∫ x, w x ∂ν)
    (hEq : ∀ f ∈ M, ∫ x, f x * w x ∂μ = ∫ x, f x * w x ∂ν) : μ = ν := by
  sorry

/-- Equal-mass finite product measures agreeing on elementary bounded products are equal. -/
theorem measure_prod_eq_of_integral_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ρ₁ ρ₂ : Measure (α × β)} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (huniv : ρ₁ Set.univ = ρ₂ Set.univ)
    (hEq : ∀ (f : α → ℝ) (g : β → ℝ), Measurable f → Measurable g →
      (∃ C, ∀ x, |f x| ≤ C) → (∃ D, ∀ y, |g y| ≤ D) →
      ∫ p, f p.1 * g p.2 ∂ρ₁ = ∫ p, f p.1 * g p.2 ∂ρ₂) : ρ₁ = ρ₂ := by
  sorry

/-- Measures agreeing and finite on a spanning sequence in a generating π-system have equal
`lintegral`. -/
theorem lintegral_eq_of_eq_on_piSystem_spanning {α : Type*} [mα : MeasurableSpace α]
    {μ ν : Measure α} {C : Set (Set α)} (hC : IsPiSystem C) (hgen : mα = generateFrom C)
    {A : ℕ → Set α} (hAC : ∀ n, A n ∈ C) (hA : ⋃ n, A n = Set.univ)
    (hfin : ∀ n, μ (A n) < ∞) (hEq : ∀ s ∈ C, μ s = ν s)
    {f : α → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, f x ∂μ = ∫⁻ x, f x ∂ν := by
  sorry

/-- Pointwise finite equal-mass kernels agreeing on a generating multiplicative class are equal. -/
theorem kernel_eq_of_integral_eq_on_mulClass {α β : Type*} [MeasurableSpace α]
    [mβ : MeasurableSpace β] {κ η : Kernel α β}
    [∀ a, IsFiniteMeasure (κ a)] [∀ a, IsFiniteMeasure (η a)]
    {M : Set (β → ℝ)} (hM : IsMultiplicativeClass M) (hgen : mβ = generateFromFunctions M)
    (huniv : ∀ a, κ a Set.univ = η a Set.univ)
    (hEq : ∀ a, ∀ f ∈ M, ∫ b, f b ∂κ a = ∫ b, f b ∂η a) : κ = η := by
  sorry

/-- Banach `condExp` uniqueness from `∫ X = ∫ Y` and `∫ g • X = ∫ g • Y` on a multiplicative class.
-/
theorem condExp_ae_eq_of_integral_mul_eq_on_mulClass {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hm : m ≤ m₀) {μ : Measure[m₀] Ω} [SigmaFinite (μ.trim hm)]
    {M : Set (Ω → ℝ)} (hM : IsMultiplicativeClass M) (hgen : m = generateFromFunctions M)
    {X Y : Ω → E} (hX : Integrable X μ) (hY : Integrable Y μ)
    (hmean : ∫ ω, X ω ∂μ = ∫ ω, Y ω ∂μ)
    (hEq : ∀ g ∈ M, ∫ ω, g ω • X ω ∂μ = ∫ ω, g ω • Y ω ∂μ) :
    μ[X | m] =ᵐ[μ] μ[Y | m] := by
  sorry

/-- Parametrized Bochner integral measurability from a generating multiplicative class. -/
theorem measurable_integral_of_mulClass {α β : Type*} [mα : MeasurableSpace α]
    [mβ : MeasurableSpace β] {m : MeasurableSpace (α × β)}
    (hm : m ≤ (⊤ : MeasurableSpace α).prod mβ)
    (μ : α → Measure β) [∀ a, IsFiniteMeasure (μ a)]
    (hmeas_univ : Measurable fun a ↦ μ a Set.univ)
    {M : Set (α × β → ℝ)} (hM : IsMultiplicativeClass M) (hgen : m = generateFromFunctions M)
    (hmeas : ∀ f ∈ M, Measurable (fun a ↦ ∫ b, f (a, b) ∂μ a))
    {f : α × β → ℝ} (hf : Measurable[m] f) (hbdd : ∃ C : ℝ, ∀ p, |f p| ≤ C) :
    Measurable (fun a ↦ ∫ b, f (a, b) ∂μ a) := by
  sorry

/-- Parametrized `lintegral` measurability from a nonnegative generating multiplicative class. -/
theorem measurable_lintegral_of_mulClass {α β : Type*} [mα : MeasurableSpace α]
    [mβ : MeasurableSpace β] {m : MeasurableSpace (α × β)}
    (hm : m ≤ (⊤ : MeasurableSpace α).prod mβ)
    (μ : α → Measure β) [∀ a, IsFiniteMeasure (μ a)]
    (hmeas_univ : Measurable fun a ↦ μ a Set.univ)
    {M : Set (α × β → ℝ)} (hM : IsMultiplicativeClass M) (hM_nonneg : ∀ f ∈ M, ∀ p, 0 ≤ f p)
    (hgen : m = generateFromFunctions M)
    (hmeas : ∀ f ∈ M, Measurable (fun a ↦ ∫⁻ b, ENNReal.ofReal (f (a, b)) ∂μ a))
    {g : α × β → ℝ≥0∞} (hg : Measurable[m] g) :
    Measurable (fun a ↦ ∫⁻ b, g (a, b) ∂μ a) := by
  sorry

/-- Localized parametrized `lintegral` measurability from a generating π-system. -/
theorem measurable_lintegral_of_piSystem_spanning {α β : Type*} [mα : MeasurableSpace α]
    [mβ : MeasurableSpace β] {m : MeasurableSpace (α × β)}
    (hm : m ≤ (⊤ : MeasurableSpace α).prod mβ)
    (μ : α → Measure β) {C : Set (Set (α × β))} (hC : IsPiSystem C) (hgen : m = generateFrom C)
    {A : ℕ → Set (α × β)} (hAC : ∀ n, A n ∈ C) (hA : ⋃ n, A n = Set.univ)
    (hfin : ∀ n a, μ a (Prod.mk a ⁻¹' A n) < ∞)
    (hmeas : ∀ s ∈ C, Measurable fun a ↦ μ a (Prod.mk a ⁻¹' s))
    {g : α × β → ℝ≥0∞} (hg : Measurable[m] g) :
    Measurable (fun a ↦ ∫⁻ b, g (a, b) ∂μ a) := by
  sorry

/-- Bounded monotone class eliminator for `Filtration.predictable` from `{⊥} ×ˢ A` and `Ioi s ×ˢ A`.
-/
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

/-- Bounded monotone class eliminator for `Filtration.predictable` from `{⊥} ×ˢ A` and `Ioc s t ×ˢ
A`. -/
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

/-- Completed product σ-algebra `(ℱ ⊗ 𝒢)_{μ × ν}` on `α × β`. -/
@[instance_reducible]
def prodCompletionMeasurableSpace (μ : Measure α) (ν : Measure β) : MeasurableSpace (α × β) :=
  NullMeasurableSpace.instMeasurableSpace (α := α × β) (μ := μ.prod ν)

/-- Product of completed σ-algebras `ℱ_μ ⊗ 𝒢_ν` on `α × β`. -/
@[instance_reducible]
def completionProdMeasurableSpace (μ : Measure α) (ν : Measure β) : MeasurableSpace (α × β) :=
  @Prod.instMeasurableSpace α β
    (NullMeasurableSpace.instMeasurableSpace (α := α) (μ := μ))
    (NullMeasurableSpace.instMeasurableSpace (α := β) (μ := ν))

/-- Identity map from the completed product to the product of completions. -/
def toCompletionProd (μ : Measure α) (ν : Measure β)
    (z : NullMeasurableSpace (α × β) (μ.prod ν)) :
    NullMeasurableSpace α μ × NullMeasurableSpace β ν :=
  ((z : α × β).1, (z : α × β).2)

/-- Completion preserves `SigmaFinite`. -/
theorem sigmaFinite_completion (μ : Measure α) [SigmaFinite μ] :
    SigmaFinite μ.completion := by
  sorry

/-- Completion preserves `SFinite`. -/
theorem sFinite_completion (μ : Measure α) [SFinite μ] :
    SFinite μ.completion := by
  sorry

/-- Inclusion `ℱ_μ ⊗ 𝒢_ν ≤ (ℱ ⊗ 𝒢)_{μ × ν}`. -/
theorem completionProdMeasurableSpace_le_prodCompletionMeasurableSpace
    (μ : Measure α) (ν : Measure β) :
    completionProdMeasurableSpace μ ν ≤ prodCompletionMeasurableSpace μ ν := by
  sorry

/-- `toCompletionProd μ ν` is measurable. -/
theorem measurable_toCompletionProd (μ : Measure α) (ν : Measure β) :
    Measurable (toCompletionProd μ ν) := by
  sorry

/-- `toCompletionProd μ ν` is measure-preserving for s-finite `ν`. -/
theorem measurePreserving_toCompletionProd (μ : Measure α) (ν : Measure β) [SFinite ν] :
    MeasurePreserving (toCompletionProd μ ν)
      (μ.prod ν).completion (μ.completion.prod ν.completion) := by
  sorry

/-- Outer-measure equality `μ.completion.prod ν.completion = μ.prod ν` (Folland §2.5 Thm. 2.39; Cohn
§5.2). -/
theorem prod_completion_apply_eq_prod (μ : Measure α) (ν : Measure β) [SFinite ν]
    (s : Set (α × β)) :
    (μ.completion.prod ν.completion) s = (μ.prod ν) s := by
  sorry

/-- Coincidence of null-measurable sets for `μ.completion.prod ν.completion` and `μ.prod ν`. -/
theorem nullMeasurableSet_prod_completion_iff (μ : Measure α) (ν : Measure β) [SFinite ν]
    (s : Set (α × β)) :
    @NullMeasurableSet (NullMeasurableSpace α μ × NullMeasurableSpace β ν) _ s
      (μ.completion.prod ν.completion) ↔ NullMeasurableSet s (μ.prod ν) := by
  sorry

/-- Strict σ-algebra inclusion `ℱ_μ ⊗ 𝒢_ν < (ℱ ⊗ 𝒢)_{μ × ν}` from a non-null-measurable set and a
nonempty null set. -/
theorem completionProdMeasurableSpace_lt_of_not_nullMeasurableSet
    {μ : Measure α} {ν : Measure β} {V : Set α} (hV : ¬ NullMeasurableSet V μ)
    {B : Set β} (hBne : B.Nonempty) (hB0 : ν B = 0) :
    completionProdMeasurableSpace μ ν < prodCompletionMeasurableSpace μ ν := by
  sorry

/-- Existence of a Vitali non-Lebesgue-measurable subset of `[0, 1]`. -/
theorem exists_not_nullMeasurableSet_volume_real :
    ∃ V : Set ℝ, V ⊆ Icc 0 1 ∧ ¬ NullMeasurableSet V (volume : Measure ℝ) := by
  sorry

/-- The product of two copies of completed Lebesgue measure on `ℝ` is incomplete. -/
theorem not_isComplete_volume_completion_prod :
    ¬ ((volume : Measure ℝ).completion.prod (volume : Measure ℝ).completion).IsComplete := by
  sorry

/-- Strict inclusion `ℒ(ℝ) ⊗ ℒ(ℝ) < (ℬ(ℝ) ⊗ ℬ(ℝ))_{vol × vol}`. -/
theorem completionProdMeasurableSpace_lt_prodCompletionMeasurableSpace_real :
    completionProdMeasurableSpace (volume : Measure ℝ) (volume : Measure ℝ) <
      prodCompletionMeasurableSpace (volume : Measure ℝ) (volume : Measure ℝ) := by
  sorry

end CompletedProductComparison

/-! ### §2.2 Null sections and the completed Tonelli theorem -/

section CompletedTonelli

variable {α β γ E : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A `ρ`-null-measurable map into a countably generated space agrees `ρ`-a.e. with a measurable
map. -/
theorem exists_measurable_ae_eq_of_nullMeasurable [CountablyGenerated γ]
    {ρ : Measure α} {f : α → γ} (hf : NullMeasurable f ρ) :
    ∃ f₀ : α → γ, Measurable f₀ ∧ f =ᵐ[ρ] f₀ := by
  sorry

/-- Completion leaves `lintegral` unchanged. -/
theorem lintegral_completion_eq (μ : Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x : NullMeasurableSpace α μ, f x ∂μ.completion = ∫⁻ x, f x ∂μ := by
  sorry

/-- Completion preserves Bochner integrability. -/
theorem integrable_completion_iff (μ : Measure α) (f : α → E) :
    Integrable (α := NullMeasurableSpace α μ) f μ.completion ↔ Integrable f μ := by
  sorry

/-- Completion leaves Bochner `integral` unchanged. -/
theorem integral_completion_eq (μ : Measure α) (f : α → E) :
    ∫ x : NullMeasurableSpace α μ, f x ∂μ.completion = ∫ x, f x ∂μ := by
  sorry

/-- Almost every vertical section of a `(μ.prod ν)`-null set is `ν`-null. -/
theorem ae_measure_prodMk_left_eq_zero_of_null {μ : Measure α} {ν : Measure β} [SFinite ν]
    {N : Set (α × β)} (hN : (μ.prod ν) N = 0) :
    ∀ᵐ x ∂μ, ν (Prod.mk x ⁻¹' N) = 0 := by
  sorry

/-- Almost every vertical section of a completed-product measurable set is `ν`-null-measurable. -/
theorem ae_nullMeasurableSet_prodMk_left {μ : Measure α} {ν : Measure β} [SFinite ν]
    {s : Set (α × β)} (hs : NullMeasurableSet s (μ.prod ν)) :
    ∀ᵐ x ∂μ, NullMeasurableSet (Prod.mk x ⁻¹' s) ν := by
  sorry

/-- The vertical section-measure function is `μ`-null-measurable. -/
theorem nullMeasurable_measure_prodMk_left {μ : Measure α} {ν : Measure β} [SFinite ν]
    {s : Set (α × β)} (hs : NullMeasurableSet s (μ.prod ν)) :
    NullMeasurable (fun x : α ↦ ν.completion (Prod.mk x ⁻¹' s)) μ := by
  sorry

/-- Completed product measure as the completed integral of section measures. -/
theorem completion_prod_apply {μ : Measure α} {ν : Measure β} [SFinite ν]
    {s : Set (α × β)} (hs : NullMeasurableSet s (μ.prod ν)) :
    (μ.prod ν).completion s =
      ∫⁻ x : NullMeasurableSpace α μ, ν.completion (Prod.mk x ⁻¹' s) ∂μ.completion := by
  sorry

/-- Almost every vertical slice of a `(μ.prod ν)`-null-measurable `ℝ≥0∞` function is
`ν`-null-measurable. -/
theorem NullMeasurable.ae_prodMk_left_ennreal {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : α × β → ℝ≥0∞} (hf : NullMeasurable f (μ.prod ν)) :
    ∀ᵐ x ∂μ, NullMeasurable (fun y ↦ f (x, y)) ν := by
  sorry

/-- The inner completed `lintegral` is `μ`-null-measurable. -/
theorem NullMeasurable.lintegral_prod_right_completion {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : α × β → ℝ≥0∞} (hf : NullMeasurable f (μ.prod ν)) :
    NullMeasurable (fun x : α ↦ ∫⁻ y : NullMeasurableSpace β ν, f (x, y) ∂ν.completion) μ := by
  sorry

/-- Completed Tonelli theorem (Folland §2.5 Thm. 2.39; Cohn §5.2). -/
theorem lintegral_completion_prod {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : α × β → ℝ≥0∞} (hf : NullMeasurable f (μ.prod ν)) :
    ∫⁻ z : NullMeasurableSpace (α × β) (μ.prod ν), f z ∂(μ.prod ν).completion =
      ∫⁻ x : NullMeasurableSpace α μ,
        ∫⁻ y : NullMeasurableSpace β ν, f (x, y) ∂ν.completion ∂μ.completion := by
  sorry

/-- Completed Tonelli theorem in symmetric order. -/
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

/-- Vertical slices of a completed-product strongly measurable function are a.e. strongly
measurable. -/
theorem StronglyMeasurable.ae_prodMk_left_completion {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : NullMeasurableSpace (α × β) (μ.prod ν) → E} (hf : StronglyMeasurable f) :
    ∀ᵐ x ∂μ.completion,
      StronglyMeasurable (fun y : NullMeasurableSpace β ν ↦ f (x, y)) := by
  sorry

/-- The inner completed Bochner integral of a strongly measurable function is strongly measurable.
-/
theorem StronglyMeasurable.integral_prod_right_completion {μ : Measure α} {ν : Measure β}
    [SFinite ν] {f : NullMeasurableSpace (α × β) (μ.prod ν) → E} (hf : StronglyMeasurable f) :
    StronglyMeasurable
      (fun x : NullMeasurableSpace α μ ↦
        ∫ y : NullMeasurableSpace β ν, f (x, y) ∂ν.completion) := by
  sorry

/-- Slice and partial-integral strong measurability and integrability for second-countable targets.
-/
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

/-- Completed Fubini integrability criterion. -/
theorem integrable_completion_prod_iff {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : NullMeasurableSpace (α × β) (μ.prod ν) → E}
    (hf : AEStronglyMeasurable f (μ.prod ν).completion) :
    Integrable f (μ.prod ν).completion ↔
      (∀ᵐ x ∂μ.completion, Integrable (fun y : NullMeasurableSpace β ν ↦ f (x, y)) ν.completion) ∧
      Integrable (fun x : NullMeasurableSpace α μ ↦
        ∫ y : NullMeasurableSpace β ν, ‖f (x, y)‖ ∂ν.completion) μ.completion := by
  sorry

/-- Completed Bochner Fubini theorem (Folland §2.5 Thm. 2.39; Cohn §5.2). -/
theorem integral_completion_prod {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : NullMeasurableSpace (α × β) (μ.prod ν) → E}
    (hf : Integrable f (μ.prod ν).completion) :
    ∫ z : NullMeasurableSpace (α × β) (μ.prod ν), f z ∂(μ.prod ν).completion =
      ∫ x : NullMeasurableSpace α μ,
        ∫ y : NullMeasurableSpace β ν, f (x, y) ∂ν.completion ∂μ.completion := by
  sorry

/-- Completed Bochner Fubini theorem in symmetric order. -/
theorem integral_completion_prod_symm {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : NullMeasurableSpace (α × β) (μ.prod ν) → E}
    (hf : Integrable f (μ.prod ν).completion) :
    ∫ z : NullMeasurableSpace (α × β) (μ.prod ν), f z ∂(μ.prod ν).completion =
      ∫ y : NullMeasurableSpace β ν,
        ∫ x : NullMeasurableSpace α μ, f (x, y) ∂μ.completion ∂ν.completion := by
  sorry

/-- Swap of iterated completed Bochner integrals. -/
theorem integral_completion_integral_swap {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : NullMeasurableSpace (α × β) (μ.prod ν) → E}
    (hf : Integrable f (μ.prod ν).completion) :
    ∫ x : NullMeasurableSpace α μ,
        ∫ y : NullMeasurableSpace β ν, f (x, y) ∂ν.completion ∂μ.completion =
      ∫ y : NullMeasurableSpace β ν,
        ∫ x : NullMeasurableSpace α μ, f (x, y) ∂μ.completion ∂ν.completion := by
  sorry

/-- Real completed Fubini theorem with slice null-measurability (Folland §2.5 Thm. 2.39; Cohn §5.2).
-/
theorem integral_completion_prod_real {μ : Measure α} {ν : Measure β} [SFinite ν]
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

/-! ## Layer 3: Vitali–Hahn–Saks theorem and general-measure Dunford–Pettis compactness -/

/-! ### §3.1 Completeness and the Baire property of the space of measured sets -/

section MeasuredSetsComplete

variable {α E 𝕜 : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [RCLike 𝕜]

/-- Fast-Cauchy Borel–Cantelli convergence to `limsup` in `TauCeti.FiniteMeasuredSets μ`. -/
theorem exists_tendsto_finiteMeasuredSets_of_tsum_edist_ne_top {μ : Measure α}
    (s : ℕ → TauCeti.FiniteMeasuredSets μ)
    (hsum : (∑' k, edist (s k) (s (k + 1))) ≠ ∞) :
    ∃ t : TauCeti.FiniteMeasuredSets μ, (t : Set α) = limsup (fun k ↦ (s k : Set α)) atTop ∧
      Tendsto s atTop (𝓝 t) := by
  sorry

/-- Completeness of `MeasuredSets μ` and its quotient (Dunford–Schwartz III.7.1; Bogachev I Thm.
1.12.6). -/
theorem completeSpace_measuredSets (μ : Measure α) [IsFiniteMeasure μ] :
    CompleteSpace (MeasuredSets μ) ∧ CompleteSpace (SeparationQuotient (MeasuredSets μ)) := by
  sorry

/-- Baire property of `MeasuredSets μ` and its `SeparationQuotient`. -/
theorem baireSpace_measuredSets (μ : Measure α) [IsFiniteMeasure μ] :
    BaireSpace (MeasuredSets μ) ∧ BaireSpace (SeparationQuotient (MeasuredSets μ)) := by
  sorry

/-- Completeness of `TauCeti.FiniteMeasuredSets μ` and its `SeparationQuotient`. -/
theorem completeSpace_finiteMeasuredSets (μ : Measure α) :
    CompleteSpace (TauCeti.FiniteMeasuredSets μ) ∧
      CompleteSpace (SeparationQuotient (TauCeti.FiniteMeasuredSets μ)) := by
  sorry

/-- Uniform continuity on `MeasuredSets lam` of an `ε`–`δ` AC vector measure. -/
theorem uniformContinuous_vectorMeasure_measuredSets {lam : Measure α} [IsFiniteMeasure lam]
    (ν : VectorMeasure α E)
    (hν : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ s, MeasurableSet s → lam s ≤ δ → ‖ν s‖ ≤ ε) :
    UniformContinuous (fun s : MeasuredSets lam ↦ ν (s : Set α)) := by
  sorry

/-- Uniform continuity on `MeasuredSets lam` of an AC scalar vector measure. -/
theorem uniformContinuous_scalarVectorMeasure_on_measuredSets {lam : Measure α}
    [IsFiniteMeasure lam] {ν : VectorMeasure α 𝕜} (hν : ν ≪ᵥ lam.toENNRealVectorMeasure) :
    UniformContinuous (fun s : MeasuredSets lam ↦ ν (s : Set α)) := by
  sorry

end MeasuredSetsComplete

/-! ### §3.2 Pettis, Bartle–Dunford–Schwartz, Vitali–Hahn–Saks, Nikodým, and Brooks–Jewett theorems -/

section VitaliHahnSaks

variable {ι α E 𝕜 : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [RCLike 𝕜]

/-- Uniform `ε`–`δ` absolute continuity of a family of vector measures against `lam`. -/
def UniformlyAbsolutelyContinuous (μ : ι → VectorMeasure α E) (lam : Measure α) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
    ∀ i s, MeasurableSet s → lam s ≤ δ → ‖μ i s‖ ≤ ε

/-- Finite dominating measure from variations of a sequence of vector measures. -/
def controlMeasure (μ : ℕ → VectorMeasure α E) : Measure α :=
  Measure.sum fun n : ℕ ↦
    (((2 : ℝ≥0∞) ^ (n + 1) * (1 + (μ n).variation Set.univ))⁻¹) • (μ n).variation

/-- Finitely additive set function vanishing on pairwise disjoint sequences (Diestel–Uhl I.4). -/
structure IsStronglyAdditive (μ : Set α → E) : Prop where
  /-- `μ ∅ = 0`. -/
  map_empty : μ ∅ = 0
  /-- Finite additivity on disjoint measurable sets. -/
  map_union : ∀ ⦃s t : Set α⦄, MeasurableSet s → MeasurableSet t → Disjoint s t →
    μ (s ∪ t) = μ s + μ t
  /-- Values on pairwise disjoint measurable sequences tend to `0`. -/
  tendsto_disjoint : ∀ s : ℕ → Set α, (∀ k, MeasurableSet (s k)) → Pairwise (Disjoint on s) →
    Tendsto (fun k ↦ μ (s k)) atTop (𝓝 0)

/-- `controlMeasure μ` is finite. -/
theorem isFiniteMeasure_controlMeasure (μ : ℕ → VectorMeasure α E)
    [∀ n, IsFiniteMeasure (μ n).variation] :
    IsFiniteMeasure (controlMeasure μ) := by
  sorry

/-- `controlMeasure μ` dominates each `(μ n).variation` and preserves `≪ lam`. -/
theorem absolutelyContinuous_controlMeasure (μ : ℕ → VectorMeasure α E)
    [∀ n, IsFiniteMeasure (μ n).variation] (lam : Measure α) :
    (∀ n, (μ n).variation ≪ controlMeasure μ) ∧
      ((∀ n, (μ n).variation ≪ lam) → controlMeasure μ ≪ lam) := by
  sorry

/-- Pettis's theorem: `μ ≪ᵥ lam` iff `ε`–`δ` AC (Diestel–Uhl I.2 Thm. 1). -/
theorem vectorMeasure_absolutelyContinuous_iff_forall_exists_norm_le
    {μ : VectorMeasure α E} {lam : Measure α} :
    μ ≪ᵥ lam.toENNRealVectorMeasure ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
        ∀ s, MeasurableSet s → lam s ≤ δ → ‖μ s‖ ≤ ε := by
  sorry

/-- Bartle–Dunford–Schwartz finite control measure `lam ≤ μ.semivariation` (Diestel–Uhl I.2 Cor. 6).
-/
theorem exists_controlMeasure [NormedSpace ℝ E] (μ : VectorMeasure α E) :
    ∃ lam : Measure α, IsFiniteMeasure lam ∧ μ ≪ᵥ lam.toENNRealVectorMeasure ∧
      ∀ s, MeasurableSet s → lam s ≤ μ.semivariation s := by
  sorry

/-- Vitali–Hahn–Saks Baire-category core on finite `lam`. -/
theorem uniformlyAbsolutelyContinuous_of_forall_cauchySeq_of_isFiniteMeasure
    {lam : Measure α} [IsFiniteMeasure lam] {μ : ℕ → VectorMeasure α E}
    (hac : ∀ n, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ s, MeasurableSet s → lam s ≤ δ → ‖μ n s‖ ≤ ε)
    (hcauchy : ∀ s, MeasurableSet s → CauchySeq (fun n ↦ μ n s)) :
    UniformlyAbsolutelyContinuous μ lam := by
  sorry

/-- Banach Vitali–Hahn–Saks theorem without finite variation (Diestel–Uhl I.4). -/
theorem uniformlyAbsolutelyContinuous_of_forall_cauchySeq [NormedSpace ℝ E] {lam : Measure α}
    {μ : ℕ → VectorMeasure α E}
    (hac : ∀ n, μ n ≪ᵥ lam.toENNRealVectorMeasure)
    (hcauchy : ∀ s, MeasurableSet s → CauchySeq (fun n ↦ μ n s)) :
    UniformlyAbsolutelyContinuous μ lam := by
  sorry

/-- Banach Nikodým convergence with uniform countable additivity (Diestel–Uhl I.4). -/
theorem nikodym_convergence_banach [NormedSpace ℝ E] [CompleteSpace E] {μ : ℕ → VectorMeasure α E}
    (hcauchy : ∀ s, MeasurableSet s → CauchySeq (fun n ↦ μ n s)) :
    ∃ ν : VectorMeasure α E,
      (∀ s, MeasurableSet s → Tendsto (fun n ↦ μ n s) atTop (𝓝 (ν s))) ∧
      (∀ F : ℕ → Set α, (∀ k, MeasurableSet (F k)) → Antitone F → (⋂ k, F k = ∅) →
        Tendsto (fun k ↦ ⨆ n : ℕ, ‖μ n (F k)‖) atTop (𝓝 0)) := by
  sorry

/-- Banach Nikodým boundedness in semivariation (Diestel–Uhl I.3 Thm. 1). -/
theorem nikodym_boundedness_banach [NormedSpace ℝ E] {μ : ι → VectorMeasure α E}
    (hbdd : ∀ s, MeasurableSet s → ∃ M : ℝ, ∀ i, ‖μ i s‖ ≤ M) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ i, (μ i).semivariation Set.univ ≤ C := by
  sorry

/-- Brooks–Jewett theorem for setwise Cauchy strongly additive sequences (Diestel–Uhl I.4). -/
theorem brooks_jewett {μ : ℕ → Set α → E} (hsa : ∀ n, IsStronglyAdditive (μ n))
    (hcauchy : ∀ s, MeasurableSet s → CauchySeq (fun n ↦ μ n s))
    {s : ℕ → Set α} (hsm : ∀ k, MeasurableSet (s k)) (hdisj : Pairwise (Disjoint on s)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ n : ℕ, ‖μ n (s k)‖ ≤ ε := by
  sorry

/-- Uniform AC of scalar vector measures iff uniform AC of their variations. -/
theorem uniformlyAbsolutelyContinuous_iff_variation {μ : ι → VectorMeasure α 𝕜} {lam : Measure α} :
    UniformlyAbsolutelyContinuous μ lam ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
        ∀ i s, MeasurableSet s → lam s ≤ δ → (μ i).variation s ≤ ε := by
  sorry

/-- Scalar Vitali–Hahn–Saks theorem (D&M A II.23; Dunford–Schwartz III.7.2). -/
theorem vitaliHahnSaks {μ : ℕ → VectorMeasure α 𝕜} {lam : Measure α}
    (hac : ∀ n, μ n ≪ᵥ lam.toENNRealVectorMeasure)
    (hconv : ∀ s, MeasurableSet s → ∃ L : 𝕜, Tendsto (fun n ↦ μ n s) atTop (𝓝 L)) :
    UniformlyAbsolutelyContinuous μ lam ∧
      ∃ ν : VectorMeasure α 𝕜, ν ≪ᵥ lam.toENNRealVectorMeasure ∧
        ∀ s, MeasurableSet s → Tendsto (fun n ↦ μ n s) atTop (𝓝 (ν s)) := by
  sorry

/-- Scalar Nikodým convergence theorem (Dunford–Schwartz III.7.4). -/
theorem nikodym_convergence {μ : ℕ → VectorMeasure α 𝕜}
    (hconv : ∀ s, MeasurableSet s → ∃ L : 𝕜, Tendsto (fun n ↦ μ n s) atTop (𝓝 L)) :
    ∃ ν : VectorMeasure α 𝕜,
      ∀ s, MeasurableSet s → Tendsto (fun n ↦ μ n s) atTop (𝓝 (ν s)) := by
  sorry

/-- Uniform countable additivity along `F k ↓ ∅`. -/
theorem tendsto_iSup_norm_of_antitone_empty {μ : ℕ → VectorMeasure α 𝕜}
    (hconv : ∀ s, MeasurableSet s → ∃ L : 𝕜, Tendsto (fun n ↦ μ n s) atTop (𝓝 L))
    {F : ℕ → Set α} (hFm : ∀ k, MeasurableSet (F k)) (hanti : Antitone F)
    (hempty : ⋂ k, F k = ∅) :
    Tendsto (fun k ↦ ⨆ n : ℕ, ‖μ n (F k)‖) atTop (𝓝 0) := by
  sorry

/-- Scalar Nikodým boundedness in total variation (Dunford–Schwartz IV.9.8). -/
theorem nikodym_boundedness {μ : ι → VectorMeasure α 𝕜}
    (hbdd : ∀ s, MeasurableSet s → ∃ M : ℝ, ∀ i, ‖μ i s‖ ≤ M) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ i, (μ i).variation Set.univ ≤ C := by
  sorry

end VitaliHahnSaks

/-! ### §3.3 Tail tightness in `L¹` and the general Dunford–Pettis theorem -/

section SigmaFiniteDunfordPettis

variable {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]

/-- Uniform `L¹` tightness of `A` outside finite-`μ`-measure sets. -/
def HasUniformFiniteMeasureTails {μ : Measure α} (A : Set (Lp 𝕜 1 μ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s : Set α, MeasurableSet s ∧ μ s < ∞ ∧
    ∀ f ∈ A, ∫ x in sᶜ, ‖(f : α → 𝕜) x‖ ∂μ ≤ ε

/-- Every subset of `L¹(μ)` has uniform finite-measure tails when `μ` is finite. -/
theorem hasUniformFiniteMeasureTails_of_isFiniteMeasure {μ : Measure α} [IsFiniteMeasure μ]
    (A : Set (Lp 𝕜 1 μ)) : HasUniformFiniteMeasureTails A := by
  sorry

/-- Equivalence of tail tightness with decay along `spanningSets μ` under `UnifIntegrable`. -/
theorem hasUniformFiniteMeasureTails_iff_spanningSets {μ : Measure α} [SigmaFinite μ]
    {A : Set (Lp 𝕜 1 μ)} (hui : UnifIntegrable (fun f : A ↦ (f : α → 𝕜)) 1 μ) :
    HasUniformFiniteMeasureTails A ↔
      ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ f ∈ A, ∫ x in (spanningSets μ n)ᶜ, ‖(f : α → 𝕜) x‖ ∂μ ≤ ε := by
  sorry

/-- General Dunford–Pettis compactness criterion in `L¹(μ)` (D&M A II.25; Dunford–Schwartz IV.8.9).
-/
theorem isCompact_closure_toWeakSpace_iff_uniformIntegrable_and_tails {μ : Measure α}
    (A : Set (Lp 𝕜 1 μ)) :
    IsCompact (closure (toWeakSpace 𝕜 (Lp 𝕜 1 μ) '' A)) ↔
      UniformIntegrable (fun f : A ↦ (f : α → 𝕜)) 1 μ ∧ HasUniformFiniteMeasureTails A := by
  sorry

/-- Classical `ε`–`δ` Dunford–Pettis criterion in `L¹(μ)` (Bogachev I Thm. 4.7.18). -/
theorem isCompact_closure_toWeakSpace_iff_classical {μ : Measure α} (A : Set (Lp 𝕜 1 μ)) :
    IsCompact (closure (toWeakSpace 𝕜 (Lp 𝕜 1 μ) '' A)) ↔
      IsBounded A ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ f ∈ A, ∀ s, MeasurableSet s →
        μ s ≤ ENNReal.ofReal δ → ∫ x in s, ‖(f : α → 𝕜) x‖ ∂μ ≤ ε) ∧
      HasUniformFiniteMeasureTails A := by
  sorry

end SigmaFiniteDunfordPettis

/-! ### §3.4 Weak sequential completeness of `L¹`, weak-to-strong convergence, and measure families -/

section WeakSequentialCompleteness

variable {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]

/-- Weak sequential completeness of `L¹(μ)` (Dunford–Schwartz IV.8.6; Bogachev I Thm. 4.7.18). -/
theorem exists_tendsto_toWeakSpace_of_forall_cauchySeq_general {μ : Measure α}
    {u : ℕ → Lp 𝕜 1 μ}
    (hu : ∀ φ : StrongDual 𝕜 (Lp 𝕜 1 μ), CauchySeq fun n ↦ φ (u n)) :
    ∃ f : Lp 𝕜 1 μ, Tendsto (fun n ↦ toWeakSpace 𝕜 (Lp 𝕜 1 μ) (u n)) atTop
      (𝓝 (toWeakSpace 𝕜 (Lp 𝕜 1 μ) f)) := by
  sorry

/-- Weak convergence in `L¹(μ)` iff set integrals are Cauchy on all measurable sets (Bogachev I Thm.
4.7.20). -/
theorem exists_tendsto_toWeakSpace_iff_forall_cauchySeq_setIntegral {μ : Measure α}
    {u : ℕ → Lp 𝕜 1 μ} :
    (∃ f : Lp 𝕜 1 μ, Tendsto (fun n ↦ toWeakSpace 𝕜 (Lp 𝕜 1 μ) (u n)) atTop
      (𝓝 (toWeakSpace 𝕜 (Lp 𝕜 1 μ) f))) ↔
      ∀ s : Set α, MeasurableSet s → CauchySeq (fun n ↦ ∫ x in s, (u n : α → 𝕜) x ∂μ) := by
  sorry

/-- Weak convergence to `f` in `L¹(μ)` iff set integrals converge to those of `f`. -/
theorem tendsto_toWeakSpace_iff_forall_tendsto_setIntegral {μ : Measure α}
    {u : ℕ → Lp 𝕜 1 μ} {f : Lp 𝕜 1 μ} :
    Tendsto (fun n ↦ toWeakSpace 𝕜 (Lp 𝕜 1 μ) (u n)) atTop (𝓝 (toWeakSpace 𝕜 (Lp 𝕜 1 μ) f)) ↔
      ∀ s, MeasurableSet s →
        Tendsto (fun n ↦ ∫ x in s, (u n : α → 𝕜) x ∂μ) atTop
          (𝓝 (∫ x in s, (f : α → 𝕜) x ∂μ)) := by
  sorry

/-- Weak `L¹` convergence plus `f ≤ liminf u n` a.e. on `A` gives `L¹(A)` convergence (D&M A II.26).
-/
theorem tendsto_setIntegral_abs_sub_of_tendsto_toWeakSpace_of_le_liminf {μ : Measure α}
    {u : ℕ → Lp ℝ 1 μ} {f : Lp ℝ 1 μ}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 1 μ) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 1 μ) f)))
    {A : Set α} (hA : MeasurableSet A)
    (hliminf : ∀ᵐ x ∂μ.restrict A,
      ((f : α → ℝ) x : EReal) ≤ liminf (fun n ↦ ((u n : α → ℝ) x : EReal)) atTop) :
    Tendsto (fun n ↦ ∫ x in A, |(u n : α → ℝ) x - (f : α → ℝ) x| ∂μ) atTop (𝓝 0) := by
  sorry

/-- Dunford–Pettis compactness for Radon–Nikodym densities of scalar vector-measure families. -/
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

/-! ## Layer 4: Liftings and regular disintegrations beyond standard Borel spaces -/

/-! ### §4.1 Compact-approximable measures, Suslin Radon regularity, and liftings -/

section CompactApproximableAndLifting

/-- Marczewski compact-approximability via a measurable compact system (Pachl §1; Fremlin §451). -/
def IsCompactApproximable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) : Prop :=
  ∃ K : Set (Set Y), IsCompactSystem K ∧ ∅ ∈ K ∧ (∀ s ∈ K, MeasurableSet s) ∧
    (∀ s ∈ K, ∀ t ∈ K, s ∪ t ∈ K) ∧ ν.InnerRegularWRT (· ∈ K) MeasurableSet

/-- Lower density into `μ`-null-measurable sets preserving `∅`, `univ`, `=ᵐ`, and `∩` (Bogachev II
Def. 10.5.1). -/
structure LowerDensity {X : Type*} [MeasurableSpace X] (μ : Measure X) where
  toFun : Set X → Set X
  nullMeasurableSet : ∀ {s : Set X}, MeasurableSet s → NullMeasurableSet (toFun s) μ
  ae_eq : ∀ {s : Set X}, MeasurableSet s → toFun s =ᵐ[μ] s
  map_empty : toFun ∅ = ∅
  map_univ : toFun Set.univ = Set.univ
  congr_ae : ∀ {s t : Set X}, MeasurableSet s → MeasurableSet t → s =ᵐ[μ] t → toFun s = toFun t
  map_inter : ∀ {s t : Set X}, MeasurableSet s → MeasurableSet t →
    toFun (s ∩ t) = toFun s ∩ toFun t

/-- Boolean set lifting extending `LowerDensity` with `map_union` and `map_compl` (Fremlin 341K). -/
structure SetLifting {X : Type*} [MeasurableSpace X] (μ : Measure X) extends LowerDensity μ where
  map_union : ∀ {s t : Set X}, MeasurableSet s → MeasurableSet t →
    toFun (s ∪ t) = toFun s ∪ toFun t
  map_compl : ∀ {s : Set X}, MeasurableSet s → toFun sᶜ = (toFun s)ᶜ

/-- Positive linear lifting of `L∞(μ)` into `μ`-null-measurable functions (Bogachev II Def. 10.5.1).
-/
structure PositiveLinearLifting {X : Type*} [MeasurableSpace X] (μ : Measure X) [NeZero μ] where
  toFun : Lp ℝ ∞ μ → (X → ℝ)
  nullMeasurable : ∀ f : Lp ℝ ∞ μ, NullMeasurable (toFun f) μ
  ae_eq : ∀ f : Lp ℝ ∞ μ, toFun f =ᵐ[μ] f
  map_one : toFun ((memLp_top_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))) = fun _ ↦ (1 : ℝ)
  map_add : ∀ f g : Lp ℝ ∞ μ, toFun (f + g) = toFun f + toFun g
  map_smul : ∀ (c : ℝ) (f : Lp ℝ ∞ μ), toFun (c • f) = c • toFun f
  nonneg : ∀ f : Lp ℝ ∞ μ, (0 : Lp ℝ ∞ μ) ≤ f → ∀ x, 0 ≤ toFun f x

/-- Multiplicative `L∞(μ)` algebra lifting extending `PositiveLinearLifting` (Fremlin 341K). -/
structure AlgebraLifting {X : Type*} [MeasurableSpace X] (μ : Measure X) [NeZero μ] extends
    PositiveLinearLifting μ where
  map_mul : ∀ f g h : Lp ℝ ∞ μ,
    (h : X → ℝ) =ᵐ[μ] (fun x ↦ (f : X → ℝ) x * (g : X → ℝ) x) → toFun h = toFun f * toFun g

/-- Every finite Radon measure on a Hausdorff space is compact-approximable. -/
theorem isCompactApproximable_of_innerRegularCompactLTTop {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop] :
    IsCompactApproximable ν := by
  sorry

/-- Schwartz's Suslin Radon theorem (Schwartz I.II.3 Thm. 10). -/
theorem innerRegular_and_regular_of_analyticSet_univ {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (hY : AnalyticSet (Set.univ : Set Y)) (ν : Measure Y) [IsFiniteMeasure ν] :
    ν.InnerRegular ∧ ν.Regular := by
  sorry

/-- Concentration of a finite Radon measure on pairwise disjoint compacta. -/
theorem exists_pairwise_disjoint_isCompact_ae_iUnion {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop] :
    ∃ K : ℕ → Set Y, (∀ n, IsCompact (K n)) ∧ Pairwise (Disjoint on K) ∧
      ν (⋃ n, K n)ᶜ = 0 := by
  sorry

/-- Every compact subset of a Suslin Hausdorff space is metrizable. -/
theorem metrizableSpace_of_isCompact_of_analyticSet_univ {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] (hY : AnalyticSet (Set.univ : Set Y))
    {K : Set Y} (hK : IsCompact K) :
    TopologicalSpace.MetrizableSpace K := by
  sorry

/-- Concentration of a finite Radon measure on a σ-compact `StandardBorelSpace` carrier. -/
theorem exists_sigmaCompact_standardBorel_carrier_of_innerRegular {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop]
    (hmet : ∀ K : Set Y, IsCompact K → TopologicalSpace.MetrizableSpace K) :
    ∃ Y₀ : Set Y, IsSigmaCompact Y₀ ∧ MeasurableSet Y₀ ∧ ν Y₀ᶜ = 0 ∧
      StandardBorelSpace Y₀ := by
  sorry

/-- Existence of a lower density on nonzero σ-finite spaces. -/
theorem exists_lowerDensity {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] [NeZero μ] : Nonempty (LowerDensity μ) := by
  sorry

/-- Existence of a Boolean set lifting on nonzero σ-finite spaces (Fremlin 341K). -/
theorem exists_setLifting {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] [NeZero μ] : Nonempty (SetLifting μ) := by
  sorry

/-- Positive linear lifting theorem (Fremlin 341K; Bogachev II Thm. 10.5.4). -/
theorem exists_positiveLinearLifting {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] [NeZero μ] : Nonempty (PositiveLinearLifting μ) := by
  sorry

/-- von Neumann–Maharam–Ionescu Tulcea algebra lifting theorem (Fremlin 341K; Bogachev II Thm.
10.5.4). -/
theorem exists_algebraLifting {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] [NeZero μ] : Nonempty (AlgebraLifting μ) := by
  sorry

end CompactApproximableAndLifting

/-! ### §4.2 Pachl's disintegration theorem and Suslin Radon disintegrations -/

section PachlDisintegration

/-- Markov kernel on `NullMeasurableSpace X ρ.fst` with `InnerRegular` fibers disintegrating `ρ`. -/
def IsRadonCondKernel {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) (κ : Kernel (NullMeasurableSpace X ρ.fst) Y) : Prop :=
  IsMarkovKernel κ ∧ (∀ x, (κ x).InnerRegular) ∧
    @Measure.map (NullMeasurableSpace X ρ.fst × Y) (X × Y) _ _ (Prod.map id id)
      (ρ.fst.completion ⊗ₘ κ) = ρ

/-- Compact Hausdorff Radon disintegration with regular fibers (Pachl Thm. 2.2; Fremlin 452O). -/
theorem exists_isRadonCondKernel_of_compactSpace {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (ρ : Measure (X × Y)) [IsFiniteMeasure ρ] [ρ.snd.InnerRegularCompactLTTop] :
    ∃ κ : Kernel (NullMeasurableSpace X ρ.fst) Y,
      IsRadonCondKernel ρ κ ∧ ∀ x, (κ x).Regular := by
  sorry

/-- Pachl's Radon disintegration theorem over a σ-finite base (Pachl Thm. 2.2; Fremlin 452O). -/
theorem exists_isRadonCondKernel {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : Measure (X × Y)) [SigmaFinite ρ.fst]
    (hRadon : ∀ A : Set X, MeasurableSet A → ρ.fst A < ∞ →
      (ρ.restrict (A ×ˢ Set.univ)).snd.InnerRegularCompactLTTop) :
    ∃ κ : Kernel (NullMeasurableSpace X ρ.fst) Y, IsRadonCondKernel ρ κ := by
  sorry

/-- Pachl's compact-approximable disintegration theorem (Pachl Thm. 3.5; Fremlin 452I). -/
theorem exists_disintegration_of_isCompactApproximable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y]
    (ρ : Measure (X × Y)) [SigmaFinite ρ.fst]
    (hcomp : ∀ A : Set X, MeasurableSet A → ρ.fst A < ∞ →
      IsCompactApproximable (ρ.restrict (A ×ˢ Set.univ)).snd) :
    ∃ κ : Kernel (NullMeasurableSpace X ρ.fst) Y,
      IsMarkovKernel κ ∧ (∀ x, IsCompactApproximable (κ x)) ∧
        @Measure.map (NullMeasurableSpace X ρ.fst × Y) (X × Y) _ _ (Prod.map id id)
          (ρ.fst.completion ⊗ₘ κ) = ρ := by
  sorry

/-- Uncompleted Radon disintegration over a complete σ-finite base. -/
theorem exists_isCondKernel_of_isComplete {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : Measure (X × Y)) [SigmaFinite ρ.fst] [ρ.fst.IsComplete]
    (hRadon : ∀ A : Set X, MeasurableSet A → ρ.fst A < ∞ →
      (ρ.restrict (A ×ˢ Set.univ)).snd.InnerRegularCompactLTTop) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ (∀ x, (κ x).InnerRegular) ∧ ρ.IsCondKernel κ := by
  sorry

/-- Uncompleted Radon disintegration into a countably generated Hausdorff Borel space. -/
theorem exists_isCondKernel_of_countablyGenerated {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    [CountablyGenerated Y] (ρ : Measure (X × Y)) [SigmaFinite ρ.fst]
    (hRadon : ∀ A : Set X, MeasurableSet A → ρ.fst A < ∞ →
      (ρ.restrict (A ×ˢ Set.univ)).snd.InnerRegularCompactLTTop) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ (∀ x, (κ x).InnerRegular) ∧ ρ.IsCondKernel κ := by
  sorry

/-- Almost-everywhere uniqueness of disintegrations into a countably generated space. -/
theorem ae_eq_of_isCondKernel_of_countablyGenerated {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [CountablyGenerated Y]
    (ρ : Measure (X × Y)) [SigmaFinite ρ.fst]
    (κ η : Kernel X Y) [IsFiniteKernel κ] [IsFiniteKernel η]
    [ρ.IsCondKernel κ] [ρ.IsCondKernel η] :
    κ =ᵐ[ρ.fst] η := by
  sorry

/-- Uncompleted σ-finite Suslin Radon disintegration (Bogachev II Thm. 10.6.6). -/
theorem exists_isMarkovKernel_innerRegular_compProd_eq_of_analyticSet_univ {X Y : Type*}
    [MeasurableSpace X] [TopologicalSpace Y] [T2Space Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y] (ρ : Measure (X × Y)) [SigmaFinite ρ.fst]
    (hY : AnalyticSet (Set.univ : Set Y)) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ (∀ x, (κ x).InnerRegular) ∧ ρ.fst ⊗ₘ κ = ρ := by
  sorry

/-- Chosen uncompleted Radon Markov disintegration kernel into a Suslin Hausdorff space. -/
def suslinCondKernel {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y] [T2Space Y]
    [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y] (ρ : Measure (X × Y)) [SigmaFinite ρ.fst]
    (hY : AnalyticSet (Set.univ : Set Y)) : Kernel X Y :=
  (exists_isMarkovKernel_innerRegular_compProd_eq_of_analyticSet_univ ρ hY).choose

/-- `suslinCondKernel ρ hY` is a Markov kernel. -/
instance instIsMarkovKernelSuslinCondKernel {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : Measure (X × Y)) [SigmaFinite ρ.fst] (hY : AnalyticSet (Set.univ : Set Y)) :
    IsMarkovKernel (suslinCondKernel ρ hY) :=
  (exists_isMarkovKernel_innerRegular_compProd_eq_of_analyticSet_univ ρ hY).choose_spec.1

/-- Every fiber of `suslinCondKernel ρ hY` is `InnerRegular`. -/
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

/-- `suslinCondKernel ρ hY` satisfies `ρ.IsCondKernel`. -/
instance instIsCondKernelSuslinCondKernel {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : Measure (X × Y)) [SigmaFinite ρ.fst] (hY : AnalyticSet (Set.univ : Set Y)) :
    ρ.IsCondKernel (suslinCondKernel ρ hY) :=
  ⟨compProd_fst_suslinCondKernel ρ hY⟩

/-- Almost-everywhere uniqueness of disintegrations into a Suslin Hausdorff space. -/
theorem eq_suslinCondKernel_of_measure_eq_compProd {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : Measure (X × Y)) [SigmaFinite ρ.fst] (hY : AnalyticSet (Set.univ : Set Y))
    (κ : Kernel X Y) [IsFiniteKernel κ] (hκ : ρ.fst ⊗ₘ κ = ρ) :
    κ =ᵐ[ρ.fst] suslinCondKernel ρ hY := by
  sorry

/-- Non-uniqueness of Markov disintegrations without countable generation. -/
theorem exists_ne_disintegrations_of_not_countablyGenerated :
    ∃ (ρ : Measure (Set.Icc (0 : ℝ) 1 × (Set.Icc (0 : ℝ) 1 → Bool)))
      (κ₁ κ₂ : Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1 → Bool)),
      IsProbabilityMeasure ρ ∧ IsMarkovKernel κ₁ ∧ IsMarkovKernel κ₂ ∧
      ρ.IsCondKernel κ₁ ∧ ρ.IsCondKernel κ₂ ∧ ∀ x, κ₁ x ≠ κ₂ x := by
  sorry

end PachlDisintegration

/-! ### §4.3 Proper regular conditional probabilities, atom concentration, and counterexamples -/

section ProperRegularCondProb

/-- Markov kernel representing a regular conditional probability given `m ≤ mΩ` (Cohn §10.4). -/
structure IsRegularCondProb {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure[mΩ] Ω)
    (m : MeasurableSpace Ω) (κ : @Kernel Ω Ω m mΩ) : Prop where
  /-- `m` is a sub-σ-algebra of `mΩ`. -/
  le : m ≤ mΩ
  /-- Every fiber `κ ω` is a probability measure on `(Ω, mΩ)`. -/
  isMarkovKernel : @IsMarkovKernel Ω Ω m mΩ κ
  /-- Integrating `ω ↦ κ ω A` over `G ∈ m` recovers `μ (G ∩ A)` for every `A ∈ mΩ`. -/
  setLIntegral_eq : ∀ A : Set Ω, MeasurableSet[mΩ] A → ∀ G : Set Ω, MeasurableSet[m] G →
    ∫⁻ ω in G, κ ω A ∂μ = μ (G ∩ A)

/-- Regular conditional probability with `κ ω G = G.indicator 1 ω` for all `G ∈ m` a.e. -/
def IsAEProperRegularCondProb {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure[mΩ] Ω)
    (m : MeasurableSpace Ω) (κ : @Kernel Ω Ω m mΩ) : Prop :=
  IsRegularCondProb μ m κ ∧
    ∀ᵐ ω ∂μ, ∀ G : Set Ω, MeasurableSet[m] G →
      κ ω G = G.indicator (1 : Ω → ℝ≥0∞) ω

/-- Regular conditional probability with `κ ω G = G.indicator 1 ω` for all `ω` and `G ∈ m`. -/
def IsProperRegularCondProb {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure[mΩ] Ω)
    (m : MeasurableSpace Ω) (κ : @Kernel Ω Ω m mΩ) : Prop :=
  IsRegularCondProb μ m κ ∧
    ∀ ω : Ω, ∀ G : Set Ω, MeasurableSet[m] G →
      κ ω G = G.indicator (1 : Ω → ℝ≥0∞) ω

/-- Equivalence of `IsRegularCondProb` with diagonal composition-product disintegration. -/
theorem isRegularCondProb_iff_compProd {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (μ : Measure[mΩ] Ω) [SigmaFinite (μ.trim hm)] (κ : @Kernel Ω Ω m mΩ) [IsMarkovKernel κ] :
    IsRegularCondProb μ m κ ↔
      @Measure.compProd Ω Ω m mΩ (μ.trim hm) κ =
        @Measure.map Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag μ := by
  sorry

/-- Equivalence of `IsRegularCondProb` with conditional expectation of indicators for finite `μ`. -/
theorem isRegularCondProb_iff_condExp {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (μ : Measure[mΩ] Ω) [IsFiniteMeasure μ] (κ : @Kernel Ω Ω m mΩ) [IsMarkovKernel κ] :
    IsRegularCondProb μ m κ ↔
      ∀ A : Set Ω, MeasurableSet[mΩ] A →
        (fun ω ↦ (κ ω).real A) =ᵐ[μ] μ[A.indicator (fun _ ↦ (1 : ℝ)) | m] := by
  sorry

/-- Mathlib's `condExpKernel` is a regular conditional probability. -/
theorem isRegularCondProb_condExpKernel {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ) :
    IsRegularCondProb μ m (condExpKernel μ m) := by
  sorry

/-- Banach `condExp` representation via a regular conditional probability. -/
theorem IsRegularCondProb.condExp_ae_eq_integral {Ω E : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure[mΩ] Ω} {κ : @Kernel Ω Ω m mΩ}
    (hκ : IsRegularCondProb μ m κ) [SigmaFinite (μ.trim hκ.le)] {f : Ω → E} (hf : Integrable f μ) :
    μ[f | m] =ᵐ[μ] fun ω ↦ ∫ y, f y ∂(κ ω) := by
  sorry

/-- Joint `(m.prod mΩ)`-measurable `condExp` disintegration. -/
theorem IsRegularCondProb.condExp_joint_ae_eq_integral {Ω E : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure[mΩ] Ω} {κ : @Kernel Ω Ω m mΩ}
    (hκ : IsRegularCondProb μ m κ) [SigmaFinite (μ.trim hκ.le)] {F : Ω × Ω → E}
    (hF_meas : @StronglyMeasurable (Ω × Ω) E _ (m.prod mΩ) F)
    (hF_int : Integrable (fun ω ↦ F (ω, ω)) μ) :
    μ[fun ω ↦ F (ω, ω) | m] =ᵐ[μ] fun ω ↦ ∫ y, F (ω, y) ∂(κ ω) := by
  sorry

/-- Simultaneous fiber constancy of `m`-measurable scalars under an a.e. proper version. -/
theorem IsAEProperRegularCondProb.ae_integral_mul_eq_mul_integral {Ω E : Type*}
    {m mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure[mΩ] Ω} {κ : @Kernel Ω Ω m mΩ}
    (hκ : IsAEProperRegularCondProb μ m κ) :
    ∀ᵐ ω ∂μ, ∀ (g : Ω → ℝ), Measurable[m] g → ∀ (f : Ω → E),
      ∫ y, g y • f y ∂(κ ω) = g ω • ∫ y, f y ∂(κ ω) := by
  sorry

/-- Strictly proper implies almost everywhere proper. -/
theorem IsProperRegularCondProb.isAEProper {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure[mΩ] Ω} {κ : @Kernel Ω Ω m mΩ} (hκ : IsProperRegularCondProb μ m κ) :
    IsAEProperRegularCondProb μ m κ := by
  sorry

/-- Strictly proper version for a countable finite-measure partition. -/
theorem exists_isProperRegularCondProb_of_countable_partition {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure[mΩ] Ω) {E : ℕ → Set Ω} (hEm : ∀ n, MeasurableSet[mΩ] (E n))
    (hEd : Pairwise (Disjoint on E)) (hEu : ⋃ n, E n = Set.univ) (hEfin : ∀ n, μ (E n) < ∞) :
    let m : MeasurableSpace Ω := generateFrom (Set.range E)
    ∃ κ : @Kernel Ω Ω m mΩ, @IsProperRegularCondProb Ω mΩ μ m κ := by
  sorry

/-- Regular conditional probabilities given countably generated `m` are a.e. proper (Cohn §10.4;
Blackwell–Ryll-Nardzewski). -/
theorem isAEProperRegularCondProb_of_countablyGenerated {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    [hm_cg : @CountablyGenerated Ω m]
    (μ : Measure[mΩ] Ω) {κ : @Kernel Ω Ω m mΩ} (hκ : IsRegularCondProb μ m κ) :
    IsAEProperRegularCondProb μ m κ := by
  sorry

/-- Almost-everywhere properness iff concentration on `m`-atoms. -/
theorem isAEProperRegularCondProb_iff_ae_measurableAtom {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    [hm_cg : @CountablyGenerated Ω m]
    (μ : Measure[mΩ] Ω) (κ : @Kernel Ω Ω m mΩ) :
    IsAEProperRegularCondProb μ m κ ↔
      IsRegularCondProb μ m κ ∧ ∀ᵐ ω ∂μ, κ ω (@measurableAtom Ω m ω) = 1 := by
  sorry

/-- Existence and uniqueness of uncompleted Radon regular conditional probabilities on Suslin
spaces. -/
theorem exists_isRegularCondProb_of_analyticSet_univ {Ω : Type*}
    [TopologicalSpace Ω] [T2Space Ω] [Nonempty Ω] [mΩ : MeasurableSpace Ω] [BorelSpace Ω]
    (hΩ : AnalyticSet (Set.univ : Set Ω)) (μ : Measure[mΩ] Ω)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)] :
    ∃ κ : @Kernel Ω Ω m mΩ,
      @IsRegularCondProb Ω mΩ μ m κ ∧ (∀ ω, @Measure.InnerRegular Ω mΩ _ (κ ω)) ∧
      ∀ κ' : @Kernel Ω Ω m mΩ, @IsRegularCondProb Ω mΩ μ m κ' →
        (fun ω ↦ κ' ω) =ᵐ[μ.trim hm] (fun ω ↦ κ ω) := by
  sorry

/-- A.e. proper Radon regular conditional probability on countably generated Hausdorff spaces. -/
theorem exists_isAEProperRegularCondProb_of_innerRegular {Ω : Type*}
    [TopologicalSpace Ω] [T2Space Ω] [Nonempty Ω] [mΩ : MeasurableSpace Ω] [BorelSpace Ω]
    [CountablyGenerated Ω] (μ : Measure[mΩ] Ω) [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) [hm_cg : @CountablyGenerated Ω m] :
    ∃ κ : @Kernel Ω Ω m mΩ,
      (∀ ω, @Measure.InnerRegular Ω mΩ _ (κ ω)) ∧ @IsAEProperRegularCondProb Ω mΩ μ m κ := by
  sorry

/-- Fiber concentration `κ x (X ⁻¹' {x}) = 1` a.e. for countably generated codomains. -/
theorem ae_condKernel_preimage_singleton_eq_one {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [CountablyGenerated α] [MeasurableSingletonClass α]
    {μ : Measure Ω} {X : Ω → α} (hX : Measurable X) [SFinite (μ.map X)]
    {κ : Kernel α Ω} [IsMarkovKernel κ]
    (hκ : (μ.map X) ⊗ₘ κ = μ.map fun ω ↦ (X ω, ω)) :
    ∀ᵐ x ∂μ.map X, κ x (X ⁻¹' {x}) = 1 := by
  sorry

/-- Failure of properness for the countable-cocountable σ-algebra (Blackwell–Ryll-Nardzewski; Cohn
§10.4). -/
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

/-- Dieudonné–Doob non-existence counterexample (Dieudonné; Bogachev II Ex. 10.4.19). -/
theorem exists_not_exists_isRegularCondProb :
    ∃ (mΩ m : MeasurableSpace (Set.Icc (0 : ℝ) 1)) (μ : Measure[mΩ] (Set.Icc (0 : ℝ) 1)),
      m ≤ mΩ ∧ @CountablyGenerated (Set.Icc (0 : ℝ) 1) m ∧ IsProbabilityMeasure μ ∧
        ¬ ∃ κ : @Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) m mΩ,
          @IsRegularCondProb (Set.Icc (0 : ℝ) 1) mΩ μ m κ := by
  sorry

end ProperRegularCondProb

/-! ### §4.4 Conditional distributions on Radon and Suslin spaces -/

section RadonAndSuslinCondDistrib

/-- Chosen uncompleted Radon conditional distribution into a Suslin Hausdorff space. -/
def suslinCondDistrib {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [TopologicalSpace β] [T2Space β] [Nonempty β] [MeasurableSpace β] [BorelSpace β]
    (hβ : AnalyticSet (Set.univ : Set β)) (Y : Ω → β) (X : Ω → α)
    (μ : Measure Ω) [SigmaFinite (μ.map X)] : Kernel α β :=
  haveI : SigmaFinite (μ.map fun ω ↦ (X ω, Y ω)).fst := by
    by_cases hμ : μ = 0
    · subst hμ; simp; infer_instance
    · by_cases h : AEMeasurable (fun ω ↦ (X ω, Y ω)) μ
      · have hfst : (μ.map fun ω ↦ (X ω, Y ω)).fst = μ.map X := by
          rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h]
          rfl
        rw [hfst]
        infer_instance
      · rw [Measure.map_of_not_aemeasurable_of_ne_zero h hμ]
        infer_instance
  suslinCondKernel (μ.map fun ω ↦ (X ω, Y ω)) hβ

/-- `suslinCondDistrib hβ Y X μ` is a Markov kernel. -/
instance instIsMarkovKernelSuslinCondDistrib {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [TopologicalSpace β] [T2Space β] [Nonempty β]
    [MeasurableSpace β] [BorelSpace β]
    (hβ : AnalyticSet (Set.univ : Set β)) (Y : Ω → β) (X : Ω → α)
    (μ : Measure Ω) [SigmaFinite (μ.map X)] :
    IsMarkovKernel (suslinCondDistrib hβ Y X μ) := by
  unfold suslinCondDistrib
  infer_instance

/-- Existence and a.e. uniqueness of Suslin Radon conditional distributions (Cohn §10.4; Bogachev II
§10.6). -/
theorem compProd_map_and_ae_unique_suslinCondDistrib {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [TopologicalSpace β] [T2Space β] [Nonempty β]
    [MeasurableSpace β] [BorelSpace β] (hβ : AnalyticSet (Set.univ : Set β))
    {μ : Measure Ω} {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) [SigmaFinite (μ.map X)] :
    (∀ x, (suslinCondDistrib hβ Y X μ x).InnerRegular) ∧
    (μ.map X) ⊗ₘ suslinCondDistrib hβ Y X μ = (μ.map fun ω ↦ (X ω, Y ω)) ∧
    ∀ κ : Kernel α β, [IsFiniteKernel κ] →
      (μ.map X) ⊗ₘ κ = (μ.map fun ω ↦ (X ω, Y ω)) →
      κ =ᵐ[μ.map X] suslinCondDistrib hβ Y X μ := by
  sorry

/-- Uncompleted Radon conditional distributions into countably generated spaces (Pachl Thm. 3.5;
Bogachev II §10.6). -/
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

/-- Radon conditional distributions over the completed marginal space. -/
theorem exists_radon_condDistrib_complete {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [TopologicalSpace β] [T2Space β] [Nonempty β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) [(μ.map Y).InnerRegularCompactLTTop] :
    ∃ κ : Kernel (NullMeasurableSpace α (μ.map fun ω ↦ (X ω, Y ω)).fst) β,
      IsRadonCondKernel (μ.map fun ω ↦ (X ω, Y ω)) κ := by
  sorry

/-- Banach `condExp` representation from a Markov conditional distribution. -/
theorem condExp_ae_eq_integral_of_compProd_eq {Ω α β E : Type*}
    [MeasurableSpace Ω] [mα : MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) [SigmaFinite (μ.map X)]
    {κ : Kernel α β} [IsMarkovKernel κ]
    (hκ : (μ.map X) ⊗ₘ κ = μ.map fun ω ↦ (X ω, Y ω))
    {f : α × β → E} (hf : Integrable f (μ.map fun ω ↦ (X ω, Y ω))) :
    μ[fun ω ↦ f (X ω, Y ω) | mα.comap X] =ᵐ[μ] fun ω ↦ ∫ y, f (X ω, y) ∂κ (X ω) := by
  sorry

/-- Agreement of `suslinCondDistrib` with Mathlib's `condDistrib` on standard Borel spaces. -/
theorem suslinCondDistrib_ae_eq_condDistrib {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [TopologicalSpace β] [T2Space β] [Nonempty β]
    [MeasurableSpace β] [BorelSpace β] [StandardBorelSpace β]
    (hβ : AnalyticSet (Set.univ : Set β))
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) :
    suslinCondDistrib hβ Y X μ =ᵐ[μ.map X] condDistrib Y X μ := by
  sorry

/-- Agreement of `suslinCondKernel` with Tau Ceti's `sigmaFiniteCondKernel` on standard Borel
spaces. -/
theorem suslinCondKernel_ae_eq_sigmaFiniteCondKernel {X Y : Type*}
    [MeasurableSpace X] [TopologicalSpace Y] [T2Space Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y]
    (hY : AnalyticSet (Set.univ : Set Y))
    (ρ : Measure (X × Y)) [SigmaFinite ρ.fst] :
    suslinCondKernel ρ hY =ᵐ[ρ.fst] ρ.sigmaFiniteCondKernel := by
  sorry

end RadonAndSuslinCondDistrib

end TauCetiRoadmap.FunctionalMonotoneClassAndRegularDisintegration
