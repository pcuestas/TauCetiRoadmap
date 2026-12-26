/-
Copyright (c) 2026 Tau Ceti Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import TauCeti.Probability.Martingale.ClassD
public import TauCeti.Probability.Process.Filtration.Optional
public import TauCetiRoadmap.GeneralTheoryOfProcesses.Suggested
public import TauCetiRoadmap.SemimartingaleIntegration.Suggested

/-!
# Continuous-time Hᵖ, BMO, and Burkholder–Davis–Gundy inequalities: suggested signatures

These signatures are suggested forms, not an exhaustive checklist. `README.md` is the definitive
roadmap.

The file follows the four layers of `README.md` on the time index `ℝ≥0`, consuming
`TauCetiRoadmap.GeneralTheoryOfProcesses.Suggested` and
`TauCetiRoadmap.SemimartingaleIntegration.Suggested`. Every `def`, `structure`, `abbrev`, and
`instance` has a real non-trivial body with no `sorry`; only `theorem` declarations use `sorry`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Function
open TauCetiRoadmap.GeneralTheoryOfProcesses
open TauCetiRoadmap.SemimartingaleIntegration

namespace TauCetiRoadmap.ContinuousTimeHpBMOAndBDG

/-! ## Layer 1: Optional dual projections, potentials, energy inequalities, and Garsia–Neveu -/

/-! ### §1.1 Raw increasing processes and optional dual projections -/

section OptionalDualProjection

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A raw (not necessarily adapted) right-continuous nondecreasing real process on `ℝ≥0` vanishing
at `0` with integrable terminal value. -/
structure HasRawIntegrableMono (A : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  measurable : ∀ t, Measurable (A t)
  monotone : ∀ ω, Monotone (A · ω)
  isRightContinuous : ∀ ω, IsRightContinuous (A · ω)
  zero_eq : ∀ ω, A 0 ω = 0
  integrable_sup : ∫⁻ ω, ⨆ t : ℝ≥0, ENNReal.ofReal (A t ω) ∂P < ∞

/-- A raw (not necessarily adapted) right-continuous nondecreasing process vanishing at `0` whose
stopped processes along a localizing sequence satisfy `HasRawIntegrableMono`. -/
structure HasRawLocallyIntegrableMono (A : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) : Prop where
  measurable : ∀ t, Measurable (A t)
  monotone : ∀ ω, Monotone (A · ω)
  isRightContinuous : ∀ ω, IsRightContinuous (A · ω)
  zero_eq : ∀ ω, A 0 ω = 0
  locally : Locally (HasRawIntegrableMono · P) 𝓕 A P

/-- `Ao` is an **optional dual projection** of a raw increasing process `A`: `Ao` is strongly
adapted, right-continuous, nondecreasing, vanishes at `0`, has locally integrable variation, and
its Doléans measure agrees with that of `A` on `𝓕.optional`. -/
structure IsOptionalDualProjection (A Ao : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) : Prop where
  stronglyAdapted : StronglyAdapted 𝓕 Ao
  monotone : ∀ ω, Monotone (Ao · ω)
  isRightContinuous : ∀ ω, IsRightContinuous (Ao · ω)
  zero_eq : ∀ ω, Ao 0 ω = 0
  hasLocallyIntegrableVariation : HasLocallyIntegrableVariation Ao 𝓕 P
  doleansMeasure_eq : ∀ S : Set (ℝ≥0 × Ω), MeasurableSet[𝓕.optional] S →
    doleansMeasureOfMono P A S = doleansMeasureOfMono P Ao S

open scoped Classical in
/-- The chosen **optional dual projection** `Aᵒ` of a raw increasing process `A`, or `0` if none
exists. -/
def optionalDualProjection (A : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    ℝ≥0 → Ω → ℝ :=
  if h : ∃ Ao, IsOptionalDualProjection A Ao 𝓕 P then h.choose else 0

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- **Existence of the optional dual projection** (Dellacherie–Meyer VI.73). -/
theorem HasRawLocallyIntegrableMono.exists_isOptionalDualProjection {A : ℝ≥0 → Ω → ℝ}
    (hA : HasRawLocallyIntegrableMono A 𝓕 P) :
    IsOptionalDualProjection A (optionalDualProjection A 𝓕 P) 𝓕 P :=
  sorry

/-- **Uniqueness of the optional dual projection** up to indistinguishability. -/
theorem IsOptionalDualProjection.indistinguishable {A Ao Ao' : ℝ≥0 → Ω → ℝ}
    (h₁ : IsOptionalDualProjection A Ao 𝓕 P) (h₂ : IsOptionalDualProjection A Ao' 𝓕 P) :
    Ao ≡ᵐ[P] Ao' :=
  sorry

/-- **Doléans integral characterization** of `Aᵒ` on nonnegative optional processes. -/
theorem IsOptionalDualProjection.lintegral_eq {A Ao : ℝ≥0 → Ω → ℝ}
    (hA : HasRawLocallyIntegrableMono A 𝓕 P) (hAo : IsOptionalDualProjection A Ao 𝓕 P)
    {H : ℝ≥0 × Ω → ℝ≥0∞} (hH : Measurable[𝓕.optional] H) :
    ∫⁻ ω, ∫⁻ s, H (s, ω) ∂(stieltjesMeasureOfMono (A · ω)) ∂P
      = ∫⁻ ω, ∫⁻ s, H (s, ω) ∂(stieltjesMeasureOfMono (Ao · ω)) ∂P :=
  sorry

/-- **Adjoint duality between optional projection and optional dual projection**
(Dellacherie–Meyer VI.73): `E[∫_{(0, t]} (ᵒX) dA] = E[∫_{(0, t]} X d(Aᵒ)]`. -/
theorem IsOptionalDualProjection.integral_stieltjesIntegral_optionalProjection
    {A Ao X Y : ℝ≥0 → Ω → ℝ} {c : ℝ}
    (hA : HasRawIntegrableMono A P) (hAo : IsOptionalDualProjection A Ao 𝓕 P)
    (hX_meas : StronglyMeasurable (Function.uncurry X)) (hX_bdd : ∀ t ω, |X t ω| ≤ c)
    (hXY : IsOptionalProjection 𝓕 P X Y) (t : ℝ≥0) :
    ∫ ω, stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (Y · ω) (A · ω) t ∂P
      = ∫ ω, stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (X · ω) (Ao · ω) t ∂P :=
  sorry

/-- An adapted increasing process vanishing at `0` is its own optional dual projection. -/
theorem IsOptionalDualProjection.of_stronglyAdapted {A : ℝ≥0 → Ω → ℝ}
    (hA_ad : StronglyAdapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_zero : ∀ ω, A 0 ω = 0)
    (hA_loc : HasLocallyIntegrableVariation A 𝓕 P) :
    IsOptionalDualProjection A A 𝓕 P :=
  sorry

/-- **Jumps of `Aᵒ` at stopping times** (Dellacherie–Meyer VI.75): `ΔAᵒ_τ = E[ΔA_τ | 𝓕_τ]`. -/
theorem IsOptionalDualProjection.jumpAt_ae_eq_condExp {A Ao : ℝ≥0 → Ω → ℝ}
    (hA : HasRawIntegrableMono A P) (hAo : IsOptionalDualProjection A Ao 𝓕 P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    jumpAt Ao τ =ᵐ[P] P[jumpAt A τ | hτ.measurableSpace] :=
  sorry

/-- **Compatibility with the predictable dual projection** `(Aᵒ)ᵖ = Aᵖ` (Dellacherie–Meyer VI.74–75). -/
theorem IsOptionalDualProjection.doleansMeasure_compensator_eq {A Ao : ℝ≥0 → Ω → ℝ}
    (hAo : IsOptionalDualProjection A Ao 𝓕 P) {S : Set (ℝ≥0 × Ω)}
    (hS : MeasurableSet[𝓕.predictable] S) :
    doleansMeasureOfMono P A S = doleansMeasureOfMono P (compensator Ao 𝓕 P) S :=
  sorry

/-- Signed extension of the optional dual projection via Jordan decomposition into positive and
negative variation processes. -/
theorem exists_signed_optionalDualProjection {A : ℝ≥0 → Ω → ℝ}
    (hA_meas : ∀ t, Measurable (A t)) (hA_fv : HasFiniteVariation A) (hA_zero : ∀ ω, A 0 ω = 0)
    (hA_pos : HasRawLocallyIntegrableMono (posVariationProcess A) 𝓕 P)
    (hA_neg : HasRawLocallyIntegrableMono (negVariationProcess A) 𝓕 P) :
    ∃ Ao : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕 Ao ∧ HasFiniteVariation Ao ∧ (∀ ω, Ao 0 ω = 0) ∧
      HasLocallyIntegrableVariation Ao 𝓕 P ∧
      Ao ≡ᵐ[P] (optionalDualProjection (posVariationProcess A) 𝓕 P
        - optionalDualProjection (negVariationProcess A) 𝓕 P) :=
  sorry

end OptionalDualProjection

/-! ### §1.2 Potentials generated by increasing processes and Meyer's energy identities -/

section PotentialsAndEnergy

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The terminal extended limit `A_∞ = sup_{t ≥ 0} A_t` of a nonnegative increasing process `A`. -/
def increasingLimit (A : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, ENNReal.ofReal (A t ω)

/-- The stopped value `A_τ` in `ℝ≥0∞` of a nonnegative increasing process `A`, equal to `A_∞` on
`{τ = ⊤}`. -/
def stoppedIncreasingValue (A : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ ω), ENNReal.ofReal (A t ω)

/-- The càdlàg potential `Z_t = E[A_∞ - A_t | 𝓕_t]` generated by an increasing process `A`. -/
def potentialOfIncreasing (A : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    ℝ≥0 → Ω → ℝ :=
  fun t ω ↦ cadlagModifReal (fun s ↦ P[fun ω' ↦ (increasingLimit A ω').toReal | 𝓕 s]) t ω - A t ω

/-- An adapted increasing process `A` with `A 0 = 0` has **bounded potential** (`BMO` potential) with
constant `C` if `E[A_∞ - A_{τ-} | 𝓕_τ] ≤ C` a.s. for every stopping time `τ`. -/
def IsBMOPotential (A : ℝ≥0 → Ω → ℝ) (C : ℝ≥0∞) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) : Prop :=
  StronglyAdapted 𝓕 A ∧ (∀ ω, Monotone (A · ω)) ∧ (∀ ω, IsRightContinuous (A · ω)) ∧
    (∀ ω, A 0 ω = 0) ∧
    ∀ τ : Ω → WithTop ℝ≥0, (hτ : IsStoppingTime 𝓕 τ) →
      condLExp hτ.measurableSpace P (fun ω ↦ increasingLimit A ω - leftValue A τ ω)
        ≤ᵐ[P] fun _ ↦ C

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- For an adapted increasing process `A` with `A 0 = 0` and integrable terminal limit,
`potentialOfIncreasing A 𝓕 P` is a nonnegative càdlàg supermartingale of class D vanishing at
infinity (Dellacherie–Meyer VI.89–92). -/
theorem potentialOfIncreasing_supermartingale_and_isClassD {A : ℝ≥0 → Ω → ℝ}
    (hA_ad : StronglyAdapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_zero : ∀ ω, A 0 ω = 0)
    (hA_int : ∫⁻ ω, increasingLimit A ω ∂P < ∞) :
    Supermartingale (potentialOfIncreasing A 𝓕 P) 𝓕 P ∧
      (∀ ω, IsCadlag (potentialOfIncreasing A 𝓕 P · ω)) ∧
      TauCeti.IsClassD (potentialOfIncreasing A 𝓕 P) 𝓕 P ∧
      (∀ t, 0 ≤ᵐ[P] potentialOfIncreasing A 𝓕 P t) ∧
      (∀ᵐ ω ∂P, Tendsto (potentialOfIncreasing A 𝓕 P · ω) atTop (𝓝 0)) :=
  sorry

/-- Pathwise Stieltjes quadratic energy identity:
`f_∞² = 2 ∫_{(0,∞)} (f_∞ - f_s) df_s + ∑_{s > 0} (Δf_s)²`. -/
theorem sq_increasingLimit_eq_stieltjes {f : ℝ≥0 → ℝ} (hf_mono : Monotone f)
    (hf_rc : IsRightContinuous f) (hf_zero : f 0 = 0)
    (hf_fin : ⨆ t : ℝ≥0, ENNReal.ofReal (f t) < ∞) :
    (⨆ t : ℝ≥0, ENNReal.ofReal (f t)) ^ 2 =
      2 * ∫⁻ s, ((⨆ t : ℝ≥0, ENNReal.ofReal (f t)) - ENNReal.ofReal (f s))
          ∂(stieltjesMeasureOfMono f)
        + ∑' s : ℝ≥0, ‖Δ f s‖ₑ ^ 2 :=
  sorry

/-- Pathwise Tonelli upper bound for `p > 1`:
`f_∞ᵖ ≤ p ∫_{(0,∞)} (f_∞ - f_{s-}) d(f_s^{p-1})`. -/
theorem rpow_increasingLimit_le_stieltjes {f : ℝ≥0 → ℝ} (hf_mono : Monotone f)
    (hf_rc : IsRightContinuous f) (hf_zero : f 0 = 0) {p : ℝ} (hp : 1 < p) :
    (⨆ t : ℝ≥0, ENNReal.ofReal (f t)) ^ p ≤
      ENNReal.ofReal p * ∫⁻ s, ((⨆ t : ℝ≥0, ENNReal.ofReal (f t))
          - ⨆ (u : ℝ≥0) (_ : u < s), ENNReal.ofReal (f u))
        ∂(stieltjesMeasureOfMono (fun t ↦ (f t) ^ (p - 1))) :=
  sorry

/-- **Meyer's energy identity** (Dellacherie–Meyer VI.99) for an adapted increasing process `A`. -/
theorem meyer_energy_identity {A : ℝ≥0 → Ω → ℝ}
    (hA_ad : StronglyAdapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_zero : ∀ ω, A 0 ω = 0)
    (hA_int : ∫⁻ ω, increasingLimit A ω ∂P < ∞) :
    ∫⁻ ω, (increasingLimit A ω) ^ 2 ∂P =
      2 * ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (potentialOfIncreasing A 𝓕 P s ω)
          ∂(stieltjesMeasureOfMono (A · ω)) ∂P
        + ∫⁻ ω, ∑' s : ℝ≥0, ‖Δ (A · ω) s‖ₑ ^ 2 ∂P :=
  sorry

/-- **Meyer's energy identity for a predictable increasing process** `A`:
`E[A_∞²] = E[∫_{(0,∞)} (Z_s + Z_{s-}) dA_s]`. -/
theorem meyer_energy_identity_predictable {A : ℝ≥0 → Ω → ℝ}
    (hA_pred : IsStronglyPredictable 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_zero : ∀ ω, A 0 ω = 0)
    (hA_int : ∫⁻ ω, increasingLimit A ω ∂P < ∞) :
    ∫⁻ ω, (increasingLimit A ω) ^ 2 ∂P =
      ∫⁻ ω, ∫⁻ s, ENNReal.ofReal (potentialOfIncreasing A 𝓕 P s ω
          + leftLimProcess (potentialOfIncreasing A 𝓕 P) s ω)
        ∂(stieltjesMeasureOfMono (A · ω)) ∂P :=
  sorry

/-- **Meyer's factorial energy inequality**, adapted form (Dellacherie–Meyer VI.99, VI.105):
under `IsBMOPotential A C 𝓕 P`, `E[(A_∞ - A_{τ-})ⁿ | 𝓕_τ] ≤ n! Cⁿ` and `E[A_∞ⁿ] ≤ n! Cⁿ`. -/
theorem meyer_energy_factorial_adapted {A : ℝ≥0 → Ω → ℝ} {C : ℝ≥0∞}
    (hA : IsBMOPotential A C 𝓕 P) (n : ℕ) :
    (∀ τ : Ω → WithTop ℝ≥0, (hτ : IsStoppingTime 𝓕 τ) →
      condLExp hτ.measurableSpace P (fun ω ↦ (increasingLimit A ω - leftValue A τ ω) ^ n)
        ≤ᵐ[P] fun _ ↦ (n.factorial : ℝ≥0∞) * C ^ n) ∧
    ∫⁻ ω, (increasingLimit A ω) ^ n ∂P ≤ (n.factorial : ℝ≥0∞) * C ^ n :=
  sorry

/-- **Meyer's factorial energy inequality**, predictable form: if `A` is predictable with
integrable limit and `Z_t ≤ C`, then `E[A_∞ⁿ] ≤ n! Cⁿ`. -/
theorem meyer_energy_factorial_predictable {A : ℝ≥0 → Ω → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hA_pred : IsStronglyPredictable 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_zero : ∀ ω, A 0 ω = 0)
    (hA_int : ∫⁻ ω, increasingLimit A ω ∂P < ∞)
    (hZ : ∀ t, ∀ᵐ ω ∂P, potentialOfIncreasing A 𝓕 P t ω ≤ C) (n : ℕ) :
    ∫⁻ ω, (increasingLimit A ω) ^ n ∂P ≤ (n.factorial : ℝ≥0∞) * (ENNReal.ofReal C) ^ n :=
  sorry

/-- **Meyer's real-exponent energy inequality**, adapted form (Dellacherie–Meyer VI.99–100):
under `IsBMOPotential A (ENNReal.ofReal C) 𝓕 P`, `E[A_∞ᵖ] ≤ Γ(p + 1) Cᵖ` for every `1 ≤ p < ∞`. -/
theorem meyer_energy_rpow_adapted {A : ℝ≥0 → Ω → ℝ} {C p : ℝ} (hC0 : 0 ≤ C) (hp : 1 ≤ p)
    (hA : IsBMOPotential A (ENNReal.ofReal C) 𝓕 P) :
    ∫⁻ ω, (increasingLimit A ω) ^ p ∂P ≤ ENNReal.ofReal (Real.Gamma (p + 1) * C ^ p) :=
  sorry

/-- **Meyer's real-exponent energy inequality**, predictable form (Dellacherie–Meyer VI.105):
if `A` is predictable with integrable limit and `Z_t ≤ C`, then `E[A_∞ᵖ] ≤ Γ(p + 1) Cᵖ` for
every `1 ≤ p < ∞`. -/
theorem meyer_energy_rpow_predictable {A : ℝ≥0 → Ω → ℝ} {C p : ℝ} (hC0 : 0 ≤ C) (hp : 1 ≤ p)
    (hA_pred : IsStronglyPredictable 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_zero : ∀ ω, A 0 ω = 0)
    (hA_int : ∫⁻ ω, increasingLimit A ω ∂P < ∞)
    (hZ : ∀ t, ∀ᵐ ω ∂P, potentialOfIncreasing A 𝓕 P t ω ≤ C) :
    ∫⁻ ω, (increasingLimit A ω) ^ p ∂P ≤ ENNReal.ofReal (Real.Gamma (p + 1) * C ^ p) :=
  sorry

end PotentialsAndEnergy

/-! ### §1.3 Garsia–Neveu inequality and continuous-time John–Nirenberg for bounded potentials -/

section GarsiaNeveuAndPotentialJN

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Extended exponential `x ↦ exp(x)` on `ℝ≥0∞`, mapping `⊤` to `⊤` and finite `x` to
`ENNReal.ofReal (Real.exp x.toReal)`. -/
def ennrealExp (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ⊤ then ⊤ else ENNReal.ofReal (Real.exp x.toReal)

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- **Garsia–Neveu inequality**, adapted form (Dellacherie–Meyer VI.102–103): if
`E[A_∞ - A_{τ-} | 𝓕_τ] ≤ E[X | 𝓕_τ]` for all stopping times `τ`, then `E[A_∞ᵖ] ≤ pᵖ E[Xᵖ]` for
every `1 ≤ p < ∞`. -/
theorem garsiaNeveu_adapted {A : ℝ≥0 → Ω → ℝ} {X : Ω → ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p)
    (hA_ad : StronglyAdapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_zero : ∀ ω, A 0 ω = 0)
    (hX : Measurable X)
    (hdom : ∀ τ : Ω → WithTop ℝ≥0, (hτ : IsStoppingTime 𝓕 τ) →
      condLExp hτ.measurableSpace P (fun ω ↦ increasingLimit A ω - leftValue A τ ω)
        ≤ᵐ[P] condLExp hτ.measurableSpace P X) :
    ∫⁻ ω, (increasingLimit A ω) ^ p ∂P ≤ ENNReal.ofReal (p ^ p) * ∫⁻ ω, (X ω) ^ p ∂P :=
  sorry

/-- **Garsia–Neveu inequality**, predictable form: if `A` is predictable and
`E[A_∞ - A_τ | 𝓕_τ] ≤ E[X | 𝓕_τ]` for all stopping times `τ`, then `E[A_∞ᵖ] ≤ pᵖ E[Xᵖ]` for
every `1 ≤ p < ∞`. -/
theorem garsiaNeveu_predictable {A : ℝ≥0 → Ω → ℝ} {X : Ω → ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p)
    (hA_pred : IsStronglyPredictable 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_zero : ∀ ω, A 0 ω = 0)
    (hX : Measurable X)
    (hdom : ∀ τ : Ω → WithTop ℝ≥0, (hτ : IsStoppingTime 𝓕 τ) →
      condLExp hτ.measurableSpace P (fun ω ↦ increasingLimit A ω - stoppedIncreasingValue A τ ω)
        ≤ᵐ[P] condLExp hτ.measurableSpace P X) :
    ∫⁻ ω, (increasingLimit A ω) ^ p ∂P ≤ ENNReal.ofReal (p ^ p) * ∫⁻ ω, (X ω) ^ p ∂P :=
  sorry

/-- **Continuous-time John–Nirenberg inequality for bounded potentials**, adapted form
(Dellacherie–Meyer VI.105): for `0 ≤ c` and `r * c < 1`,
`E[exp(r (A_∞ - A_{τ-})) | 𝓕_τ] ≤ (1 - r c)⁻¹`. -/
theorem johnNirenberg_potential_adapted {A : ℝ≥0 → Ω → ℝ} {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hrc : r * c < 1) (hA : IsBMOPotential A (ENNReal.ofReal c) 𝓕 P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    condLExp hτ.measurableSpace P
        (fun ω ↦ ennrealExp (ENNReal.ofReal r * (increasingLimit A ω - leftValue A τ ω)))
      ≤ᵐ[P] fun _ ↦ ENNReal.ofReal ((1 - r * c)⁻¹) :=
  sorry

/-- Exponential tail form of the John–Nirenberg inequality for bounded potentials. -/
theorem johnNirenberg_potential_tail {A : ℝ≥0 → Ω → ℝ} {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hA : IsBMOPotential A (ENNReal.ofReal c) 𝓕 P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    condLExp hτ.measurableSpace P
        ({ω | ENNReal.ofReal t ≤ increasingLimit A ω - leftValue A τ ω}.indicator 1)
      ≤ᵐ[P] fun _ ↦ ENNReal.ofReal (2 * Real.exp (-t / (2 * c))) :=
  sorry

/-- **Continuous-time John–Nirenberg inequality for bounded potentials**, predictable form: if `A`
is predictable with integrable limit and `Z_t ≤ c`, then `E[exp(r A_∞)] ≤ (1 - r c)⁻¹` for
`0 ≤ r`, `r c < 1`. -/
theorem johnNirenberg_potential_predictable {A : ℝ≥0 → Ω → ℝ} {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hrc : r * c < 1) (hA_pred : IsStronglyPredictable 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_zero : ∀ ω, A 0 ω = 0)
    (hA_int : ∫⁻ ω, increasingLimit A ω ∂P < ∞)
    (hZ : ∀ t, ∀ᵐ ω ∂P, potentialOfIncreasing A 𝓕 P t ω ≤ c) :
    ∫⁻ ω, ennrealExp (ENNReal.ofReal r * increasingLimit A ω) ∂P
      ≤ ENNReal.ofReal ((1 - r * c)⁻¹) :=
  sorry

end GarsiaNeveuAndPotentialJN

/-! ## Layer 2: Compensator inequalities, Davis decomposition, and BDG inequalities -/

/-! ### §2.1 Dual and compensator inequalities (Burkholder–Lenglart and Meyer–Yor) -/

section CompensatorInequalities

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The running supremum `X^*_t = sup_{s ≤ t} |X_s|` in `ℝ≥0∞`. -/
def runningSup (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ⨆ s ≤ t, ‖X s ω‖ₑ

/-- The terminal maximal function `X^*_∞ = sup_{t ≥ 0} |X_t|` in `ℝ≥0∞`. -/
def supInf (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, ‖X t ω‖ₑ

/-- The running jump supremum `(ΔX)^*_t = sup_{s ≤ t} |ΔX_s|` in `ℝ≥0∞`. -/
def jumpSup (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ⨆ s ≤ t, ‖Δ (X · ω) s‖ₑ

/-- The terminal jump supremum `(ΔX)^*_∞ = sup_{t ≥ 0} |ΔX_t|` in `ℝ≥0∞`. -/
def jumpSupInf (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, ‖Δ (X · ω) t‖ₑ

/-- For any process `X` and `t : ℝ≥0`, `X^*_t = (X^t)^*_∞` and `sup_s X^*_s = X^*_∞`. -/
theorem runningSup_eq_supInf_stoppedProcess (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    runningSup X t ω = supInf (stoppedProcess X (fun _ ↦ (t : WithTop ℝ≥0))) ω ∧
      (⨆ s : ℝ≥0, runningSup X s ω) = supInf X ω :=
  sorry

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- **Dual Doob / Meyer–Yor upper `Lᵖ` compensator inequality** (Dellacherie–Meyer VI.103):
for `1 ≤ p < ∞`, `E[(Aᵖ_∞)ᵖ] ≤ pᵖ E[A_∞ᵖ]`. -/
theorem lintegral_rpow_compensator_le {A : ℝ≥0 → Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hA_ad : StronglyAdapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_zero : ∀ ω, A 0 ω = 0)
    (hA_loc : HasLocallyIntegrableVariation A 𝓕 P) :
    ∫⁻ ω, (increasingLimit (compensator A 𝓕 P) ω) ^ p ∂P
      ≤ ENNReal.ofReal (p ^ p) * ∫⁻ ω, (increasingLimit A ω) ^ p ∂P :=
  sorry

/-- **Reverse `Lᵖ` compensator inequality with jump correction** for `1 ≤ p < ∞`:
`E[A_∞ᵖ] ≤ (2p)ᵖ (E[(Aᵖ_∞)ᵖ] + E[((ΔA)^*_∞)ᵖ])`. -/
theorem lintegral_rpow_le_compensator_add_jumpSupInf {A : ℝ≥0 → Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hA_ad : StronglyAdapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_zero : ∀ ω, A 0 ω = 0)
    (hA_loc : HasLocallyIntegrableVariation A 𝓕 P) :
    ∫⁻ ω, (increasingLimit A ω) ^ p ∂P ≤
      ENNReal.ofReal ((2 * p) ^ p) *
        (∫⁻ ω, (increasingLimit (compensator A 𝓕 P) ω) ^ p ∂P
          + ∫⁻ ω, (jumpSupInf A ω) ^ p ∂P) :=
  sorry

/-- **Concave Burkholder–Lenglart–Pratelli `Lʳ` inequality** for `0 < r ≤ 1`:
`E[A_∞ʳ] ≤ (2 - r) E[(Aᵖ_∞)ʳ]`. -/
theorem lintegral_rpow_le_compensator_of_le_one {A : ℝ≥0 → Ω → ℝ} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hA_ad : StronglyAdapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_zero : ∀ ω, A 0 ω = 0)
    (hA_loc : HasLocallyIntegrableVariation A 𝓕 P) :
    ∫⁻ ω, (increasingLimit A ω) ^ r ∂P ≤
      ENNReal.ofReal (2 - r) * ∫⁻ ω, (increasingLimit (compensator A 𝓕 P) ω) ^ r ∂P :=
  sorry

/-- **Predictable-jump-corrected upper bound on `Aᵖ_∞` for `0 < r ≤ 1`**
(Lenglart–Lépingle–Pratelli): if `ΔA_t ≤ D_t` a.s. for a predictable process `D`, then
`E[(Aᵖ_∞)ʳ] ≤ C_r (E[A_∞ʳ] + E[(D^*_∞)ʳ])`. -/
theorem lintegral_compensator_rpow_le_add_predictableJump {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (A D : ℝ≥0 → Ω → ℝ),
      StronglyAdapted 𝓕 A → (∀ ω, Monotone (A · ω)) → (∀ ω, IsRightContinuous (A · ω)) →
      (∀ ω, A 0 ω = 0) → HasLocallyIntegrableVariation A 𝓕 P →
      IsStronglyPredictable 𝓕 D → (∀ᵐ ω ∂P, ∀ t : ℝ≥0, Δ (A · ω) t ≤ D t ω) →
      ∫⁻ ω, (increasingLimit (compensator A 𝓕 P) ω) ^ r ∂P ≤
        C * (∫⁻ ω, (increasingLimit A ω) ^ r ∂P + ∫⁻ ω, (supInf D ω) ^ r ∂P) :=
  sorry

/-- **BMO stability of compensators**: if `IsBMOPotential A C 𝓕 P` with `C ≠ ∞`, then `A` admits a
monotone predictable compensator `B` satisfying `IsBMOPotential B (2 * C) 𝓕 P`. -/
theorem isBMOPotential_compensator_of_isBMOPotential {A : ℝ≥0 → Ω → ℝ} {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hA : IsBMOPotential A C 𝓕 P) :
    ∃ B : ℝ≥0 → Ω → ℝ, IsPredictableCompensator A B 𝓕 P ∧ IsBMOPotential B (2 * C) 𝓕 P :=
  sorry

/-- **Reverse BMO potential bound from compensator and `L^∞` jump norm**: if `B` is a monotone
predictable compensator of `A` with `IsBMOPotential B C 𝓕 P`, then
`IsBMOPotential A (C + ‖(ΔA)^*_∞‖_{L^∞}) 𝓕 P`. -/
theorem isBMOPotential_of_compensator {A B : ℝ≥0 → Ω → ℝ} {C : ℝ≥0∞}
    (hA_ad : StronglyAdapted 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA_zero : ∀ ω, A 0 ω = 0)
    (hA_loc : HasLocallyIntegrableVariation A 𝓕 P)
    (hB : IsPredictableCompensator A B 𝓕 P) (hB_bmo : IsBMOPotential B C 𝓕 P) :
    IsBMOPotential A (C + eLpNorm (jumpSupInf A) ⊤ P) 𝓕 P :=
  sorry

/-- **Signed finite-variation compensator `Lᵖ` bound**: for `1 ≤ p < ∞`,
`E[Var(Aᵖ)_∞ᵖ] ≤ pᵖ E[Var(A)_∞ᵖ]`. -/
theorem lintegral_rpow_variationProcess_compensator_le {A : ℝ≥0 → Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hA_ad : StronglyAdapted 𝓕 A) (hA_fv : HasFiniteVariation A) (hA_zero : ∀ ω, A 0 ω = 0)
    (hA_loc : HasLocallyIntegrableVariation A 𝓕 P) :
    ∫⁻ ω, (eVariationOn (compensator A 𝓕 P · ω) Set.univ) ^ p ∂P
      ≤ ENNReal.ofReal (p ^ p) * ∫⁻ ω, (eVariationOn (A · ω) Set.univ) ^ p ∂P :=
  sorry

end CompensatorInequalities

/-! ### §2.2 Continuous-time Davis decomposition and L¹ equivalence -/

section DavisDecomposition

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The total quadratic variation `[X]^{tot}_t = X_0² + [X]_t`, incorporating the initial mass
`X_0²` at `t = 0`. -/
def totalQuadVariation (X : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  X 0 ω ^ 2 + semimartQuadVariation X 𝓕 P t ω

/-- The terminal total quadratic variation `[X]^{tot}_∞ = sup_{t ≥ 0} (X_0² + [X]_t)` in `ℝ≥0∞`. -/
def quadVariationInf (X : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (ω : Ω) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, ENNReal.ofReal (totalQuadVariation X 𝓕 P t ω)

open scoped Classical in
/-- The large-jump process `J_t = ∑_{s ≤ t} ΔM_s 1_{|ΔM_s| > 2 (ΔM)^*_{s-}}` of the continuous-time
Davis decomposition. -/
def davisJumpProcess (M : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑' s : Set.Iic t,
    if 2 * (⨆ (u : ℝ≥0) (_ : u < (s : ℝ≥0)), ‖Δ (M · ω) u‖ₑ) < ‖Δ (M · ω) (s : ℝ≥0)‖ₑ
    then Δ (M · ω) (s : ℝ≥0) else 0

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- For an adapted càdlàg process `M`, `davisJumpProcess M` is adapted, has finite variation,
vanishes at `0`, and satisfies `Var_{[0,t]}(J) ≤ 2 (ΔM)^*_t`. -/
theorem davisJumpProcess_hasFiniteVariation_and_var_le {M : ℝ≥0 → Ω → ℝ}
    (hM_ad : StronglyAdapted 𝓕 M) (hM_cadlag : ∀ ω, IsCadlag (M · ω)) :
    StronglyAdapted 𝓕 (davisJumpProcess M) ∧
      HasFiniteVariation (davisJumpProcess M) ∧
      (∀ ω, davisJumpProcess M 0 ω = 0) ∧
      ∀ t ω, eVariationOn (davisJumpProcess M · ω) (Set.Iic t) ≤ 2 * jumpSup M t ω :=
  sorry

/-- **Continuous-time Davis decomposition** (Dellacherie–Meyer VII.90): every adapted càdlàg local
martingale `M` with `M 0 = 0` decomposes as `M = N + B` where `N ∈ ℳ²_loc` has predictable jump
bound `|ΔN_t| ≤ 4 (ΔM)^*_{t-}` and `B` is a local martingale of locally integrable variation
(upgrading to integrable variation whenever `E[(ΔM)^*_∞] < ∞`) satisfying
`‖Var(B)_∞‖_{Lᵖ} ≤ 2 (p + 1) ‖(ΔM)^*_∞‖_{Lᵖ}` for every `1 ≤ p < ∞`. -/
theorem exists_davis_decomposition {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hM_zero : ∀ ω, M 0 ω = 0) :
    ∃ N B : ℝ≥0 → Ω → ℝ, M = N + B ∧
      IsLocallySquareIntegrable N 𝓕 P ∧ StronglyAdapted 𝓕 N ∧ (∀ ω, IsCadlag (N · ω)) ∧
      (∀ ω, N 0 ω = 0) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ‖Δ (N · ω) t‖ₑ ≤ 4 * ⨆ (u : ℝ≥0) (_ : u < t), ‖Δ (M · ω) u‖ₑ) ∧
      IsLocalMartingale B 𝓕 P ∧ StronglyAdapted 𝓕 B ∧ HasFiniteVariation B ∧
      HasLocallyIntegrableVariation B 𝓕 P ∧ (∀ ω, B 0 ω = 0) ∧
      (∫⁻ ω, jumpSupInf M ω ∂P < ∞ → HasIntegrableVariation B P) ∧
      ∀ p : ℝ, 1 ≤ p → ∫⁻ ω, (eVariationOn (B · ω) Set.univ) ^ p ∂P
        ≤ ENNReal.ofReal ((2 * (p + 1)) ^ p) * ∫⁻ ω, (jumpSupInf M ω) ^ p ∂P :=
  sorry

/-- **Davis's `L¹` upper inequality** (Dellacherie–Meyer VII.91):
`E[M^*_∞] ≤ C₁ E[([M]^{tot}_∞)^{1/2}]`. -/
theorem davis_inequality_upper :
    ∃ C₁ : ℝ≥0∞, C₁ ≠ ∞ ∧ ∀ M : ℝ≥0 → Ω → ℝ,
      IsLocalMartingale M 𝓕 P → StronglyAdapted 𝓕 M → (∀ ω, IsCadlag (M · ω)) →
      ∫⁻ ω, supInf M ω ∂P ≤ C₁ * ∫⁻ ω, (quadVariationInf M 𝓕 P ω) ^ (1 / 2 : ℝ) ∂P :=
  sorry

/-- **Davis's `L¹` lower inequality** (Dellacherie–Meyer VII.91):
`c₁ E[([M]^{tot}_∞)^{1/2}] ≤ E[M^*_∞]`. -/
theorem davis_inequality_lower :
    ∃ c₁ : ℝ≥0∞, 0 < c₁ ∧ ∀ M : ℝ≥0 → Ω → ℝ,
      IsLocalMartingale M 𝓕 P → StronglyAdapted 𝓕 M → (∀ ω, IsCadlag (M · ω)) →
      c₁ * ∫⁻ ω, (quadVariationInf M 𝓕 P ω) ^ (1 / 2 : ℝ) ∂P ≤ ∫⁻ ω, supInf M ω ∂P :=
  sorry

/-- A càdlàg local martingale with integrable `[M]^{tot}_∞^{1/2}` is a uniformly integrable
martingale of class D. -/
theorem isClassD_and_uniformIntegrable_of_lintegral_quadVariationInf_lt_top {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω))
    (hH1 : ∫⁻ ω, (quadVariationInf M 𝓕 P ω) ^ (1 / 2 : ℝ) ∂P < ∞) :
    Martingale M 𝓕 P ∧ UniformIntegrable M 1 P ∧ TauCeti.IsClassD M 𝓕 P :=
  sorry

end DavisDecomposition

/-! ### §2.3 Full Burkholder–Davis–Gundy inequalities (1 ≤ p < ∞) and predictable brackets -/

section BDG

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The terminal predictable quadratic variation `⟨M⟩_∞ = sup_{t ≥ 0} ⟨M⟩_t` in `ℝ≥0∞`. -/
def predQuadVariationInf (M : ℝ≥0 → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P]
    (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous] [𝓕.IsComplete P] (ω : Ω) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, ENNReal.ofReal (predQuadVariation M P 𝓕 t ω)

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- **Burkholder–Davis–Gundy upper inequality** for càdlàg local martingales with jumps
(Dellacherie–Meyer VII.92): for `1 ≤ p < ∞`, `E[(M^*_∞)ᵖ] ≤ C_p E[([M]^{tot}_∞)^{p/2}]`. -/
theorem bdg_upper {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ M : ℝ≥0 → Ω → ℝ,
      IsLocalMartingale M 𝓕 P → StronglyAdapted 𝓕 M → (∀ ω, IsCadlag (M · ω)) →
      ∫⁻ ω, (supInf M ω) ^ p ∂P ≤ C * ∫⁻ ω, (quadVariationInf M 𝓕 P ω) ^ (p / 2) ∂P :=
  sorry

/-- **Burkholder–Davis–Gundy lower inequality** for càdlàg local martingales with jumps
(Dellacherie–Meyer VII.92): for `1 ≤ p < ∞`, `c_p E[([M]^{tot}_∞)^{p/2}] ≤ E[(M^*_∞)ᵖ]`. -/
theorem bdg_lower {p : ℝ} (hp : 1 ≤ p) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ M : ℝ≥0 → Ω → ℝ,
      IsLocalMartingale M 𝓕 P → StronglyAdapted 𝓕 M → (∀ ω, IsCadlag (M · ω)) →
      c * ∫⁻ ω, (quadVariationInf M 𝓕 P ω) ^ (p / 2) ∂P ≤ ∫⁻ ω, (supInf M ω) ^ p ∂P :=
  sorry

/-- Stopped form of the BDG inequalities at any stopping time `τ`. -/
theorem bdg_stopped {p : ℝ} (hp : 1 ≤ p) :
    ∃ c C : ℝ≥0∞, 0 < c ∧ C ≠ ∞ ∧ ∀ (M : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0),
      IsLocalMartingale M 𝓕 P → StronglyAdapted 𝓕 M → (∀ ω, IsCadlag (M · ω)) →
      IsStoppingTime 𝓕 τ →
      c * ∫⁻ ω, (quadVariationInf (stoppedProcess M τ) 𝓕 P ω) ^ (p / 2) ∂P
        ≤ ∫⁻ ω, (supInf (stoppedProcess M τ) ω) ^ p ∂P ∧
      ∫⁻ ω, (supInf (stoppedProcess M τ) ω) ^ p ∂P
        ≤ C * ∫⁻ ω, (quadVariationInf (stoppedProcess M τ) 𝓕 P ω) ^ (p / 2) ∂P :=
  sorry

/-- **Predictable bracket upper inequality for `1 ≤ p ≤ 2`**:
`E[(M^*_∞)ᵖ] ≤ C_p E[⟨M⟩_∞^{p/2}]` with no jump correction. -/
theorem bdg_predQuadVariation_upper_of_le_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ M : ℝ≥0 → Ω → ℝ,
      IsLocallySquareIntegrable M 𝓕 P → StronglyAdapted 𝓕 M → (∀ ω, IsCadlag (M · ω)) →
      (∀ ω, M 0 ω = 0) →
      ∫⁻ ω, (supInf M ω) ^ p ∂P ≤ C * ∫⁻ ω, (predQuadVariationInf M P 𝓕 ω) ^ (p / 2) ∂P :=
  sorry

/-- **Predictable bracket lower inequality for `1 ≤ p ≤ 2` with predictable jump majorant**
(Lenglart–Lépingle–Pratelli): if `|ΔM_t| ≤ W_t` a.s. for a predictable `W`, then
`E[⟨M⟩_∞^{p/2}] ≤ C_p (E[(M^*_∞)ᵖ] + E[(W^*_∞)ᵖ])`. -/
theorem bdg_predQuadVariation_lower_of_le_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (M W : ℝ≥0 → Ω → ℝ),
      IsLocallySquareIntegrable M 𝓕 P → StronglyAdapted 𝓕 M → (∀ ω, IsCadlag (M · ω)) →
      (∀ ω, M 0 ω = 0) → IsStronglyPredictable 𝓕 W →
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, |Δ (M · ω) t| ≤ W t ω) →
      ∫⁻ ω, (predQuadVariationInf M P 𝓕 ω) ^ (p / 2) ∂P ≤
        C * (∫⁻ ω, (supInf M ω) ^ p ∂P + ∫⁻ ω, (supInf W ω) ^ p ∂P) :=
  sorry

/-- **Burkholder–Novikov–Rosenthal predictable-bracket equivalence for `2 ≤ p < ∞`**:
`E[(M^*_∞)ᵖ]` is equivalent to `E[⟨M⟩_∞^{p/2}] + E[((ΔM)^*_∞)ᵖ]` (in particular
`c_p E[⟨M⟩_∞^{p/2}] ≤ E[(M^*_∞)ᵖ]` holds without jump correction). -/
theorem bdg_predQuadVariation_equiv_of_two_le {p : ℝ} (hp : 2 ≤ p) :
    ∃ c C : ℝ≥0∞, 0 < c ∧ C ≠ ∞ ∧ ∀ M : ℝ≥0 → Ω → ℝ,
      IsLocallySquareIntegrable M 𝓕 P → StronglyAdapted 𝓕 M → (∀ ω, IsCadlag (M · ω)) →
      (∀ ω, M 0 ω = 0) →
      c * (∫⁻ ω, (predQuadVariationInf M P 𝓕 ω) ^ (p / 2) ∂P + ∫⁻ ω, (jumpSupInf M ω) ^ p ∂P)
        ≤ ∫⁻ ω, (supInf M ω) ^ p ∂P ∧
      ∫⁻ ω, (supInf M ω) ^ p ∂P ≤
        C * (∫⁻ ω, (predQuadVariationInf M P 𝓕 ω) ^ (p / 2) ∂P + ∫⁻ ω, (jumpSupInf M ω) ^ p ∂P) :=
  sorry

end BDG

/-! ## Layer 3: Martingale spaces Hᵖ, BMO, and Fefferman duality -/

/-! ### §3.1 Martingale Hardy spaces Hᵖ (1 ≤ p < ∞) -/

section MartingaleHp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The extended `Hᵖ` martingale norm `‖M‖_{Hᵖ} = (E[([M]^{tot}_∞)^{p/2}])^{1/p}` in `ℝ≥0∞`. -/
def martingaleHpENorm (p : ℝ) (M : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) : ℝ≥0∞ :=
  (∫⁻ ω, (quadVariationInf M 𝓕 P ω) ^ (p / 2) ∂P) ^ (1 / p)

/-- Predicate for a càdlàg local martingale to belong to `Hᵖ`. -/
structure IsMartingaleHp (p : ℝ) (M : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    Prop where
  isLocalMartingale : IsLocalMartingale M 𝓕 P
  stronglyAdapted : StronglyAdapted 𝓕 M
  isCadlag : ∀ ω, IsCadlag (M · ω)
  enorm_lt_top : martingaleHpENorm p M 𝓕 P < ∞

/-- A process indistinguishable from a martingale in `Hᵖ`. -/
def IsAEMartingaleHp (p : ℝ) (M : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) : Prop :=
  ∃ Y : ℝ≥0 → Ω → ℝ, IsMartingaleHp p Y 𝓕 P ∧ M ≡ᵐ[P] Y

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

theorem isAEMartingaleHp_aeStronglyAdapted {p : ℝ} {M : ℝ≥0 → Ω → ℝ}
    (hM : IsAEMartingaleHp p M 𝓕 P) : AEStronglyAdapted M 𝓕 P :=
  sorry

theorem isAEMartingaleHp_zero {p : ℝ} (hp : 1 ≤ p) :
    IsAEMartingaleHp p (0 : Ω →ₚ[P, 𝓕] ℝ) 𝓕 P :=
  sorry

theorem isAEMartingaleHp_add {p : ℝ} (hp : 1 ≤ p) {M N : Ω →ₚ[P, 𝓕] ℝ}
    (hM : IsAEMartingaleHp p M 𝓕 P) (hN : IsAEMartingaleHp p N 𝓕 P) :
    IsAEMartingaleHp p (M + N) 𝓕 P :=
  sorry

theorem isAEMartingaleHp_smul {p : ℝ} (hp : 1 ≤ p) (c : ℝ) {M : Ω →ₚ[P, 𝓕] ℝ}
    (hM : IsAEMartingaleHp p M 𝓕 P) :
    IsAEMartingaleHp p (c • M) 𝓕 P :=
  sorry

/-- The `Hᵖ` martingales as a real submodule of `Ω →ₚ[P, 𝓕] ℝ`. -/
def martingaleHpSubmodule (p : ℝ) (hp : 1 ≤ p) (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous] [𝓕.IsComplete P] :
    Submodule ℝ (Ω →ₚ[P, 𝓕] ℝ) where
  carrier := {M | IsAEMartingaleHp p M 𝓕 P}
  zero_mem' := isAEMartingaleHp_zero hp
  add_mem' := isAEMartingaleHp_add hp
  smul_mem' := isAEMartingaleHp_smul hp

/-- The continuous-time **martingale Hardy space `Hᵖ`** (`1 ≤ p < ∞`) modulo
indistinguishability. -/
def MartingaleHp (p : ℝ) (hp : 1 ≤ p) (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous] [𝓕.IsComplete P] : Type _ :=
  martingaleHpSubmodule p hp P 𝓕

instance instAddCommGroupMartingaleHp {p : ℝ} {hp : 1 ≤ p} :
    AddCommGroup (MartingaleHp p hp P 𝓕) :=
  AddSubgroupClass.toAddCommGroup (martingaleHpSubmodule p hp P 𝓕)

instance instModuleMartingaleHp {p : ℝ} {hp : 1 ≤ p} :
    Module ℝ (MartingaleHp p hp P 𝓕) :=
  Submodule.module (martingaleHpSubmodule p hp P 𝓕)

/-- A càdlàg representative of an element of `Hᵖ`. -/
@[coe]
def MartingaleHp.out {p : ℝ} {hp : 1 ≤ p} (M : MartingaleHp p hp P 𝓕) : ℝ≥0 → Ω → ℝ :=
  M.property.choose

instance instCoeFunMartingaleHp {p : ℝ} {hp : 1 ≤ p} :
    CoeFun (MartingaleHp p hp P 𝓕) (fun _ ↦ ℝ≥0 → Ω → ℝ) :=
  ⟨MartingaleHp.out⟩

theorem isAEMartingaleHp_mk_coe {p : ℝ} {M : ℝ≥0 → Ω → ℝ} (hM : IsAEMartingaleHp p M 𝓕 P) :
    IsAEMartingaleHp p (AEEqProcess.mk M (isAEMartingaleHp_aeStronglyAdapted hM)) 𝓕 P :=
  sorry

/-- The class in `Hᵖ` of a process satisfying `IsAEMartingaleHp`. -/
def MartingaleHp.mk {p : ℝ} {hp : 1 ≤ p} (M : ℝ≥0 → Ω → ℝ) (hM : IsAEMartingaleHp p M 𝓕 P) :
    MartingaleHp p hp P 𝓕 :=
  ⟨AEEqProcess.mk M (isAEMartingaleHp_aeStronglyAdapted hM), isAEMartingaleHp_mk_coe hM⟩

instance instNormMartingaleHp {p : ℝ} {hp : 1 ≤ p} : Norm (MartingaleHp p hp P 𝓕) :=
  ⟨fun M ↦ (martingaleHpENorm p M 𝓕 P).toReal⟩

theorem martingaleHp_normedSpaceCore {p : ℝ} (hp : 1 ≤ p) :
    NormedSpace.Core ℝ (MartingaleHp p hp P 𝓕) :=
  sorry

instance instNormedAddCommGroupMartingaleHp {p : ℝ} {hp : 1 ≤ p} :
    NormedAddCommGroup (MartingaleHp p hp P 𝓕) :=
  NormedAddCommGroup.ofCore (martingaleHp_normedSpaceCore hp)

instance instNormedSpaceMartingaleHp {p : ℝ} {hp : 1 ≤ p} :
    NormedSpace ℝ (MartingaleHp p hp P 𝓕) :=
  NormedSpace.ofCore (martingaleHp_normedSpaceCore hp)

/-- **`Hᵖ` is a Banach space** for every `1 ≤ p < ∞` (Dellacherie–Meyer VII.75). -/
theorem completeSpace_martingaleHp {p : ℝ} (hp : 1 ≤ p) :
    CompleteSpace (MartingaleHp p hp P 𝓕) :=
  sorry

instance instCompleteSpaceMartingaleHp {p : ℝ} {hp : 1 ≤ p} :
    CompleteSpace (MartingaleHp p hp P 𝓕) :=
  completeSpace_martingaleHp hp

/-- For `IsMartingaleHp p M 𝓕 P`, the norm of its class in `Hᵖ` equals
`(martingaleHpENorm p M 𝓕 P).toReal`. -/
theorem MartingaleHp.norm_mk {p : ℝ} {hp : 1 ≤ p} {M : ℝ≥0 → Ω → ℝ}
    (hM : IsMartingaleHp p M 𝓕 P) :
    ‖MartingaleHp.mk (hp := hp) M ⟨M, hM, .of_forall fun _ _ ↦ rfl⟩‖
      = (martingaleHpENorm p M 𝓕 P).toReal :=
  sorry

/-- Equivalence of the `Hᵖ` norm with `‖M^*_∞‖_{Lᵖ}` for all `1 ≤ p < ∞`. -/
theorem martingaleHp_norm_equiv_supInf {p : ℝ} (hp : 1 ≤ p) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ M : MartingaleHp p hp P 𝓕,
      c * (eLpNorm (supInf M) (ENNReal.ofReal p) P).toReal ≤ ‖M‖ ∧
      ‖M‖ ≤ C * (eLpNorm (supInf M) (ENNReal.ofReal p) P).toReal :=
  sorry

/-- For `1 < p < ∞`, the `Hᵖ` norm is equivalent to the terminal `Lᵖ` norm `‖M_∞‖_{Lᵖ}`. -/
theorem martingaleHp_norm_equiv_limitProcess {p : ℝ} (hp : 1 < p) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ M : MartingaleHp p hp.le P 𝓕,
      c * (eLpNorm (𝓕.limitProcess M P) (ENNReal.ofReal p) P).toReal ≤ ‖M‖ ∧
      ‖M‖ ≤ C * (eLpNorm (𝓕.limitProcess M P) (ENNReal.ofReal p) P).toReal :=
  sorry

/-- Exact isometric identification of `H²` with `SemimartingaleIntegration.SquareIntegrable`. -/
theorem exists_linearIsometryEquiv_martingaleHpTwo_squareIntegrable :
    ∃ e : MartingaleHp 2 (by norm_num) P 𝓕 ≃ₗᵢ[ℝ] SquareIntegrable ℝ P 𝓕,
      ∀ M : MartingaleHp 2 (by norm_num) P 𝓕, (e M : ℝ≥0 → Ω → ℝ) ≡ᵐ[P] M :=
  sorry

/-- Stopping contracts the `Hᵖ` norm: `‖M^τ‖_{Hᵖ} ≤ ‖M‖_{Hᵖ}`. -/
theorem martingaleHpENorm_stoppedProcess_le {p : ℝ} (hp : 1 ≤ p) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsMartingaleHp p M 𝓕 P) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    martingaleHpENorm p (stoppedProcess M τ) 𝓕 P ≤ martingaleHpENorm p M 𝓕 P :=
  sorry

/-- **Density of a.s. uniformly bounded martingales** in `Hᵖ` for every `1 ≤ p < ∞`
(Dellacherie–Meyer VII.75, VII.84). -/
theorem dense_bounded_martingaleHp {p : ℝ} (hp : 1 ≤ p) :
    Dense {M : MartingaleHp p hp P 𝓕 | ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |M t ω| ≤ C} :=
  sorry

/-- **Density of `ℳ²`** in `H¹`. -/
theorem dense_squareIntegrable_martingaleH1 :
    Dense {M : MartingaleHp 1 le_rfl P 𝓕 | IsSquareIntegrable M 𝓕 P} :=
  sorry

end MartingaleHp

/-! ### §3.2 BMO martingales, jump bounds, and John–Nirenberg inequality -/

section MartingaleBMO

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

open scoped Classical in
/-- Left limit at a random time `τ` with the convention `M_{0-} = 0` on `{τ = 0}` and `M_{∞-} = M_∞`
on `{τ = ⊤}`. -/
def leftValueAtZero (M : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (ω : Ω) : ℝ :=
  if h : τ ω = ⊤ then 𝓕.limitProcess M P ω
  else if (τ ω).untop h = 0 then 0
  else leftLimProcess M ((τ ω).untop h) ω

/-- The extended `BMO_p` norm (`1 ≤ p < ∞`) of a martingale `M`: the smallest `c ∈ ℝ≥0∞` such that
`E[|M_∞ - M_{τ-}|ᵖ | 𝓕_τ] ≤ cᵖ` a.s. for every stopping time `τ` (with `M_{0-} = 0`). -/
def bmoENorm (p : ℝ) (M : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) : ℝ≥0∞ :=
  ⨅ (c : ℝ≥0∞) (_ : ∀ τ : Ω → WithTop ℝ≥0, (hτ : IsStoppingTime 𝓕 τ) →
    condLExp hτ.measurableSpace P
        (fun ω ↦ ‖𝓕.limitProcess M P ω - leftValueAtZero M τ 𝓕 P ω‖ₑ ^ p)
      ≤ᵐ[P] fun _ ↦ c ^ p), c

/-- Predicate for a càdlàg uniformly integrable martingale to belong to `BMO_p`. -/
structure IsBMOMartingale (p : ℝ) (M : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    Prop where
  martingale : Martingale M 𝓕 P
  uniformIntegrable : UniformIntegrable M 1 P
  isCadlag : ∀ ω, IsCadlag (M · ω)
  bmoENorm_lt_top : bmoENorm p M 𝓕 P < ∞

/-- A process indistinguishable from a `BMO₂` martingale. -/
def IsAEBMOMartingale (M : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) : Prop :=
  ∃ Y : ℝ≥0 → Ω → ℝ, IsBMOMartingale 2 Y 𝓕 P ∧ M ≡ᵐ[P] Y

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

theorem isAEBMOMartingale_aeStronglyAdapted {M : ℝ≥0 → Ω → ℝ}
    (hM : IsAEBMOMartingale M 𝓕 P) : AEStronglyAdapted M 𝓕 P :=
  sorry

theorem isAEBMOMartingale_zero :
    IsAEBMOMartingale (0 : Ω →ₚ[P, 𝓕] ℝ) 𝓕 P :=
  sorry

theorem isAEBMOMartingale_add {M N : Ω →ₚ[P, 𝓕] ℝ}
    (hM : IsAEBMOMartingale M 𝓕 P) (hN : IsAEBMOMartingale N 𝓕 P) :
    IsAEBMOMartingale (M + N) 𝓕 P :=
  sorry

theorem isAEBMOMartingale_smul (c : ℝ) {M : Ω →ₚ[P, 𝓕] ℝ}
    (hM : IsAEBMOMartingale M 𝓕 P) :
    IsAEBMOMartingale (c • M) 𝓕 P :=
  sorry

variable (P 𝓕) in
/-- `BMO` martingales as a real submodule of `Ω →ₚ[P, 𝓕] ℝ`. -/
def martingaleBMOSubmodule : Submodule ℝ (Ω →ₚ[P, 𝓕] ℝ) where
  carrier := {M | IsAEBMOMartingale M 𝓕 P}
  zero_mem' := isAEBMOMartingale_zero
  add_mem' := isAEBMOMartingale_add
  smul_mem' := isAEBMOMartingale_smul

variable (P 𝓕) in
/-- The space **`BMO`** of continuous-time martingales of bounded mean oscillation, equipped with
the `BMO₂` norm. -/
def MartingaleBMO : Type _ :=
  martingaleBMOSubmodule P 𝓕

instance instAddCommGroupMartingaleBMO : AddCommGroup (MartingaleBMO P 𝓕) :=
  AddSubgroupClass.toAddCommGroup (martingaleBMOSubmodule P 𝓕)

instance instModuleMartingaleBMO : Module ℝ (MartingaleBMO P 𝓕) :=
  Submodule.module (martingaleBMOSubmodule P 𝓕)

/-- A càdlàg representative of an element of `BMO`. -/
@[coe]
def MartingaleBMO.out (M : MartingaleBMO P 𝓕) : ℝ≥0 → Ω → ℝ :=
  M.property.choose

instance instCoeFunMartingaleBMO : CoeFun (MartingaleBMO P 𝓕) (fun _ ↦ ℝ≥0 → Ω → ℝ) :=
  ⟨MartingaleBMO.out⟩

theorem isAEBMOMartingale_mk_coe {M : ℝ≥0 → Ω → ℝ} (hM : IsAEBMOMartingale M 𝓕 P) :
    IsAEBMOMartingale (AEEqProcess.mk M (isAEBMOMartingale_aeStronglyAdapted hM)) 𝓕 P :=
  sorry

/-- The class in `BMO` of a process satisfying `IsAEBMOMartingale`. -/
def MartingaleBMO.mk (M : ℝ≥0 → Ω → ℝ) (hM : IsAEBMOMartingale M 𝓕 P) : MartingaleBMO P 𝓕 :=
  ⟨AEEqProcess.mk M (isAEBMOMartingale_aeStronglyAdapted hM), isAEBMOMartingale_mk_coe hM⟩

instance instNormMartingaleBMO : Norm (MartingaleBMO P 𝓕) :=
  ⟨fun M ↦ (bmoENorm 2 M 𝓕 P).toReal⟩

theorem martingaleBMO_normedSpaceCore : NormedSpace.Core ℝ (MartingaleBMO P 𝓕) :=
  sorry

instance instNormedAddCommGroupMartingaleBMO : NormedAddCommGroup (MartingaleBMO P 𝓕) :=
  NormedAddCommGroup.ofCore martingaleBMO_normedSpaceCore

instance instNormedSpaceMartingaleBMO : NormedSpace ℝ (MartingaleBMO P 𝓕) :=
  NormedSpace.ofCore martingaleBMO_normedSpaceCore

/-- **`BMO` is a Banach space** (Dellacherie–Meyer VII.64–67). -/
theorem completeSpace_martingaleBMO : CompleteSpace (MartingaleBMO P 𝓕) :=
  sorry

instance instCompleteSpaceMartingaleBMO : CompleteSpace (MartingaleBMO P 𝓕) :=
  completeSpace_martingaleBMO

/-- For `IsBMOMartingale 2 M 𝓕 P`, the norm of its class in `BMO` equals
`(bmoENorm 2 M 𝓕 P).toReal`. -/
theorem MartingaleBMO.norm_mk {M : ℝ≥0 → Ω → ℝ} (hM : IsBMOMartingale 2 M 𝓕 P) :
    ‖MartingaleBMO.mk M ⟨M, hM, .of_forall fun _ _ ↦ rfl⟩‖ = (bmoENorm 2 M 𝓕 P).toReal :=
  sorry

/-- **Jump and initial-value bounds for `BMO` martingales** (Dellacherie–Meyer VII.65):
`|ΔM_τ| ≤ ‖M‖_{BMO₁}` a.s. at every stopping time `τ`, simultaneously `|ΔM_t| ≤ ‖M‖_{BMO₁}` for all
`t` a.s., and `|M_0| ≤ ‖M‖_{BMO₁}` a.s. -/
theorem IsBMOMartingale.ae_jumpAt_le {M : ℝ≥0 → Ω → ℝ} (hM : IsBMOMartingale 1 M 𝓕 P) :
    (∀ (τ : Ω → WithTop ℝ≥0), IsStoppingTime 𝓕 τ →
      ∀ᵐ ω ∂P, ‖jumpAt M τ ω‖ₑ ≤ bmoENorm 1 M 𝓕 P) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ‖Δ (M · ω) t‖ₑ ≤ bmoENorm 1 M 𝓕 P) ∧
    (∀ᵐ ω ∂P, ‖M 0 ω‖ₑ ≤ bmoENorm 1 M 𝓕 P) :=
  sorry

/-- **Quadratic-variation characterization of `BMO₂`**:
`E[(M_∞ - M_{τ-})² | 𝓕_τ] = E[[M]^{tot}_∞ - [M]^{tot}_{τ-} | 𝓕_τ]`. -/
theorem bmoENorm_two_sq_eq_quadVariation {M : ℝ≥0 → Ω → ℝ} (hM : IsBMOMartingale 2 M 𝓕 P) :
    bmoENorm 2 M 𝓕 P ^ 2 =
      ⨅ (c : ℝ≥0∞) (_ : ∀ τ : Ω → WithTop ℝ≥0, (hτ : IsStoppingTime 𝓕 τ) →
        condLExp hτ.measurableSpace P
            (fun ω ↦ quadVariationInf M 𝓕 P ω - leftValue (totalQuadVariation M 𝓕 P) τ ω)
          ≤ᵐ[P] fun _ ↦ c), c :=
  sorry

/-- **Quadratic-variation John–Nirenberg inequality for `BMO₂`** (Dellacherie–Meyer VII.66):
for `0 ≤ r` with `r * ‖M‖_{BMO₂}² < 1`,
`E[exp(r ([M]^{tot}_∞ - [M]^{tot}_{τ-})) | 𝓕_τ] ≤ (1 - r ‖M‖_{BMO₂}²)⁻¹`. -/
theorem johnNirenberg_bmo_quadVariation {M : ℝ≥0 → Ω → ℝ} (hM : IsBMOMartingale 2 M 𝓕 P)
    {r : ℝ} (hr : 0 ≤ r) (hrM : r * (bmoENorm 2 M 𝓕 P).toReal ^ 2 < 1)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    condLExp hτ.measurableSpace P
        (fun ω ↦ ennrealExp (ENNReal.ofReal r *
          (quadVariationInf M 𝓕 P ω - leftValue (totalQuadVariation M 𝓕 P) τ ω)))
      ≤ᵐ[P] fun _ ↦ ENNReal.ofReal ((1 - r * (bmoENorm 2 M 𝓕 P).toReal ^ 2)⁻¹) :=
  sorry

/-- **Geometric tail decay (John–Nirenberg)** for `BMO₁` martingales: for every `r > ‖M‖_{BMO₁}`
and `n : ℕ`, `P(sup_{t ≥ τ} |M_t - M_{τ-}| > n r | 𝓕_τ) ≤ (‖M‖_{BMO₁} / r)ⁿ`. -/
theorem johnNirenberg_bmo_tail {M : ℝ≥0 → Ω → ℝ} (hM : IsBMOMartingale 1 M 𝓕 P)
    {r : ℝ} (hr : (bmoENorm 1 M 𝓕 P).toReal < r) (n : ℕ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    condLExp hτ.measurableSpace P
        ({ω | ENNReal.ofReal (n * r) <
          ⨆ (t : ℝ≥0) (_ : τ ω ≤ t), ‖M t ω - leftValueAtZero M τ 𝓕 P ω‖ₑ}.indicator 1)
      ≤ᵐ[P] fun _ ↦ ENNReal.ofReal (((bmoENorm 1 M 𝓕 P).toReal / r) ^ n) :=
  sorry

/-- **Exponential John–Nirenberg inequality for `BMO₁`** (Dellacherie–Meyer VII.66):
for `0 ≤ r` with `r e ‖M‖_{BMO₁} < 1`,
`E[exp(r sup_{t ≥ τ} |M_t - M_{τ-}|) | 𝓕_τ] ≤ e / (1 - r e ‖M‖_{BMO₁})`. -/
theorem johnNirenberg_bmo_exp {M : ℝ≥0 → Ω → ℝ} (hM : IsBMOMartingale 1 M 𝓕 P)
    {r : ℝ} (hr : 0 ≤ r) (hrM : r * Real.exp 1 * (bmoENorm 1 M 𝓕 P).toReal < 1)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    condLExp hτ.measurableSpace P
        (fun ω ↦ ennrealExp (ENNReal.ofReal r *
          ⨆ (t : ℝ≥0) (_ : τ ω ≤ t), ‖M t ω - leftValueAtZero M τ 𝓕 P ω‖ₑ))
      ≤ᵐ[P] fun _ ↦
        ENNReal.ofReal (Real.exp 1 / (1 - r * Real.exp 1 * (bmoENorm 1 M 𝓕 P).toReal)) :=
  sorry

/-- **Equivalence of all `BMO_p` norms** (`1 ≤ p < ∞`, Dellacherie–Meyer VII.66–67). -/
theorem bmoENorm_equiv {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ M : ℝ≥0 → Ω → ℝ,
      Martingale M 𝓕 P → UniformIntegrable M 1 P → (∀ ω, IsCadlag (M · ω)) →
      bmoENorm 1 M 𝓕 P ≤ bmoENorm p M 𝓕 P ∧ bmoENorm p M 𝓕 P ≤ C * bmoENorm 1 M 𝓕 P :=
  sorry

/-- Every `BMO` martingale belongs to `Hᵖ` for every `1 ≤ p < ∞`. -/
theorem IsBMOMartingale.isMartingaleHp {M : ℝ≥0 → Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hM : IsBMOMartingale 2 M 𝓕 P) :
    IsMartingaleHp p M 𝓕 P :=
  sorry

/-- **Exponential oscillation characterization of `BMO`** (Dellacherie–Meyer VI.107, VII.66;
Kazamaki Theorem 2.1). -/
theorem isBMOMartingale_iff_exists_exp_oscillation {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M 𝓕 P) (hUI : UniformIntegrable M 1 P)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) :
    IsBMOMartingale 2 M 𝓕 P ↔
      ∃ (r : ℝ) (K : ℝ≥0∞), 0 < r ∧ K ≠ ∞ ∧
        ∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ),
          condLExp hτ.measurableSpace P
              (fun ω ↦ ennrealExp (ENNReal.ofReal r *
                ⨆ (t : ℝ≥0) (_ : τ ω ≤ t), ‖M t ω - leftValueAtZero M τ 𝓕 P ω‖ₑ))
            ≤ᵐ[P] fun _ ↦ K :=
  sorry

end MartingaleBMO

/-! ### §3.3 Reverse Hölder and stochastic exponential integrability links -/

section ReverseHolderAndExponential

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Interface predicate stating that `Z` is a strictly positive càdlàg stochastic exponential of
`M`: `Z` is a local martingale with `Z 0 = 1`, `Z_t > 0`, `Z_{t-} > 0`, solving
`Z_t = 1 + (Z₋ ● M)_t`. -/
structure IsStochasticExponential (M Z : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) : Prop where
  isLocalMartingale : IsLocalMartingale Z 𝓕 P
  stronglyAdapted : StronglyAdapted 𝓕 Z
  isCadlag : ∀ ω, IsCadlag (Z · ω)
  pos : ∀ t ω, 0 < Z t ω
  leftLim_pos : ∀ t ω, 0 < leftLimProcess Z t ω
  zero_eq_one : ∀ ω, Z 0 ω = 1
  isSemimartIntegrable :
    IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) (leftLimProcess Z) M 𝓕 P
  integral_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Z t ω = 1 + (leftLimProcess Z ●[𝓕, P] M) t ω

open scoped Classical in
/-- Left limit `Z_{τ-}` at a random time `τ`, returning `Z_0` on `{τ = 0}` and `Z_∞` on `{τ = ⊤}`. -/
def stoppedLeftLim' (Z : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (ω : Ω) : ℝ :=
  if h : τ ω = ⊤ then 𝓕.limitProcess Z P ω
  else leftLimProcess Z ((τ ω).untop h) ω

/-- The **reverse Hölder condition `(R_p)`**: `E[(Z_∞ / Z_{τ-})ᵖ | 𝓕_τ] ≤ C` a.s. for every
stopping time `τ` (with `Z_{0-} := Z_0` and `Z_{∞-} := Z_∞`). -/
def SatisfiesReverseHolder (p C : ℝ) (Z : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) : Prop :=
  ∀ τ : Ω → WithTop ℝ≥0, (hτ : IsStoppingTime 𝓕 τ) →
    condLExp hτ.measurableSpace P
        (fun ω ↦ (‖𝓕.limitProcess Z P ω‖ₑ / ‖stoppedLeftLim' Z τ 𝓕 P ω‖ₑ) ^ p)
      ≤ᵐ[P] fun _ ↦ ENNReal.ofReal C

/-- The **Muckenhoupt condition `(A_q)`** (`1 < q`):
`E[(Z_τ / Z_∞)^{1/(q - 1)} | 𝓕_τ] ≤ C` a.s. for every stopping time `τ`. -/
def SatisfiesMuckenhouptAp (q C : ℝ) (Z : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) : Prop :=
  ∀ τ : Ω → WithTop ℝ≥0, (hτ : IsStoppingTime 𝓕 τ) →
    condLExp hτ.measurableSpace P
        (fun ω ↦ (‖Filtration.stoppedValue' Z τ 𝓕 P ω‖ₑ / ‖𝓕.limitProcess Z P ω‖ₑ) ^ (1 / (q - 1)))
      ≤ᵐ[P] fun _ ↦ ENNReal.ofReal C

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- **`BMO` implies uniform integrability, reverse Hölder `(R_p)`, and Muckenhoupt `(A_q)`** for
positive stochastic exponentials (Dellacherie–Meyer VII.68–70; Doléans-Dade–Meyer 1979). -/
theorem isStochasticExponential_uniformIntegrable_and_reverseHolder_of_bmo
    {M Z : ℝ≥0 → Ω → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hM : IsBMOMartingale 2 M 𝓕 P) (hM_zero : ∀ ω, M 0 ω = 0)
    (hM_jump : ∀ t ω, -1 + δ ≤ Δ (M · ω) t)
    (hZ : IsStochasticExponential M Z 𝓕 P) :
    Martingale Z 𝓕 P ∧ UniformIntegrable Z 1 P ∧ (∀ᵐ ω ∂P, 0 < 𝓕.limitProcess Z P ω) ∧
      (∃ p > 1, ∃ C > 0, SatisfiesReverseHolder p C Z 𝓕 P) ∧
      (∃ q > 1, ∃ C > 0, SatisfiesMuckenhouptAp q C Z 𝓕 P) :=
  sorry

/-- **Converse (`(R_p)` plus lower jump ratio implies `BMO`)** (Doléans-Dade–Meyer 1979;
Kazamaki Theorem 3.4): if a strictly positive UI stochastic exponential `Z` of `M` satisfies
`(R_p)` (`p > 1`) and `δ Z_{t-} ≤ Z_t`, then `M ∈ BMO₂`. -/
theorem isBMOMartingale_of_reverseHolder {M Z : ℝ≥0 → Ω → ℝ} {δ p C : ℝ}
    (hδ : 0 < δ) (hp : 1 < p)
    (hM_loc : IsLocalMartingale M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hM_zero : ∀ ω, M 0 ω = 0)
    (hZ : IsStochasticExponential M Z 𝓕 P) (hZ_mart : Martingale Z 𝓕 P)
    (hZ_ui : UniformIntegrable Z 1 P) (hZ_pos_inf : ∀ᵐ ω ∂P, 0 < 𝓕.limitProcess Z P ω)
    (hZ_lower : ∀ t ω, δ * leftLimProcess Z t ω ≤ Z t ω)
    (hRp : SatisfiesReverseHolder p C Z 𝓕 P) :
    IsBMOMartingale 2 M 𝓕 P :=
  sorry

/-- **Converse (`(A_q)` plus bounded jump ratio implies `BMO`)**: if a strictly positive UI
stochastic exponential `Z` of `M` satisfies `(A_q)` and `δ Z_{t-} ≤ Z_t ≤ K Z_{t-}`, then
`M ∈ BMO₂`. -/
theorem isBMOMartingale_of_muckenhouptAp {M Z : ℝ≥0 → Ω → ℝ} {δ K q C : ℝ}
    (hδ : 0 < δ) (hK : 1 ≤ K) (hq : 1 < q)
    (hM_loc : IsLocalMartingale M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hM_zero : ∀ ω, M 0 ω = 0)
    (hZ : IsStochasticExponential M Z 𝓕 P) (hZ_mart : Martingale Z 𝓕 P)
    (hZ_ui : UniformIntegrable Z 1 P) (hZ_pos_inf : ∀ᵐ ω ∂P, 0 < 𝓕.limitProcess Z P ω)
    (hZ_ratio : ∀ t ω, δ * leftLimProcess Z t ω ≤ Z t ω ∧ Z t ω ≤ K * leftLimProcess Z t ω)
    (hAq : SatisfiesMuckenhouptAp q C Z 𝓕 P) :
    IsBMOMartingale 2 M 𝓕 P :=
  sorry

/-- **Gehring self-improvement for martingale reverse Hölder weights** (Doléans-Dade–Meyer 1979):
every strictly positive UI càdlàg martingale satisfying `(R_p)` (`p > 1`) satisfies `(R_q)` for
some `q > p`. -/
theorem gehring_self_improvement {Z : ℝ≥0 → Ω → ℝ} {p C : ℝ} (hp : 1 < p)
    (hZ_mart : Martingale Z 𝓕 P) (hZ_ui : UniformIntegrable Z 1 P)
    (hZ_cadlag : ∀ ω, IsCadlag (Z · ω))
    (hZ_pos : ∀ t ω, 0 < Z t ω ∧ 0 < leftLimProcess Z t ω)
    (hZ_pos_inf : ∀ᵐ ω ∂P, 0 < 𝓕.limitProcess Z P ω)
    (hRp : SatisfiesReverseHolder p C Z 𝓕 P) :
    ∃ q > p, ∃ C' > 0, SatisfiesReverseHolder q C' Z 𝓕 P :=
  sorry

end ReverseHolderAndExponential

/-! ### §3.4 Continuous-time Fefferman inequality and (H¹)* ≃ BMO duality -/

section FeffermanDuality

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The total variation `|M_0 N_0| + ∫_{(0,∞)} |d[M, N]_s|` of the total covariation of `M` and `N`,
in `ℝ≥0∞`. -/
def covariationVarInf (M N : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (ω : Ω) :
    ℝ≥0∞ :=
  ‖M 0 ω * N 0 ω‖ₑ + eVariationOn (semimartCovariation M N 𝓕 P · ω) Set.univ

/-- The **Fefferman bracket pairing** `E[M_0 N_0 + [M, N]_∞]` using `𝓕.limitProcess`. -/
def feffermanPairing (M N : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) : ℝ :=
  ∫ ω, (M 0 ω * N 0 ω + 𝓕.limitProcess (semimartCovariation M N 𝓕 P) P ω) ∂P

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- **Continuous-time Fefferman inequality** (Dellacherie–Meyer VII.82):
`E[|M_0 N_0| + ∫_{(0,∞)} |d[M, N]_s|] ≤ √2 ‖M‖_{H¹} ‖N‖_{BMO₂}`. -/
theorem fefferman_inequality {M N : ℝ≥0 → Ω → ℝ}
    (hM : IsMartingaleHp 1 M 𝓕 P) (hN : IsBMOMartingale 2 N 𝓕 P) :
    ∫⁻ ω, covariationVarInf M N 𝓕 P ω ∂P
      ≤ ENNReal.ofReal (Real.sqrt 2) * martingaleHpENorm 1 M 𝓕 P * bmoENorm 2 N 𝓕 P :=
  sorry

/-- **Weighted continuous-time Fefferman inequality** (Dellacherie–Meyer VII.82): for `M ∈ H¹`,
`N ∈ BMO₂`, and predictable `H`,
`E[|H_0 M_0 N_0| + ∫_{(0, ∞)} |H_s| |d[M, N]_s|] ≤ √2 E[(H_0² M_0² + ∫_{(0, ∞)} H_s² d[M]_s)^{1/2}] ‖N‖_{BMO₂}`. -/
theorem weighted_fefferman_inequality {M N H : ℝ≥0 → Ω → ℝ}
    (hM : IsMartingaleHp 1 M 𝓕 P) (hN : IsBMOMartingale 2 N 𝓕 P)
    (hH : IsStronglyPredictable 𝓕 H) :
    ∫⁻ ω, (‖H 0 ω * M 0 ω * N 0 ω‖ₑ +
        ⨆ t : ℝ≥0, ∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ‖H s ω‖ₑ
          ∂(stieltjesMeasureIic (semimartCovariation M N 𝓕 P · ω) t).variation) ∂P
      ≤ ENNReal.ofReal (Real.sqrt 2)
        * (∫⁻ ω, (‖H 0 ω * M 0 ω‖ₑ ^ 2 +
            ∫⁻ s, ‖H s ω‖ₑ ^ 2
              ∂(stieltjesMeasureOfMono (semimartQuadVariation M 𝓕 P · ω))) ^ (1 / 2 : ℝ) ∂P)
        * bmoENorm 2 N 𝓕 P :=
  sorry

/-- For `M ∈ H¹` and `N ∈ BMO`, `M N - M_0 N_0 - [M, N]` is a local martingale, upgrading to a
uniformly integrable true martingale when `M ∈ ℳ²`. -/
theorem isLocalMartingale_mul_sub_covariation_of_H1_BMO
    (M : MartingaleHp 1 le_rfl P 𝓕) (N : MartingaleBMO P 𝓕) :
    IsLocalMartingale (fun t ω ↦ M t ω * N t ω - M 0 ω * N 0 ω
      - semimartCovariation M N 𝓕 P t ω) 𝓕 P ∧
    (IsSquareIntegrable M 𝓕 P →
      Martingale (fun t ω ↦ M t ω * N t ω - M 0 ω * N 0 ω
        - semimartCovariation M N 𝓕 P t ω) 𝓕 P ∧
      UniformIntegrable (fun t ω ↦ M t ω * N t ω - M 0 ω * N 0 ω
        - semimartCovariation M N 𝓕 P t ω) 1 P) :=
  sorry

/-- On `ℳ² × BMO`, the Fefferman bracket pairing coincides with `E[M_∞ N_∞]`. -/
theorem feffermanPairing_eq_integral_mul_of_isSquareIntegrable
    (M : MartingaleHp 1 le_rfl P 𝓕) (N : MartingaleBMO P 𝓕) (hM : IsSquareIntegrable M 𝓕 P) :
    feffermanPairing M N 𝓕 P = ∫ ω, 𝓕.limitProcess M P ω * 𝓕.limitProcess N P ω ∂P :=
  sorry

theorem feffermanPairing_add_left (N : MartingaleBMO P 𝓕) (M₁ M₂ : MartingaleHp 1 le_rfl P 𝓕) :
    feffermanPairing (M₁ + M₂ : MartingaleHp 1 le_rfl P 𝓕) N 𝓕 P
      = feffermanPairing M₁ N 𝓕 P + feffermanPairing M₂ N 𝓕 P :=
  sorry

theorem feffermanPairing_smul_left (N : MartingaleBMO P 𝓕) (c : ℝ)
    (M : MartingaleHp 1 le_rfl P 𝓕) :
    feffermanPairing (c • M : MartingaleHp 1 le_rfl P 𝓕) N 𝓕 P
      = c * feffermanPairing M N 𝓕 P :=
  sorry

theorem feffermanPairing_add_right (N₁ N₂ : MartingaleBMO P 𝓕) (M : MartingaleHp 1 le_rfl P 𝓕) :
    feffermanPairing M (N₁ + N₂ : MartingaleBMO P 𝓕) 𝓕 P
      = feffermanPairing M N₁ 𝓕 P + feffermanPairing M N₂ 𝓕 P :=
  sorry

theorem feffermanPairing_smul_right (c : ℝ) (N : MartingaleBMO P 𝓕)
    (M : MartingaleHp 1 le_rfl P 𝓕) :
    feffermanPairing M (c • N : MartingaleBMO P 𝓕) 𝓕 P
      = c * feffermanPairing M N 𝓕 P :=
  sorry

theorem norm_feffermanPairing_le (N : MartingaleBMO P 𝓕) (M : MartingaleHp 1 le_rfl P 𝓕) :
    ‖feffermanPairing M N 𝓕 P‖ ≤ (Real.sqrt 2 * ‖N‖) * ‖M‖ :=
  sorry

variable (P 𝓕) in
/-- The continuous linear map `BMO → (H¹)*` induced by the Fefferman pairing, with operator norm
at most `√2`. -/
def feffermanDualCLM :
    MartingaleBMO P 𝓕 →L[ℝ] StrongDual ℝ (MartingaleHp 1 le_rfl P 𝓕) :=
  LinearMap.mkContinuous
    { toFun N := LinearMap.mkContinuous
        { toFun M := feffermanPairing M N 𝓕 P
          map_add' := feffermanPairing_add_left N
          map_smul' := feffermanPairing_smul_left N }
        (Real.sqrt 2 * ‖N‖) (norm_feffermanPairing_le N)
      map_add' N₁ N₂ := by
        ext M
        exact feffermanPairing_add_right N₁ N₂ M
      map_smul' c N := by
        ext M
        exact feffermanPairing_smul_right c N M }
    (Real.sqrt 2) fun N ↦
      LinearMap.mkContinuous_norm_le _ (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg N))
        (norm_feffermanPairing_le N)

/-- Operator norm bound `‖feffermanDualCLM P 𝓕 N‖ ≤ √2 ‖N‖`. -/
theorem norm_feffermanDualCLM_le (N : MartingaleBMO P 𝓕) :
    ‖feffermanDualCLM P 𝓕 N‖ ≤ Real.sqrt 2 * ‖N‖ :=
  sorry

/-- **Lower `BMO₁` bound of the Fefferman dual map** (Dellacherie–Meyer VII.83–89):
`‖N‖_{BMO₁} ≤ 3 ‖feffermanDualCLM P 𝓕 N‖_{(H¹)*}`. -/
theorem bmoENorm_one_le_three_mul_norm_feffermanDualCLM (N : MartingaleBMO P 𝓕) :
    bmoENorm 1 N 𝓕 P ≤ ENNReal.ofReal (3 * ‖feffermanDualCLM P 𝓕 N‖) :=
  sorry

/-- **Fefferman duality, bijectivity** (Dellacherie–Meyer VII.83–89). -/
theorem bijective_feffermanDualCLM : Function.Bijective (feffermanDualCLM P 𝓕) :=
  sorry

theorem continuous_invFun_feffermanDualCLM :
    Continuous (LinearEquiv.ofBijective (feffermanDualCLM P 𝓕).toLinearMap
      bijective_feffermanDualCLM).symm :=
  sorry

variable (P 𝓕) in
/-- **Continuous-time Fefferman duality theorem** `BMO ≃L[ℝ] (H¹)*` for càdlàg martingales with
jumps (Dellacherie–Meyer VII.83–89). -/
def feffermanDualEquiv :
    MartingaleBMO P 𝓕 ≃L[ℝ] StrongDual ℝ (MartingaleHp 1 le_rfl P 𝓕) where
  toLinearEquiv := LinearEquiv.ofBijective (feffermanDualCLM P 𝓕).toLinearMap
    bijective_feffermanDualCLM
  continuous_toFun := (feffermanDualCLM P 𝓕).continuous
  continuous_invFun := continuous_invFun_feffermanDualCLM

@[simp]
theorem feffermanDualEquiv_apply (N : MartingaleBMO P 𝓕) (M : MartingaleHp 1 le_rfl P 𝓕) :
    feffermanDualEquiv P 𝓕 N M = feffermanPairing M N 𝓕 P :=
  rfl

/-- **Reflexive duality `(Hᵖ)* ≃ H^q`** for `1 < p < ∞` and conjugate exponent `q = p / (p - 1)`. -/
theorem martingaleHp_dual_equiv {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : p⁻¹ + q⁻¹ = 1) :
    ∃ e : MartingaleHp q hq.le P 𝓕 ≃L[ℝ] StrongDual ℝ (MartingaleHp p hp.le P 𝓕),
      ∀ (N : MartingaleHp q hq.le P 𝓕) (M : MartingaleHp p hp.le P 𝓕),
        e N M = ∫ ω, 𝓕.limitProcess M P ω * 𝓕.limitProcess N P ω ∂P :=
  sorry

end FeffermanDuality

/-! ## Layer 4: Semimartingale spaces ℋᵖ (1 ≤ p ≤ ∞) and ℋ¹–BMO duality -/

/-! ### §4.1 Semimartingale spaces ℋᵖ (1 ≤ p ≤ ∞) and canonical decomposition equivalence -/

section SemimartingaleHp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The `ℋᵖ` cost `‖(X_0² + [M]_∞)^{1/2}‖_{Lᵖ} + ‖Var(A)_∞‖_{Lᵖ}` of a semimartingale
decomposition `X = X_0 + M + A` (`1 ≤ p ≤ ∞`). -/
def semimartHpDecompCost (p : ℝ≥0∞) (X M A : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) : ℝ≥0∞ :=
  eLpNorm (fun ω ↦
      (ENNReal.ofReal (X 0 ω ^ 2) + ⨆ t : ℝ≥0, ENNReal.ofReal (semimartQuadVariation M 𝓕 P t ω))
        ^ (1 / 2 : ℝ)) p P
    + eLpNorm (fun ω ↦ eVariationOn (A · ω) Set.univ) p P

/-- The extended `ℋᵖ` norm (`1 ≤ p ≤ ∞`) of a semimartingale `X`: the infimum of
`semimartHpDecompCost p X M A 𝓕 P` over all semimartingale decompositions `X = X_0 + M + A`. -/
def semimartHpENorm (p : ℝ≥0∞) (X : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    ℝ≥0∞ :=
  ⨅ (M : ℝ≥0 → Ω → ℝ) (A : ℝ≥0 → Ω → ℝ) (_ : IsSemimartingaleDecomposition X M A 𝓕 P),
    semimartHpDecompCost p X M A 𝓕 P

/-- Predicate for a semimartingale to belong to `ℋᵖ` (`1 ≤ p ≤ ∞`). -/
structure IsSemimartingaleHp (p : ℝ≥0∞) (X : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) : Prop where
  isSemimartingale : IsSemimartingale X 𝓕 P
  enorm_lt_top : semimartHpENorm p X 𝓕 P < ∞

/-- A process indistinguishable from a semimartingale in `ℋᵖ`. -/
def IsAESemimartingaleHp (p : ℝ≥0∞) (X : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) : Prop :=
  ∃ Y : ℝ≥0 → Ω → ℝ, IsSemimartingaleHp p Y 𝓕 P ∧ X ≡ᵐ[P] Y

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

theorem isAESemimartingaleHp_aeStronglyAdapted {p : ℝ≥0∞} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsAESemimartingaleHp p X 𝓕 P) : AEStronglyAdapted X 𝓕 P :=
  sorry

theorem isAESemimartingaleHp_zero {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsAESemimartingaleHp p (0 : Ω →ₚ[P, 𝓕] ℝ) 𝓕 P :=
  sorry

theorem isAESemimartingaleHp_add {p : ℝ≥0∞} (hp : 1 ≤ p) {X Y : Ω →ₚ[P, 𝓕] ℝ}
    (hX : IsAESemimartingaleHp p X 𝓕 P) (hY : IsAESemimartingaleHp p Y 𝓕 P) :
    IsAESemimartingaleHp p (X + Y) 𝓕 P :=
  sorry

theorem isAESemimartingaleHp_smul {p : ℝ≥0∞} (hp : 1 ≤ p) (c : ℝ) {X : Ω →ₚ[P, 𝓕] ℝ}
    (hX : IsAESemimartingaleHp p X 𝓕 P) :
    IsAESemimartingaleHp p (c • X) 𝓕 P :=
  sorry

/-- `ℋᵖ` semimartingales as a real submodule of `Ω →ₚ[P, 𝓕] ℝ`. -/
def semimartingaleHpSubmodule (p : ℝ≥0∞) (hp : 1 ≤ p) (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous] [𝓕.IsComplete P] :
    Submodule ℝ (Ω →ₚ[P, 𝓕] ℝ) where
  carrier := {X | IsAESemimartingaleHp p X 𝓕 P}
  zero_mem' := isAESemimartingaleHp_zero hp
  add_mem' := isAESemimartingaleHp_add hp
  smul_mem' := isAESemimartingaleHp_smul hp

/-- The **semimartingale space `ℋᵖ`** (`1 ≤ p ≤ ∞`) modulo indistinguishability. -/
def SemimartingaleHp (p : ℝ≥0∞) (hp : 1 ≤ p) (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsRightContinuous] [𝓕.IsComplete P] : Type _ :=
  semimartingaleHpSubmodule p hp P 𝓕

instance instAddCommGroupSemimartingaleHp {p : ℝ≥0∞} {hp : 1 ≤ p} :
    AddCommGroup (SemimartingaleHp p hp P 𝓕) :=
  AddSubgroupClass.toAddCommGroup (semimartingaleHpSubmodule p hp P 𝓕)

instance instModuleSemimartingaleHp {p : ℝ≥0∞} {hp : 1 ≤ p} :
    Module ℝ (SemimartingaleHp p hp P 𝓕) :=
  Submodule.module (semimartingaleHpSubmodule p hp P 𝓕)

/-- A càdlàg representative of an element of `ℋᵖ`. -/
@[coe]
def SemimartingaleHp.out {p : ℝ≥0∞} {hp : 1 ≤ p} (X : SemimartingaleHp p hp P 𝓕) :
    ℝ≥0 → Ω → ℝ :=
  X.property.choose

instance instCoeFunSemimartingaleHp {p : ℝ≥0∞} {hp : 1 ≤ p} :
    CoeFun (SemimartingaleHp p hp P 𝓕) (fun _ ↦ ℝ≥0 → Ω → ℝ) :=
  ⟨SemimartingaleHp.out⟩

theorem isAESemimartingaleHp_mk_coe {p : ℝ≥0∞} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsAESemimartingaleHp p X 𝓕 P) :
    IsAESemimartingaleHp p (AEEqProcess.mk X (isAESemimartingaleHp_aeStronglyAdapted hX)) 𝓕 P :=
  sorry

/-- The class in `ℋᵖ` of a process satisfying `IsAESemimartingaleHp`. -/
def SemimartingaleHp.mk {p : ℝ≥0∞} {hp : 1 ≤ p} (X : ℝ≥0 → Ω → ℝ)
    (hX : IsAESemimartingaleHp p X 𝓕 P) : SemimartingaleHp p hp P 𝓕 :=
  ⟨AEEqProcess.mk X (isAESemimartingaleHp_aeStronglyAdapted hX), isAESemimartingaleHp_mk_coe hX⟩

instance instNormSemimartingaleHp {p : ℝ≥0∞} {hp : 1 ≤ p} : Norm (SemimartingaleHp p hp P 𝓕) :=
  ⟨fun X ↦ (semimartHpENorm p X 𝓕 P).toReal⟩

theorem semimartingaleHp_normedSpaceCore {p : ℝ≥0∞} (hp : 1 ≤ p) :
    NormedSpace.Core ℝ (SemimartingaleHp p hp P 𝓕) :=
  sorry

instance instNormedAddCommGroupSemimartingaleHp {p : ℝ≥0∞} {hp : 1 ≤ p} :
    NormedAddCommGroup (SemimartingaleHp p hp P 𝓕) :=
  NormedAddCommGroup.ofCore (semimartingaleHp_normedSpaceCore hp)

instance instNormedSpaceSemimartingaleHp {p : ℝ≥0∞} {hp : 1 ≤ p} :
    NormedSpace ℝ (SemimartingaleHp p hp P 𝓕) :=
  NormedSpace.ofCore (semimartingaleHp_normedSpaceCore hp)

/-- **`ℋᵖ` is a Banach space** for every `1 ≤ p ≤ ∞` (Dellacherie–Meyer VII.98–100). -/
theorem completeSpace_semimartingaleHp {p : ℝ≥0∞} (hp : 1 ≤ p) :
    CompleteSpace (SemimartingaleHp p hp P 𝓕) :=
  sorry

instance instCompleteSpaceSemimartingaleHp {p : ℝ≥0∞} {hp : 1 ≤ p} :
    CompleteSpace (SemimartingaleHp p hp P 𝓕) :=
  completeSpace_semimartingaleHp hp

/-- For `IsSemimartingaleHp p X 𝓕 P`, the norm of its class in `ℋᵖ` equals
`(semimartHpENorm p X 𝓕 P).toReal`. -/
theorem SemimartingaleHp.norm_mk {p : ℝ≥0∞} {hp : 1 ≤ p} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingaleHp p X 𝓕 P) :
    ‖SemimartingaleHp.mk (hp := hp) X ⟨X, hX, .of_forall fun _ _ ↦ rfl⟩‖
      = (semimartHpENorm p X 𝓕 P).toReal :=
  sorry

/-- Every `ℋᵖ` semimartingale (`1 ≤ p ≤ ∞`) is a special semimartingale. -/
theorem IsSemimartingaleHp.isSpecialSemimartingale {p : ℝ≥0∞} (hp : 1 ≤ p) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingaleHp p X 𝓕 P) :
    IsSpecialSemimartingale X 𝓕 P :=
  sorry

/-- **Canonical decomposition equivalence for `1 ≤ p < ∞`** (Dellacherie–Meyer VII.99–100):
for the canonical decomposition `X = X_0 + N + B` (`B` predictable),
`‖X‖_{ℋᵖ} ≤ j_p(N, B) ≤ (2p + 1) ‖X‖_{ℋᵖ}`. -/
theorem semimartHpENorm_canonical_equiv {p : ℝ} (hp : 1 ≤ p) {X N B : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingaleHp (ENNReal.ofReal p) X 𝓕 P)
    (hdecomp : IsSemimartingaleDecomposition X N B 𝓕 P) (hB : IsStronglyPredictable 𝓕 B) :
    semimartHpENorm (ENNReal.ofReal p) X 𝓕 P
      ≤ semimartHpDecompCost (ENNReal.ofReal p) X N B 𝓕 P ∧
    semimartHpDecompCost (ENNReal.ofReal p) X N B 𝓕 P
      ≤ ENNReal.ofReal (2 * p + 1) * semimartHpENorm (ENNReal.ofReal p) X 𝓕 P :=
  sorry

/-- Maximal `Lᵖ` control for `ℋᵖ` semimartingales (`1 ≤ p < ∞`): `‖X^*_∞‖_{Lᵖ} ≤ C_p ‖X‖_{ℋᵖ}`. -/
theorem semimartingaleHp_supInf_le {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ X : ℝ≥0 → Ω → ℝ,
      IsSemimartingaleHp (ENNReal.ofReal p) X 𝓕 P →
      eLpNorm (supInf X) (ENNReal.ofReal p) P ≤ C * semimartHpENorm (ENNReal.ofReal p) X 𝓕 P :=
  sorry

/-- Every `X ∈ ℋᵖ` (`1 ≤ p < ∞`) converges almost surely and in `Lᵖ` to its terminal value. -/
theorem semimartingaleHp_ae_tendsto_limitProcess {p : ℝ} (hp : 1 ≤ p) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingaleHp (ENNReal.ofReal p) X 𝓕 P) :
    (∀ᵐ ω ∂P, Tendsto (X · ω) atTop (𝓝 (𝓕.limitProcess X P ω))) ∧
    Tendsto (fun t ↦ eLpNorm (X t - 𝓕.limitProcess X P) (ENNReal.ofReal p) P) atTop (𝓝 0) :=
  sorry

end SemimartingaleHp

/-! ### §4.2 Stopping, Émery's inequalities, and prelocal ℋᵖ characterization -/

section EmeryAndPrelocal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A property `p` holds **prelocally** for `X` if `X^{τ_n -}` satisfies `p` along a localizing
sequence `τ_n ↑ ∞`. -/
def Prelocally (p : (ℝ≥0 → Ω → ℝ) → Prop) (𝓕 : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) : Prop :=
  ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧
    ∀ n, p (stoppedProcessBefore X (τ n))

/-- The extended **semimartingale `BMO` norm** `‖Y_0 + N‖_{BMO₂} + ‖Var(B)‖_{BMO_pot}` on the
canonical predictable-drift decomposition `Y = Y_0 + N + B`. -/
def bmoSemimartENorm (Y : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) : ℝ≥0∞ :=
  ⨅ (N : ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ)
    (_ : IsSemimartingaleDecomposition Y N B 𝓕 P) (_ : IsStronglyPredictable 𝓕 B)
    (c : ℝ≥0∞) (_ : IsBMOPotential (variationProcess B 0) c 𝓕 P),
    bmoENorm 2 (fun t ω ↦ Y 0 ω + N t ω) 𝓕 P + c

/-- Predicate for a special semimartingale to belong to semimartingale `BMO`. -/
structure IsBMOSemimartingale (Y : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) : Prop where
  isSpecialSemimartingale : IsSpecialSemimartingale Y 𝓕 P
  bmoSemimartENorm_lt_top : bmoSemimartENorm Y 𝓕 P < ∞

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- Stopping contracts the `ℋᵖ` norm for every `1 ≤ p ≤ ∞`. -/
theorem semimartHpENorm_stoppedProcess_le {p : ℝ≥0∞} (hp : 1 ≤ p) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingaleHp p X 𝓕 P) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    semimartHpENorm p (stoppedProcess X τ) 𝓕 P ≤ semimartHpENorm p X 𝓕 P :=
  sorry

/-- **Émery's inequality for bounded predictable integrands** (Dellacherie–Meyer VII.101):
for `1 ≤ p ≤ ∞` and predictable `H` with `|H| ≤ C`, `‖H ● X‖_{ℋᵖ} ≤ C ‖X‖_{ℋᵖ}`. -/
theorem emery_inequality_bdd {p : ℝ≥0∞} (hp : 1 ≤ p) {X H : ℝ≥0 → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hX : IsSemimartingaleHp p X 𝓕 P) (hH : IsStronglyPredictable 𝓕 H)
    (hH_bdd : ∀ t ω, |H t ω| ≤ C) :
    IsSemimartingaleHp p (H ●[𝓕, P] X) 𝓕 P ∧
      semimartHpENorm p (H ●[𝓕, P] X) 𝓕 P ≤ ENNReal.ofReal C * semimartHpENorm p X 𝓕 P :=
  sorry

/-- **Émery's `ℋᵖ`–`L^q` Hölder inequality**: for `1 ≤ p, q, r ≤ ∞` with `1/p + 1/q = 1/r`,
`H ∈ L(X)` and `‖H ● X‖_{ℋʳ} ≤ ‖H^*_∞‖_{L^q} ‖X‖_{ℋᵖ}`. -/
theorem emery_inequality_holder {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹) {X H : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingaleHp p X 𝓕 P) (hH : IsStronglyPredictable 𝓕 H)
    (hH_q : eLpNorm (supInf H) q P < ∞) :
    IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) H X 𝓕 P ∧
      IsSemimartingaleHp r (H ●[𝓕, P] X) 𝓕 P ∧
      semimartHpENorm r (H ●[𝓕, P] X) 𝓕 P ≤ eLpNorm (supInf H) q P * semimartHpENorm p X 𝓕 P :=
  sorry

/-- **Stability of `BMO` under bounded predictable stochastic integration**: for `N ∈ BMO₂` and
predictable `H` with `|H| ≤ C`, `H ● N ∈ BMO₂` and `‖H ● N‖_{BMO₂} ≤ C ‖N‖_{BMO₂}`. -/
theorem bmoENorm_semimartIntegral_le {N H : ℝ≥0 → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hN : IsBMOMartingale 2 N 𝓕 P) (hH : IsStronglyPredictable 𝓕 H)
    (hH_bdd : ∀ t ω, |H t ω| ≤ C) :
    IsBMOMartingale 2 (H ●[𝓕, P] N) 𝓕 P ∧
      bmoENorm 2 (H ●[𝓕, P] N) 𝓕 P ≤ ENNReal.ofReal C * bmoENorm 2 N 𝓕 P :=
  sorry

/-- **Émery's `BMO` multiplier inequality** (Dellacherie–Meyer VII.103): for `1 ≤ p < ∞` and
predictable `H` with `H^*_∞ ∈ Lᵖ`, `H` is integrable against any `N ∈ BMO₂` or `BMO`
semimartingale `Y`, with `‖H ● N‖_{Hᵖ} ≤ C_p ‖H^*_∞‖_{Lᵖ} ‖N‖_{BMO₂}` and
`‖H ● Y‖_{ℋᵖ} ≤ C_p ‖H^*_∞‖_{Lᵖ} ‖Y‖_{BMO_semimart}`. -/
theorem emery_bmo_multiplier_inequality {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      (∀ (N H : ℝ≥0 → Ω → ℝ), IsBMOMartingale 2 N 𝓕 P → IsStronglyPredictable 𝓕 H →
        eLpNorm (supInf H) (ENNReal.ofReal p) P < ∞ →
        IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) H N 𝓕 P ∧
        IsMartingaleHp p (H ●[𝓕, P] N) 𝓕 P ∧
        martingaleHpENorm p (H ●[𝓕, P] N) 𝓕 P
          ≤ C * eLpNorm (supInf H) (ENNReal.ofReal p) P * bmoENorm 2 N 𝓕 P) ∧
      (∀ (Y H : ℝ≥0 → Ω → ℝ), IsBMOSemimartingale Y 𝓕 P → IsStronglyPredictable 𝓕 H →
        eLpNorm (supInf H) (ENNReal.ofReal p) P < ∞ →
        IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ) H Y 𝓕 P ∧
        IsSemimartingaleHp (ENNReal.ofReal p) (H ●[𝓕, P] Y) 𝓕 P ∧
        semimartHpENorm (ENNReal.ofReal p) (H ●[𝓕, P] Y) 𝓕 P
          ≤ C * eLpNorm (supInf H) (ENNReal.ofReal p) P * bmoSemimartENorm Y 𝓕 P) :=
  sorry

/-- **`H¹`–`BMO` stochastic integral bound**: for `M ∈ H¹`, `N ∈ BMO₂`, and predictable `H` with
`|H| ≤ C`, `H ● M ∈ H¹` and `E[Var([H ● M, N])_∞] ≤ √2 C ‖M‖_{H¹} ‖N‖_{BMO₂}`. -/
theorem emery_h1_bmo_estimate {M N H : ℝ≥0 → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hM : IsMartingaleHp 1 M 𝓕 P) (hN : IsBMOMartingale 2 N 𝓕 P)
    (hH : IsStronglyPredictable 𝓕 H) (hH_bdd : ∀ t ω, |H t ω| ≤ C) :
    IsMartingaleHp 1 (H ●[𝓕, P] M) 𝓕 P ∧
      ∫⁻ ω, covariationVarInf (H ●[𝓕, P] M) N 𝓕 P ω ∂P
        ≤ ENNReal.ofReal (Real.sqrt 2 * C) * martingaleHpENorm 1 M 𝓕 P * bmoENorm 2 N 𝓕 P :=
  sorry

/-- **Prelocal `ℋ^∞` characterization of semimartingales** (Dellacherie–Meyer VII.102): an
adapted càdlàg process `X` with `X 0 = 0` is a semimartingale iff it is prelocally in `ℋ^∞`. -/
theorem isSemimartingale_iff_prelocally_semimartingaleHInf {X : ℝ≥0 → Ω → ℝ}
    (hX_ad : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (hX_zero : ∀ ω, X 0 ω = 0) :
    IsSemimartingale X 𝓕 P ↔ Prelocally (IsSemimartingaleHp ∞ · 𝓕 P) 𝓕 X P :=
  sorry

/-- **Local `ℋ¹` characterization of special semimartingales**: an adapted càdlàg process `X`
with `X 0 = 0` is a special semimartingale iff it is locally in `ℋ¹`. -/
theorem isSpecialSemimartingale_iff_locally_semimartingaleH1 {X : ℝ≥0 → Ω → ℝ}
    (hX_ad : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (hX_zero : ∀ ω, X 0 ω = 0) :
    IsSpecialSemimartingale X 𝓕 P ↔ Locally (IsSemimartingaleHp 1 · 𝓕 P) 𝓕 X P :=
  sorry

/-- Semimartingales with bounded jumps (in particular continuous semimartingales) vanishing at `0`
are locally in `ℋ^∞`. -/
theorem locally_semimartingaleHInf_of_bdd_jump {X : ℝ≥0 → Ω → ℝ} {C : ℝ}
    (hX : IsSemimartingale X 𝓕 P) (hX_zero : ∀ ω, X 0 ω = 0)
    (h_jump : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |Δ (X · ω) t| ≤ C) :
    Locally (IsSemimartingaleHp ∞ · 𝓕 P) 𝓕 X P :=
  sorry

end EmeryAndPrelocal

/-! ### §4.3 ℋ¹–BMO duality and Yor–Émery dual norm characterization of ℋ¹ -/

section SemimartingaleH1Duality

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The **Yor–Émery dual seminorm**
`sup_{t ≥ 0} sup_{|H| ≤ 1} E[|H_0 X_0 + (H ● X)_t|]` over bounded predictable integrands `H`. -/
def yorEmeryENorm (X : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) : ℝ≥0∞ :=
  ⨆ (t : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) (_ : IsStronglyPredictable 𝓕 H) (_ : ∀ s ω, |H s ω| ≤ 1),
    ∫⁻ ω, ‖H 0 ω * X 0 ω + (H ●[𝓕, P] X) t ω‖ₑ ∂P

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- For `X ∈ ℋ¹`, the Yor–Émery seminorm equals `sup_{|H| ≤ 1} E[|H_0 X_0 + (H ● X)_∞|]`. -/
theorem yorEmeryENorm_eq_iSup_limitProcess {X : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingaleHp 1 X 𝓕 P) :
    yorEmeryENorm X 𝓕 P =
      ⨆ (H : ℝ≥0 → Ω → ℝ) (_ : IsStronglyPredictable 𝓕 H) (_ : ∀ s ω, |H s ω| ≤ 1),
        ∫⁻ ω, ‖H 0 ω * X 0 ω + 𝓕.limitProcess (H ●[𝓕, P] X) P ω‖ₑ ∂P :=
  sorry

/-- **Yor–Émery dual norm characterization of `ℋ¹`** (Dellacherie–Meyer VII.104):
`c ‖X‖_{ℋ¹} ≤ sup_{|H| ≤ 1} E[|H_0 X_0 + (H ● X)_∞|] ≤ C ‖X‖_{ℋ¹}`. -/
theorem yorEmeryENorm_equiv_semimartHpENorm :
    ∃ c C : ℝ≥0∞, 0 < c ∧ C ≠ ∞ ∧ ∀ X : ℝ≥0 → Ω → ℝ,
      IsSemimartingale X 𝓕 P →
      c * semimartHpENorm 1 X 𝓕 P ≤ yorEmeryENorm X 𝓕 P ∧
      yorEmeryENorm X 𝓕 P ≤ C * semimartHpENorm 1 X 𝓕 P :=
  sorry

/-- A semimartingale `X` belongs to `ℋ¹` iff its Yor–Émery seminorm is finite. -/
theorem isSemimartingaleHp_one_iff_yorEmeryENorm_lt_top {X : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingale X 𝓕 P) :
    IsSemimartingaleHp 1 X 𝓕 P ↔ yorEmeryENorm X 𝓕 P < ∞ :=
  sorry

open scoped TauCetiRoadmap.GeneralTheoryOfProcesses.SimpleProcess in
/-- **Elementary-integral `L¹` characterization of `ℋ¹`** (Dellacherie–Meyer VII.104): an adapted
càdlàg process `X` belongs to `ℋ¹` iff `E[|V_0 X_0 + (V ● X)_t|]` is uniformly bounded over all
simple processes `V` with `|V| ≤ 1` and all `t : ℝ≥0`. -/
theorem isSemimartingaleHp_one_iff_simpleProcess_L1_bdd {X : ℝ≥0 → Ω → ℝ}
    (hX_ad : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsSemimartingaleHp 1 X 𝓕 P ↔
      ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (V : SimpleProcess ℝ 𝓕), (∀ s ω, |V s ω| ≤ 1) →
        ∀ t : ℝ≥0, ∫⁻ ω, ‖V 0 ω * X 0 ω + (V ● X) t ω‖ₑ ∂P ≤ C :=
  sorry

/-- **Semimartingale Fefferman bracket inequality on `ℋ¹ × BMO`** (Dellacherie–Meyer VII.104):
for `X ∈ ℋ¹` with canonical decomposition `X = X_0 + M + A` (`A` predictable) and `N ∈ BMO₂`,
`E[|X_0 N_0| + ∫_{(0, ∞)} |d[X, N]_s|] ≤ √2 ‖X‖_{ℋ¹} ‖N‖_{BMO₂}`, and
`feffermanPairing X N 𝓕 P = feffermanPairing (X_0 + M) N 𝓕 P`. -/
theorem semimart_fefferman_inequality {X M A N : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingaleHp 1 X 𝓕 P)
    (hdecomp : IsSemimartingaleDecomposition X M A 𝓕 P) (hA_pred : IsStronglyPredictable 𝓕 A)
    (hN : IsBMOMartingale 2 N 𝓕 P) :
    ∫⁻ ω, covariationVarInf X N 𝓕 P ω ∂P
      ≤ ENNReal.ofReal (Real.sqrt 2) * semimartHpENorm 1 X 𝓕 P * bmoENorm 2 N 𝓕 P ∧
    feffermanPairing X N 𝓕 P = feffermanPairing (fun t ω ↦ X 0 ω + M t ω) N 𝓕 P :=
  sorry

/-- **Complemented martingale summand of `ℋ¹`**: the canonical decomposition `X = X_0 + M + A`
yields a continuous linear projection `ℋ¹ → H¹` with a continuous right inverse `H¹ ↪ ℋ¹` of norm
at most `1`. -/
theorem semimartingaleH1_martingale_projection :
    ∃ (π : SemimartingaleHp 1 le_rfl P 𝓕 →L[ℝ] MartingaleHp 1 le_rfl P 𝓕)
      (ι : MartingaleHp 1 le_rfl P 𝓕 →L[ℝ] SemimartingaleHp 1 le_rfl P 𝓕),
      ‖ι‖ ≤ 1 ∧ (∀ M, π (ι M) = M) ∧
      (∀ (X : SemimartingaleHp 1 le_rfl P 𝓕) (M A : ℝ≥0 → Ω → ℝ),
        IsSemimartingaleDecomposition X M A 𝓕 P → IsStronglyPredictable 𝓕 A →
        (π X : ℝ≥0 → Ω → ℝ) ≡ᵐ[P] fun t ω ↦ X 0 ω + M t ω) :=
  sorry

/-- **Continuous-time `ℋ¹`–`BMO` pairing** (Dellacherie–Meyer VII.103–105): every `N ∈ BMO` and
bounded predictable `K` (`|K| ≤ C`) induce a continuous linear functional on `ℋ¹` acting on
canonical decompositions `X = X_0 + M + A` by
`feffermanPairing (X_0 + M) N 𝓕 P + E[∫_{(0, ∞)} K dA]`. -/
theorem semimartingaleH1_bmo_dual_functional :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : MartingaleBMO P 𝓕) (K : ℝ≥0 → Ω → ℝ) (C : ℝ),
      0 ≤ C → IsStronglyPredictable 𝓕 K → (∀ t ω, |K t ω| ≤ C) →
      ∃ φ : StrongDual ℝ (SemimartingaleHp 1 le_rfl P 𝓕),
        ‖φ‖ ≤ C₀ * (‖N‖ + C) ∧
        ∀ (X : SemimartingaleHp 1 le_rfl P 𝓕) (M A : ℝ≥0 → Ω → ℝ),
          IsSemimartingaleDecomposition X M A 𝓕 P → IsStronglyPredictable 𝓕 A →
          φ X = feffermanPairing (fun t ω ↦ X 0 ω + M t ω) N 𝓕 P
            + ∫ ω, 𝓕.limitProcess
                (stieltjesIntegralProcess (ContinuousLinearMap.mul ℝ ℝ) K A) P ω ∂P :=
  sorry

/-- **Norming and duality of `ℋ¹` against `BMO` and bounded predictable processes**: for every
`X ∈ ℋ¹`, some pair `(N, K)` with `‖N‖_{BMO₂} ≤ 1` and `|K| ≤ 1` achieves `c ‖X‖ ≤ |φ X|`, and
every functional in `(ℋ¹)*` restricts on the complemented martingale subspace `H¹` to a unique
`N ∈ BMO`. -/
theorem semimartingaleH1_normed_by_bmo_and_predictable :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ X : SemimartingaleHp 1 le_rfl P 𝓕,
        ∃ (N : MartingaleBMO P 𝓕) (K : ℝ≥0 → Ω → ℝ)
          (φ : StrongDual ℝ (SemimartingaleHp 1 le_rfl P 𝓕)),
          ‖N‖ ≤ 1 ∧ IsStronglyPredictable 𝓕 K ∧ (∀ t ω, |K t ω| ≤ 1) ∧
          (∀ (Y : SemimartingaleHp 1 le_rfl P 𝓕) (M A : ℝ≥0 → Ω → ℝ),
            IsSemimartingaleDecomposition Y M A 𝓕 P → IsStronglyPredictable 𝓕 A →
            φ Y = feffermanPairing (fun t ω ↦ Y 0 ω + M t ω) N 𝓕 P
              + ∫ ω, 𝓕.limitProcess
                  (stieltjesIntegralProcess (ContinuousLinearMap.mul ℝ ℝ) K A) P ω ∂P) ∧
          c * ‖X‖ ≤ |φ X|) ∧
      (∀ ψ : StrongDual ℝ (SemimartingaleHp 1 le_rfl P 𝓕),
        ∃! N : MartingaleBMO P 𝓕, ‖N‖ ≤ C * ‖ψ‖ ∧
          ∀ (M : MartingaleHp 1 le_rfl P 𝓕) (X : SemimartingaleHp 1 le_rfl P 𝓕),
            (X : ℝ≥0 → Ω → ℝ) ≡ᵐ[P] M → ψ X = feffermanPairing M N 𝓕 P) :=
  sorry

end SemimartingaleH1Duality

end TauCetiRoadmap.ContinuousTimeHpBMOAndBDG
