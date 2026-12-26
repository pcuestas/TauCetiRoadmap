/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess
public import TauCeti.Probability.InfinitelyDivisible.Exponent
public import TauCeti.Probability.LevyProcesses.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation
public import TauCeti.Probability.Process.Filtration.Completion
public import TauCeti.Probability.Process.Filtration.Natural
public import TauCeti.Probability.Process.Poisson.Filtered
public import TauCeti.Probability.Process.SkorokhodSpace.Basic
public import TauCetiRoadmap.GeneralTheoryOfProcesses.Suggested
public import TauCetiRoadmap.SemimartingaleIntegration.Suggested

/-!
# Characteristics of semimartingales and processes with independent increments: suggested signatures

These signatures are suggested forms, not an exhaustive checklist. `README.md` is the definitive
roadmap.

The file follows the six layers of `README.md` (Jacod–Shiryaev, *Limit Theorems for Stochastic
Processes*, 2nd ed., Chapter II, together with the Chapter I bridges I.4.56 and I.4.61). Time is
`ℝ≥0`, mark spaces `(E, mE)` are nonempty standard Borel spaces, and finite-dimensional state
spaces are `EuclideanSpace ℝ (Fin d)`. All definitions have real bodies with no `sorry`; target
theorems are stated with `sorry`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal RealInnerProductSpace Function Matrix
open TauCetiRoadmap.GeneralTheoryOfProcesses TauCetiRoadmap.SemimartingaleIntegration

namespace TauCetiRoadmap.SemimartingaleCharacteristics

/-! ## Layer 1: Purely discontinuous local martingales and random measures -/

/-! ### §1.1 Purely discontinuous local martingales and jump characterization -/

section PurelyDiscontinuous

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-- §1.1. An `ℝ≥0∞`-valued increasing process `A` vanishing at `0` is integrable (`𝒜⁺`) if
`∫⁻ ω, ⨆ t, A t ω ∂P < ∞`. Using `ℝ≥0∞` prevents Bochner-integral truncation to `0` when
integrals diverge. -/
def IsIntegrableIncreasing (P : Measure Ω) (A : ℝ≥0 → Ω → ℝ≥0∞) : Prop :=
  (∀ ω, Monotone (A · ω)) ∧ (∀ ω, A 0 ω = 0) ∧ ∫⁻ ω, (⨆ t, A t ω) ∂P < ∞

/-- §1.1. An `ℝ≥0∞`-valued increasing process `A` vanishing at `0` is locally integrable
(`𝒜_loc⁺`) if there is a localizing sequence `τ` such that `∫⁻ ω, ⨆ t ≤ τ n ω, A t ω ∂P < ∞`
for every `n`. -/
def IsLocIntegrableIncreasing (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (A : ℝ≥0 → Ω → ℝ≥0∞) :
    Prop :=
  (∀ ω, Monotone (A · ω)) ∧ (∀ ω, A 0 ω = 0) ∧
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧
      ∀ n, ∫⁻ ω, (⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ n ω), A t ω) ∂P < ∞

variable [NormedAddCommGroup F]

/-- §1.1. A càdlàg adapted process `X` is **quasi-left-continuous** (Jacod–Shiryaev I.2.25) if
`ΔX_T 1_{T < ∞} = 0` almost surely for every predictable time `T`. -/
structure IsQuasiLeftContinuous (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : ℝ≥0 → Ω → F) :
    Prop where
  stronglyAdapted : StronglyAdapted 𝓕 X
  isCadlag : ∀ ω, IsCadlag (X · ω)
  ae_jumpAt_eq_zero : ∀ T : Ω → WithTop ℝ≥0, IsPredictableTime 𝓕 T → jumpAt X T =ᵐ[P] 0

/-- §1.1. A process `H` has vanishing predictable projection in the localized integrable sense:
for every predictable time `T`, `H_T 1_{T < ∞}` is σ-integrable on `𝓕_{T-}` and integrates to
`0` on every `B ∈ 𝓕_{T-}` on which it is integrable. -/
def HasZeroPredProjection [NormedSpace ℝ F] (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (H : ℝ≥0 → Ω → F) : Prop :=
  ∀ T : Ω → WithTop ℝ≥0, IsPredictableTime 𝓕 T →
    (∃ B : ℕ → Set Ω, (∀ n, MeasurableSet[leftMeasurableSpace 𝓕 T] (B n)) ∧
      (∀ᵐ ω ∂P, ∃ n, ω ∈ B n) ∧
      ∀ n, IntegrableOn ({ω | T ω ≠ ⊤}.indicator (stoppedValue H T)) (B n) P) ∧
    ∀ B : Set Ω, MeasurableSet[leftMeasurableSpace 𝓕 T] B →
      IntegrableOn ({ω | T ω ≠ ⊤}.indicator (stoppedValue H T)) B P →
      ∫ ω in B, {ω | T ω ≠ ⊤}.indicator (stoppedValue H T) ω ∂P = 0

variable [InnerProductSpace ℝ F] [CompleteSpace F]

/-- §1.1. A **purely discontinuous local martingale** (Jacod–Shiryaev I.4.11): an adapted càdlàg
local martingale `M` with `M 0 = 0` almost surely and continuous martingale part `Mᶜ = 0`. -/
structure IsPurelyDiscontinuousLocalMartingale (M : ℝ≥0 → Ω → F) (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] : Prop where
  isLocalMartingale : IsLocalMartingale M 𝓕 P
  stronglyAdapted : StronglyAdapted 𝓕 M
  isCadlag : ∀ ω, IsCadlag (M · ω)
  ae_zero : M 0 =ᵐ[P] 0
  ae_semimartContinuousPart_eq_zero : ∀ᵐ ω ∂P, ∀ t, semimartContinuousPart M 𝓕 P t ω = 0

variable [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- §1.1. **Uniqueness from jumps** (Jacod–Shiryaev I.4.19): two purely discontinuous local
martingales with indistinguishable jumps are indistinguishable. -/
theorem IsPurelyDiscontinuousLocalMartingale.indistinguishable_of_ae_jump_eq
    {M N : ℝ≥0 → Ω → F} (hM : IsPurelyDiscontinuousLocalMartingale M 𝓕 P)
    (hN : IsPurelyDiscontinuousLocalMartingale N 𝓕 P)
    (hjump : ∀ᵐ ω ∂P, ∀ t, Δ (M · ω) t = Δ (N · ω) t) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = N t ω := by
  sorry

/-- §1.1. **Orthogonality to continuous local martingales** (Jacod–Shiryaev I.4.18): if `M` is a
purely discontinuous local martingale and `N` is a continuous local martingale with `N 0 = 0`,
then `[M, N] = 0` and `⟪M, N⟫` is a local martingale. -/
theorem IsPurelyDiscontinuousLocalMartingale.ae_semimartCovariation_eq_zero_of_continuous
    {M N : ℝ≥0 → Ω → F} (hM : IsPurelyDiscontinuousLocalMartingale M 𝓕 P)
    (hN : IsLocalMartingale N 𝓕 P) (hN_ad : StronglyAdapted 𝓕 N)
    (hN_cont : ∀ ω, Continuous (N · ω)) (hN0 : N 0 =ᵐ[P] 0) :
    (∀ᵐ ω ∂P, ∀ t, semimartCovariation M N 𝓕 P t ω = 0) ∧
      IsLocalMartingale (fun t ω ↦ ⟪M t ω, N t ω⟫) 𝓕 P := by
  sorry

/-- §1.1. **Stability under locally bounded predictable integration** (Jacod–Shiryaev I.4.55d):
if `M` is a purely discontinuous local martingale and `H` is predictable with locally bounded
paths, then `H ● M` is a purely discontinuous local martingale. -/
theorem IsPurelyDiscontinuousLocalMartingale.semimartIntegral_isPurelyDiscontinuous
    {M : ℝ≥0 → Ω → F} (hM : IsPurelyDiscontinuousLocalMartingale M 𝓕 P)
    {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable 𝓕 H)
    (hH_bdd : ∀ ω t, BddAbove ((fun s ↦ |H s ω|) '' Set.Iic t)) :
    IsPurelyDiscontinuousLocalMartingale
      (semimartIntegral (ContinuousLinearMap.lsmul ℝ ℝ) H M 𝓕 P) 𝓕 P := by
  sorry

/-- §1.1. **Jump characterization of square-integrable martingales** (Jacod–Shiryaev Theorem
I.4.56a, global form): an optional process `H` with `H 0 = 0` is indistinguishable from `ΔM` for a
purely discontinuous square-integrable martingale `M ∈ ℳ²` iff `H` has vanishing predictable
projection and `t ↦ ∑_{s ≤ t} H_s²` belongs to `𝒜⁺`. -/
theorem exists_isSquareIntegrable_jump_iff {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyOptional 𝓕 H) (hH0 : ∀ ω, H 0 ω = 0) :
    (∃ M : ℝ≥0 → Ω → ℝ, IsPurelyDiscontinuousLocalMartingale M 𝓕 P ∧
        IsSquareIntegrable M 𝓕 P ∧ ∀ᵐ ω ∂P, ∀ t, Δ (M · ω) t = H t ω) ↔
      HasZeroPredProjection 𝓕 P H ∧
        IsIntegrableIncreasing P (fun t ω ↦ ∑' s : Set.Iic t, ‖H s.1 ω‖ₑ ^ 2) := by
  sorry

/-- §1.1. **Jump characterization of locally square-integrable martingales** (Jacod–Shiryaev
Theorem I.4.56a): an optional process `H` with `H 0 = 0` is indistinguishable from `ΔM` for a
purely discontinuous locally square-integrable martingale `M` iff `H` has vanishing predictable
projection and `t ↦ ∑_{s ≤ t} H_s²` is locally integrable. -/
theorem exists_isLocallySquareIntegrable_jump_iff {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyOptional 𝓕 H) (hH0 : ∀ ω, H 0 ω = 0) :
    (∃ M : ℝ≥0 → Ω → ℝ, IsPurelyDiscontinuousLocalMartingale M 𝓕 P ∧
        IsLocallySquareIntegrable M 𝓕 P ∧ ∀ᵐ ω ∂P, ∀ t, Δ (M · ω) t = H t ω) ↔
      HasZeroPredProjection 𝓕 P H ∧
        IsLocIntegrableIncreasing 𝓕 P (fun t ω ↦ ∑' s : Set.Iic t, ‖H s.1 ω‖ₑ ^ 2) := by
  sorry

/-- §1.1. **Jump characterization of local martingales of integrable variation** (Jacod–Shiryaev
Theorem I.4.56b, global form): an optional `H` with `H 0 = 0` is indistinguishable from `ΔM` for a
purely discontinuous local martingale `M ∈ 𝒜` iff `H` has vanishing predictable projection and
`t ↦ ∑_{s ≤ t} |H_s|` belongs to `𝒜⁺`. -/
theorem exists_isLocalMartingale_hasIntegrableVariation_jump_iff {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyOptional 𝓕 H) (hH0 : ∀ ω, H 0 ω = 0) :
    (∃ M : ℝ≥0 → Ω → ℝ, IsPurelyDiscontinuousLocalMartingale M 𝓕 P ∧
        HasIntegrableVariation M P ∧ ∀ᵐ ω ∂P, ∀ t, Δ (M · ω) t = H t ω) ↔
      HasZeroPredProjection 𝓕 P H ∧
        IsIntegrableIncreasing P (fun t ω ↦ ∑' s : Set.Iic t, ‖H s.1 ω‖ₑ) := by
  sorry

/-- §1.1. **Jump characterization of local martingales of locally integrable variation**
(Jacod–Shiryaev Theorem I.4.56b): an optional `H` with `H 0 = 0` is indistinguishable from `ΔM`
for a purely discontinuous local martingale `M ∈ 𝒜_loc` iff `H` has vanishing predictable
projection and `t ↦ ∑_{s ≤ t} |H_s|` is locally integrable. -/
theorem exists_isLocalMartingale_hasLocallyIntegrableVariation_jump_iff {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyOptional 𝓕 H) (hH0 : ∀ ω, H 0 ω = 0) :
    (∃ M : ℝ≥0 → Ω → ℝ, IsPurelyDiscontinuousLocalMartingale M 𝓕 P ∧
        HasLocallyIntegrableVariation M 𝓕 P ∧ ∀ᵐ ω ∂P, ∀ t, Δ (M · ω) t = H t ω) ↔
      HasZeroPredProjection 𝓕 P H ∧
        IsLocIntegrableIncreasing 𝓕 P (fun t ω ↦ ∑' s : Set.Iic t, ‖H s.1 ω‖ₑ) := by
  sorry

/-- §1.1. **Jump characterization of general local martingales** (Jacod–Shiryaev Theorem I.4.56c):
an optional `H` with `H 0 = 0` is indistinguishable from `ΔM` for a purely discontinuous local
martingale `M` iff `H` has vanishing predictable projection and `t ↦ (∑_{s ≤ t} H_s²)^{1/2}` is
locally integrable. -/
theorem exists_isPurelyDiscontinuousLocalMartingale_jump_iff {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyOptional 𝓕 H) (hH0 : ∀ ω, H 0 ω = 0) :
    (∃ M : ℝ≥0 → Ω → ℝ, IsPurelyDiscontinuousLocalMartingale M 𝓕 P ∧
        ∀ᵐ ω ∂P, ∀ t, Δ (M · ω) t = H t ω) ↔
      HasZeroPredProjection 𝓕 P H ∧
        IsLocIntegrableIncreasing 𝓕 P
          (fun t ω ↦ (∑' s : Set.Iic t, ‖H s.1 ω‖ₑ ^ 2) ^ (1 / 2 : ℝ)) := by
  sorry

end PurelyDiscontinuous

/-! ### §1.2 Optional and predictable random measures and compensators -/

section RandomMeasures

variable {Ω E β F : Type*} {mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]

/-- §1.2. A **random measure** on `ℝ≥0 × E` (Jacod–Shiryaev II.1.3): a family of measures on
`ℝ≥0 × E` assigning zero mass to `{0} × E` for every `ω`. Infinite activity on `[0, t] × E` is
permitted. -/
def IsRandomMeasure (μ : Ω → Measure (ℝ≥0 × E)) : Prop :=
  ∀ ω, μ ω ({0} ×ˢ Set.univ) = 0

/-- §1.2. The `ℝ≥0∞`-valued integral process `(W * μ)_t(ω) = ∫_{[0, t] × E} W(s, ω, x) μ(ω; ds, dx)`
of a nonnegative integrand against a random measure `μ`. -/
noncomputable def lintegralRandomMeasure (μ : Ω → Measure (ℝ≥0 × E))
    (W : ℝ≥0 → Ω → E → ℝ≥0∞) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ p in Set.Iic t ×ˢ Set.univ, W p.1 ω p.2 ∂(μ ω)

/-- §1.2. The Bochner integral process `(W * μ)_t(ω) = ∫_{[0, t] × E} W(s, ω, x) μ(ω; ds, dx)`
of a normed-space-valued integrand against a random measure `μ`. -/
noncomputable def integralRandomMeasure [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Ω → Measure (ℝ≥0 × E)) (W : ℝ≥0 → Ω → E → F) (t : ℝ≥0) (ω : Ω) : F :=
  ∫ p in Set.Iic t ×ˢ Set.univ, W p.1 ω p.2 ∂(μ ω)

/-- §1.2. `Õ`-measurability of a random function `(t, ω, x) ↦ W t ω x` on `(ℝ≥0 × Ω) × E`
relative to `𝓕.optional.prod mE`. -/
def IsOptionalFunction [MeasurableSpace β] (𝓕 : Filtration ℝ≥0 mΩ)
    (W : ℝ≥0 → Ω → E → β) : Prop :=
  Measurable[𝓕.optional.prod mE] fun p : (ℝ≥0 × Ω) × E ↦ W p.1.1 p.1.2 p.2

/-- §1.2. `P̃`-measurability of a random function `(t, ω, x) ↦ W t ω x` on `(ℝ≥0 × Ω) × E`
relative to `𝓕.predictable.prod mE`. -/
def IsPredictableFunction [MeasurableSpace β] (𝓕 : Filtration ℝ≥0 mΩ)
    (W : ℝ≥0 → Ω → E → β) : Prop :=
  Measurable[𝓕.predictable.prod mE] fun p : (ℝ≥0 × Ω) × E ↦ W p.1.1 p.1.2 p.2

/-- §1.2. An **optional random measure** (Jacod–Shiryaev II.1.6a): a random measure `μ` such that
`lintegralRandomMeasure μ W` is `𝓕.optional`-measurable for every nonnegative `Õ`-measurable `W`.
-/
def IsOptionalRandomMeasure (𝓕 : Filtration ℝ≥0 mΩ) (μ : Ω → Measure (ℝ≥0 × E)) : Prop :=
  IsRandomMeasure μ ∧
    ∀ W : ℝ≥0 → Ω → E → ℝ≥0∞, IsOptionalFunction 𝓕 W →
      Measurable[𝓕.optional] (Function.uncurry (lintegralRandomMeasure μ W))

/-- §1.2. A **predictable random measure** (Jacod–Shiryaev II.1.6b): a random measure `ν` such
that `lintegralRandomMeasure ν W` is `𝓕.predictable`-measurable for every nonnegative
`P̃`-measurable `W`. -/
def IsPredictableRandomMeasure (𝓕 : Filtration ℝ≥0 mΩ) (ν : Ω → Measure (ℝ≥0 × E)) : Prop :=
  IsRandomMeasure ν ∧
    ∀ W : ℝ≥0 → Ω → E → ℝ≥0∞, IsPredictableFunction 𝓕 W →
      Measurable[𝓕.predictable] (Function.uncurry (lintegralRandomMeasure ν W))

/-- §1.2. `P̃`-σ-finiteness of a random measure `μ` (Jacod–Shiryaev II.1.6): there is a countable
`P̃`-measurable cover of `(ℝ≥0 × Ω) × E` whose Doléans measures `E[∫ 1_{A_n} dμ]` are finite. -/
def IsPredictablySigmaFinite (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (μ : Ω → Measure (ℝ≥0 × E)) : Prop :=
  ∃ A : ℕ → Set ((ℝ≥0 × Ω) × E),
    (∀ n, MeasurableSet[𝓕.predictable.prod mE] (A n)) ∧
    (⋃ n, A n) = Set.univ ∧
    ∀ n, ∫⁻ ω, ∫⁻ p, (A n).indicator (1 : (ℝ≥0 × Ω) × E → ℝ≥0∞) ((p.1, ω), p.2) ∂(μ ω) ∂P < ∞

/-- §1.2. `ν` is a **predictable compensator** (dual predictable projection) of the random measure
`μ` (Jacod–Shiryaev Theorem II.1.8): `ν` is a predictable random measure satisfying
`E[∫ W dμ] = E[∫ W dν]` for every nonnegative `P̃`-measurable `W`. -/
structure IsRandomMeasureCompensator (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (μ ν : Ω → Measure (ℝ≥0 × E)) : Prop where
  isPredictableRandomMeasure : IsPredictableRandomMeasure 𝓕 ν
  lintegral_eq : ∀ W : ℝ≥0 → Ω → E → ℝ≥0∞, IsPredictableFunction 𝓕 W →
    ∫⁻ ω, ∫⁻ p, W p.1 ω p.2 ∂(μ ω) ∂P = ∫⁻ ω, ∫⁻ p, W p.1 ω p.2 ∂(ν ω) ∂P

/-- §1.2. **Existence of the compensator of a random measure** (Jacod–Shiryaev Theorem II.1.8):
on a nonempty standard Borel mark space `E`, every `P̃`-σ-finite optional random measure `μ` admits
a predictable compensator `ν`. -/
theorem exists_isRandomMeasureCompensator [StandardBorelSpace E] [Nonempty E]
    {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    [𝓕.IsRightContinuous] [𝓕.IsComplete P] {μ : Ω → Measure (ℝ≥0 × E)}
    (hμ_opt : IsOptionalRandomMeasure 𝓕 μ) (hμ_sf : IsPredictablySigmaFinite 𝓕 P μ) :
    ∃ ν : Ω → Measure (ℝ≥0 × E), IsRandomMeasureCompensator 𝓕 P μ ν := by
  sorry

/-- §1.2. **Uniqueness of the random-measure compensator** (Jacod–Shiryaev Theorem II.1.8):
two compensators of a `P̃`-σ-finite random measure on a standard Borel space agree as measures
almost surely. -/
theorem IsRandomMeasureCompensator.ae_eq [StandardBorelSpace E] [Nonempty E]
    {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ ν ν' : Ω → Measure (ℝ≥0 × E)} (hμ_sf : IsPredictablySigmaFinite 𝓕 P μ)
    (hν : IsRandomMeasureCompensator 𝓕 P μ ν) (hν' : IsRandomMeasureCompensator 𝓕 P μ ν') :
    ∀ᵐ ω ∂P, ν ω = ν' ω := by
  sorry

/-- §1.2. **Martingale characterization of the compensator** (Jacod–Shiryaev Theorem II.1.8ii):
a predictable random measure `ν` is the compensator of a `P̃`-σ-finite optional random measure `μ`
iff `(W * μ) − (W * ν)` is a local martingale for every `P̃`-measurable `W` with
`|W| * μ ∈ 𝒜_loc⁺`. -/
theorem isRandomMeasureCompensator_iff_isLocalMartingale_sub [StandardBorelSpace E] [Nonempty E]
    {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    [𝓕.IsRightContinuous] [𝓕.IsComplete P] {μ ν : Ω → Measure (ℝ≥0 × E)}
    (hμ_opt : IsOptionalRandomMeasure 𝓕 μ) (hμ_sf : IsPredictablySigmaFinite 𝓕 P μ)
    (hν_pred : IsPredictableRandomMeasure 𝓕 ν) :
    IsRandomMeasureCompensator 𝓕 P μ ν ↔
      ∀ W : ℝ≥0 → Ω → E → ℝ, IsPredictableFunction 𝓕 W →
        IsLocIntegrableIncreasing 𝓕 P (lintegralRandomMeasure μ (fun s ω x ↦ ‖W s ω x‖ₑ)) →
        IsLocIntegrableIncreasing 𝓕 P (lintegralRandomMeasure ν (fun s ω x ↦ ‖W s ω x‖ₑ)) ∧
          IsLocalMartingale
            (fun t ω ↦ integralRandomMeasure μ W t ω - integralRandomMeasure ν W t ω) 𝓕 P := by
  sorry

/-- §1.2. **Kernel disintegration of a predictable random measure** (Jacod–Shiryaev Lemma II.1.10
and Proposition II.1.11): a `P̃`-σ-finite predictable random measure `ν` on a nonempty standard
Borel mark space disintegrates as `ν(ω; dt, dx) = dA_t(ω) K(t, ω; dx)` for a predictable
increasing càdlàg process `A` with `A 0 = 0` and a predictable transition kernel `K` from
`(ℝ≥0 × Ω, 𝓕.predictable)` to `E`. -/
theorem exists_disintegration_of_isPredictableRandomMeasure [StandardBorelSpace E] [Nonempty E]
    {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    [𝓕.IsRightContinuous] [𝓕.IsComplete P] {ν : Ω → Measure (ℝ≥0 × E)}
    (hν_pred : IsPredictableRandomMeasure 𝓕 ν) (hν_sf : IsPredictablySigmaFinite 𝓕 P ν) :
    ∃ (A : ℝ≥0 → Ω → ℝ) (K : @Kernel (ℝ≥0 × Ω) E 𝓕.predictable mE),
      IsStronglyPredictable 𝓕 A ∧ (∀ ω, Monotone (A · ω)) ∧ (∀ ω, IsRightContinuous (A · ω)) ∧
      (∀ ω, A 0 ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ W : ℝ≥0 → Ω → E → ℝ≥0∞, IsPredictableFunction 𝓕 W →
        ∫⁻ p, W p.1 ω p.2 ∂(ν ω) =
          ∫⁻ s, (∫⁻ x, W s ω x ∂(K (s, ω))) ∂(stieltjesMeasureOfMono (A · ω)) := by
  sorry

end RandomMeasures

/-! ### §1.3 Integer-valued random measures, jump measures, and extended Poisson measures -/

section IntegerValued

variable {Ω E F : Type*} {mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]

/-- §1.3. An **integer-valued random measure** (Jacod–Shiryaev Definition II.1.13): a `P̃`-σ-finite
optional random measure taking values in `ℕ ∪ {∞}` and satisfying `μ(ω; {t} × E) ≤ 1` for every
`ω` and `t`. -/
structure IsIntegerValuedRandomMeasure (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (μ : Ω → Measure (ℝ≥0 × E)) : Prop where
  isOptionalRandomMeasure : IsOptionalRandomMeasure 𝓕 μ
  isPredictablySigmaFinite : IsPredictablySigmaFinite 𝓕 P μ
  atom_le_one : ∀ ω (t : ℝ≥0), μ ω ({t} ×ˢ Set.univ) ≤ 1
  nat_or_top : ∀ ω (A : Set (ℝ≥0 × E)), MeasurableSet A → μ ω A = ∞ ∨ ∃ n : ℕ, μ ω A = n

/-- §1.3. The **jump measure** `μ^X` of a process `X : ℝ≥0 → Ω → F` (Jacod–Shiryaev II.1.16):
the counting measure on `(0, ∞) × (F \ {0})` placing unit mass at `(t, ΔX_t(ω))` whenever
`t > 0` and `ΔX_t(ω) ≠ 0`. -/
noncomputable def jumpMeasure [NormedAddCommGroup F] [MeasurableSpace F]
    (X : ℝ≥0 → Ω → F) (ω : Ω) : Measure (ℝ≥0 × F) :=
  Measure.sum fun t : {t : ℝ≥0 // 0 < t ∧ Δ (X · ω) t ≠ 0} ↦
    Measure.dirac (t.1, Δ (X · ω) t.1)

/-- §1.3. The **atom mass process** `a_t(ω) = ν(ω; {t} × E)` of a random measure `ν`. -/
noncomputable def atomMass (ν : Ω → Measure (ℝ≥0 × E)) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ν ω ({t} ×ˢ Set.univ)

/-- §1.3. **Thin-set representation of an integer-valued random measure** (Jacod–Shiryaev
Proposition II.1.14): every integer-valued random measure `μ` on a nonempty standard Borel mark
space satisfies `μ(ω; ·) = ∑_{s : (s, ω) ∈ D} δ_{(s, β_s(ω))}` almost surely for an optional thin
set `D` exhausted by disjoint positive stopping times and an optional `E`-valued process `β`. -/
theorem IsIntegerValuedRandomMeasure.exists_thin_representation [StandardBorelSpace E] [Nonempty E]
    {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    [𝓕.IsRightContinuous] [𝓕.IsComplete P] {μ : Ω → Measure (ℝ≥0 × E)}
    (hμ : IsIntegerValuedRandomMeasure 𝓕 P μ) :
    ∃ (T : ℕ → Ω → WithTop ℝ≥0) (β : ℝ≥0 → Ω → E),
      (∀ n, IsStoppingTime 𝓕 (T n)) ∧
      (∀ n ω, T n ω ≠ 0) ∧
      Pairwise (fun m n ↦ Disjoint (stochGraph (T m)) (stochGraph (T n))) ∧
      Measurable[𝓕.optional] (Function.uncurry β) ∧
      ∀ᵐ ω ∂P, μ ω = Measure.sum fun n : {n : ℕ // T n ω ≠ ⊤} ↦
        Measure.dirac ((T n.1 ω).untop n.2, β ((T n.1 ω).untop n.2) ω) := by
  sorry

/-- §1.3. **The jump measure of a càdlàg adapted process is an integer-valued random measure**
(Jacod–Shiryaev Proposition II.1.16) charging neither `{0} × ℝ^d` nor `ℝ≥0 × {0}`. -/
theorem isIntegerValuedRandomMeasure_jumpMeasure {d : ℕ}
    {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsIntegerValuedRandomMeasure 𝓕 P (jumpMeasure X) ∧
      ∀ ω, jumpMeasure X ω (Set.univ ×ˢ {0}) = 0 := by
  sorry

/-- §1.3. **Good version of the compensator of an integer-valued random measure** (Jacod–Shiryaev
Proposition II.1.17): there is a version `ν` of `μ^p` with `ν(ω; {t} × E) ≤ 1` identically and
whose predictable support `{(t, ω) | ν(ω; {t} × E) > 0}` is exhausted by a sequence of disjoint
predictable times. -/
theorem IsIntegerValuedRandomMeasure.exists_good_compensator [StandardBorelSpace E] [Nonempty E]
    {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    [𝓕.IsRightContinuous] [𝓕.IsComplete P] {μ : Ω → Measure (ℝ≥0 × E)}
    (hμ : IsIntegerValuedRandomMeasure 𝓕 P μ) :
    ∃ (ν : Ω → Measure (ℝ≥0 × E)) (S : ℕ → Ω → WithTop ℝ≥0),
      IsRandomMeasureCompensator 𝓕 P μ ν ∧
      (∀ ω t, atomMass ν t ω ≤ 1) ∧
      (∀ n, IsPredictableTime 𝓕 (S n)) ∧
      Pairwise (fun m n ↦ Disjoint (stochGraph (S m)) (stochGraph (S n))) ∧
      {p : ℝ≥0 × Ω | 0 < atomMass ν p.1 p.2} = ⋃ n, stochGraph (S n) := by
  sorry

/-- §1.3. **Quasi-left-continuity criterion** (Jacod–Shiryaev Corollary II.1.19): an adapted càdlàg
process `X` is quasi-left-continuous iff the compensator `ν` of `jumpMeasure X` has a version
satisfying `ν(ω; {t} × ℝ^d) = 0` identically. -/
theorem isQuasiLeftContinuous_iff_exists_compensator_atom_eq_zero {d : ℕ}
    {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    [𝓕.IsRightContinuous] [𝓕.IsComplete P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : StronglyAdapted 𝓕 X) (hX_cadlag : ∀ ω, IsCadlag (X · ω)) :
    IsQuasiLeftContinuous 𝓕 P X ↔
      ∃ ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)),
        IsRandomMeasureCompensator 𝓕 P (jumpMeasure X) ν ∧ ∀ ω t, atomMass ν t ω = 0 := by
  sorry

/-- §1.3. An **extended Poisson random measure** relative to `𝓕` with deterministic intensity `m`
(Jacod–Shiryaev Definition II.1.20): an integer-valued random measure `μ` whose mean measure `m`
is σ-finite and whose future counts `μ(·, A)` on measurable `A ⊆ (s, ∞) × E` with `m A < ∞` are
independent of `𝓕 s`. -/
structure IsExtendedPoissonRandomMeasure (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (μ : Ω → Measure (ℝ≥0 × E)) (m : Measure (ℝ≥0 × E)) : Prop where
  isIntegerValued : IsIntegerValuedRandomMeasure 𝓕 P μ
  sigmaFinite_intensity : SigmaFinite m
  intensity_eq : ∀ A : Set (ℝ≥0 × E), MeasurableSet A → m A = ∫⁻ ω, μ ω A ∂P
  indep_future : ∀ (s : ℝ≥0) (A : Set (ℝ≥0 × E)), MeasurableSet A →
    A ⊆ Set.Ioi s ×ˢ Set.univ → m A < ∞ →
    Indep (MeasurableSpace.comap (fun ω ↦ μ ω A) inferInstance) (𝓕 s) P

/-- §1.3. **Compensator of an extended Poisson random measure** (Jacod–Shiryaev Proposition
II.1.21): the deterministic intensity `m` is the compensator of `μ`. -/
theorem IsExtendedPoissonRandomMeasure.isRandomMeasureCompensator
    {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Ω → Measure (ℝ≥0 × E)} {m : Measure (ℝ≥0 × E)}
    (hμ : IsExtendedPoissonRandomMeasure 𝓕 P μ m) :
    IsRandomMeasureCompensator 𝓕 P μ (fun _ ↦ m) := by
  sorry

end IntegerValued

/-! ## Layer 2: Stochastic integrals with respect to compensated random measures -/

/-! ### §2.1 Slice integrals, predictable projection lemma, and `G_loc(μ)` -/

section CompensatedIntegral

variable {Ω E F : Type*} {mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]

/-- §2.1. The nonnegative slice integral `∫_E W(t, ω, x) ν(ω; {t} × dx)` in `ℝ≥0∞`. For an
integer-valued random measure `μ`, this equals `W(t, ω, β_t(ω)) 1_D(t, ω)`. -/
noncomputable def sliceLintegral (ν : Ω → Measure (ℝ≥0 × E)) (W : ℝ≥0 → Ω → E → ℝ≥0∞)
    (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ p in ({t} ×ˢ Set.univ), W p.1 ω p.2 ∂(ν ω)

/-- §2.1. The slice integral `Ŵ_t(ω) = ∫_E W(t, ω, x) ν(ω; {t} × dx)` (Jacod–Shiryaev II.1.24).
For an integer-valued random measure `μ`, `sliceIntegral μ W t ω = W(t, ω, β_t(ω)) 1_D(t, ω)`. -/
noncomputable def sliceIntegral [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ν : Ω → Measure (ℝ≥0 × E)) (W : ℝ≥0 → Ω → E → F) (t : ℝ≥0) (ω : Ω) : F :=
  ∫ p in ({t} ×ˢ Set.univ), W p.1 ω p.2 ∂(ν ω)

/-- §2.1. Almost-sure finiteness of the slice integral of `‖W‖` against `ν` at every time. -/
def IsSliceIntegrable [NormedAddCommGroup F] (P : Measure Ω) (ν : Ω → Measure (ℝ≥0 × E))
    (W : ℝ≥0 → Ω → E → F) : Prop :=
  ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sliceLintegral ν (fun s ω x ↦ ‖W s ω x‖ₑ) t ω < ∞

/-- §2.1. The jump candidate `W̃_t(ω) = W(t, ω, β_t(ω)) 1_D(t, ω) − Ŵ_t(ω)`
(Jacod–Shiryaev II.1.26). -/
noncomputable def compensatedJump [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ ν : Ω → Measure (ℝ≥0 × E)) (W : ℝ≥0 → Ω → E → F) (t : ℝ≥0) (ω : Ω) : F :=
  sliceIntegral μ W t ω - sliceIntegral ν W t ω

/-- §2.1. **Slice predictable projection lemma in `ℝ≥0∞`** (Jacod–Shiryaev Lemma II.1.25):
for every nonnegative `P̃`-measurable `W`, predictable time `T`, and `B ∈ 𝓕_{T-}`,
`E[1_{B ∩ {T < ∞}} W(T, β_T) 1_D(T)] = E[1_{B ∩ {T < ∞}} ∫ W(T, x) ν({T} × dx)]`. -/
theorem lintegral_sliceLintegral_eq [StandardBorelSpace E] [Nonempty E]
    {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    [𝓕.IsRightContinuous] [𝓕.IsComplete P] {μ ν : Ω → Measure (ℝ≥0 × E)}
    (hμ : IsIntegerValuedRandomMeasure 𝓕 P μ) (hν : IsRandomMeasureCompensator 𝓕 P μ ν)
    {W : ℝ≥0 → Ω → E → ℝ≥0∞} (hW : IsPredictableFunction 𝓕 W)
    {T : Ω → WithTop ℝ≥0} (hT : IsPredictableTime 𝓕 T)
    {B : Set Ω} (hB : MeasurableSet[leftMeasurableSpace 𝓕 T] B) :
    ∫⁻ ω in B, {ω | T ω ≠ ⊤}.indicator (stoppedValue (sliceLintegral μ W) T) ω ∂P =
      ∫⁻ ω in B, {ω | T ω ≠ ⊤}.indicator (stoppedValue (sliceLintegral ν W) T) ω ∂P := by
  sorry

/-- §2.1. **Real conditional-expectation form of Lemma II.1.25**: under integrability on
`B ∈ 𝓕_{T-}`, `∫_B 1_{T < ∞} W(T, β_T) 1_D(T) dP = ∫_B 1_{T < ∞} Ŵ_T dP`, so
`E[W̃_T 1_{T < ∞} | 𝓕_{T-}] = 0` on `B`. -/
theorem setIntegral_compensatedJump_eq_zero [StandardBorelSpace E] [Nonempty E]
    {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    [𝓕.IsRightContinuous] [𝓕.IsComplete P] {μ ν : Ω → Measure (ℝ≥0 × E)}
    (hμ : IsIntegerValuedRandomMeasure 𝓕 P μ) (hν : IsRandomMeasureCompensator 𝓕 P μ ν)
    {W : ℝ≥0 → Ω → E → ℝ} (hW : IsPredictableFunction 𝓕 W)
    {T : Ω → WithTop ℝ≥0} (hT : IsPredictableTime 𝓕 T)
    {B : Set Ω} (hB : MeasurableSet[leftMeasurableSpace 𝓕 T] B)
    (hint : ∫⁻ ω in B, {ω | T ω ≠ ⊤}.indicator
      (stoppedValue (sliceLintegral ν (fun s ω x ↦ ‖W s ω x‖ₑ)) T) ω ∂P < ∞) :
    ∫ ω in B, {ω | T ω ≠ ⊤}.indicator (stoppedValue (compensatedJump μ ν W) T) ω ∂P = 0 := by
  sorry

/-- §2.1. **The class `G_loc(μ)`** (Jacod–Shiryaev Definition II.1.27): `W` is `P̃`-measurable,
slice-integrable against `ν` almost surely, and `t ↦ (∑_{s ≤ t} W̃_s²)^{1/2}` is locally
integrable. -/
structure InGloc (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (μ ν : Ω → Measure (ℝ≥0 × E)) (W : ℝ≥0 → Ω → E → ℝ) : Prop where
  isPredictableFunction : IsPredictableFunction 𝓕 W
  isSliceIntegrable : IsSliceIntegrable P ν W
  isLocIntegrable_jumpSqRoot :
    IsLocIntegrableIncreasing 𝓕 P
      (fun t ω ↦ (∑' s : Set.Iic t, ‖compensatedJump μ ν W s.1 ω‖ₑ ^ 2) ^ (1 / 2 : ℝ))

/-- §2.1. `X` is a **compensated stochastic integral** `W * (μ − ν)` (Jacod–Shiryaev Definition
II.1.27): `X` is a purely discontinuous local martingale with `ΔX ≡ W̃`. -/
structure IsCompensatedRMIntegral (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
    (μ ν : Ω → Measure (ℝ≥0 × E)) (W : ℝ≥0 → Ω → E → ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop where
  isPurelyDiscontinuous : IsPurelyDiscontinuousLocalMartingale X 𝓕 P
  ae_jump_eq : ∀ᵐ ω ∂P, ∀ t, Δ (X · ω) t = compensatedJump μ ν W t ω

/-- §2.1. **Existence of `W * (μ − ν)`** (Jacod–Shiryaev Definition II.1.27):
for every `W ∈ G_loc(μ)`, there exists a purely discontinuous local martingale `X` with
`ΔX ≡ W̃`. -/
theorem InGloc.exists_isCompensatedRMIntegral [StandardBorelSpace E] [Nonempty E]
    {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    [𝓕.IsRightContinuous] [𝓕.IsComplete P] {μ ν : Ω → Measure (ℝ≥0 × E)}
    (hμ : IsIntegerValuedRandomMeasure 𝓕 P μ) (hν : IsRandomMeasureCompensator 𝓕 P μ ν)
    (hν_atom : ∀ ω t, atomMass ν t ω ≤ 1) {W : ℝ≥0 → Ω → E → ℝ}
    (hW : InGloc 𝓕 P μ ν W) :
    ∃ X : ℝ≥0 → Ω → ℝ, IsCompensatedRMIntegral 𝓕 P μ ν W X := by
  sorry

open scoped Classical in
/-- §2.1. The chosen version of the compensated random-measure integral `W * (μ − ν)` (or `0` if
none exists). -/
noncomputable def compensatedRMIntegral (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
    (μ ν : Ω → Measure (ℝ≥0 × E)) (W : ℝ≥0 → Ω → E → ℝ) : ℝ≥0 → Ω → ℝ :=
  if h : ∃ X, IsCompensatedRMIntegral 𝓕 P μ ν W X then h.choose else 0

/-- §2.1. Two versions of `W * (μ − ν)` are indistinguishable. -/
theorem IsCompensatedRMIntegral.indistinguishable
    {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    [𝓕.IsRightContinuous] [𝓕.IsComplete P] {μ ν : Ω → Measure (ℝ≥0 × E)}
    {W : ℝ≥0 → Ω → E → ℝ} {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsCompensatedRMIntegral 𝓕 P μ ν W X) (hY : IsCompensatedRMIntegral 𝓕 P μ ν W Y) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  sorry

end CompensatedIntegral

/-! ### §2.2 Properties and predictable variation criteria (`C(W)`, `C̄(W)`, `C'(W)`) -/

section CompensatedIntegralCriteria

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]

/-- §2.2. The predictable quadratic variation functional (Jacod–Shiryaev II.1.31) in `ℝ≥0∞`:
`C(W)_t = (W − Ŵ)² * ν_t + ∑_{s ≤ t} (1 − a_s) Ŵ_s²`. -/
noncomputable def rmQuadVar (ν : Ω → Measure (ℝ≥0 × E)) (W : ℝ≥0 → Ω → E → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  lintegralRandomMeasure ν (fun s ω x ↦ ‖W s ω x - sliceIntegral ν W s ω‖ₑ ^ 2) t ω +
    ∑' s : Set.Iic t, (1 - atomMass ν s.1 ω) * ‖sliceIntegral ν W s.1 ω‖ₑ ^ 2

/-- §2.2. The predictable absolute variation functional (Jacod–Shiryaev II.1.32) in `ℝ≥0∞`:
`C̄(W)_t = |W − Ŵ| * ν_t + ∑_{s ≤ t} (1 − a_s) |Ŵ_s|`. -/
noncomputable def rmAbsVar (ν : Ω → Measure (ℝ≥0 × E)) (W : ℝ≥0 → Ω → E → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  lintegralRandomMeasure ν (fun s ω x ↦ ‖W s ω x - sliceIntegral ν W s ω‖ₑ) t ω +
    ∑' s : Set.Iic t, (1 - atomMass ν s.1 ω) * ‖sliceIntegral ν W s.1 ω‖ₑ

/-- §2.2. The small-jump truncation `W'` of `W` in Jacod–Shiryaev II.1.35:
`W' = (W − Ŵ) 1_{|W − Ŵ| ≤ 1} + Ŵ 1_{|Ŵ| ≤ 1}`. -/
noncomputable def rmSmallPart (ν : Ω → Measure (ℝ≥0 × E)) (W : ℝ≥0 → Ω → E → ℝ)
    (s : ℝ≥0) (ω : Ω) (x : E) : ℝ :=
  (if |W s ω x - sliceIntegral ν W s ω| ≤ 1 then W s ω x - sliceIntegral ν W s ω else 0) +
    if |sliceIntegral ν W s ω| ≤ 1 then sliceIntegral ν W s ω else 0

/-- §2.2. The large-jump truncation `W''` of `W` in Jacod–Shiryaev II.1.35:
`W'' = (W − Ŵ) 1_{|W − Ŵ| > 1} + Ŵ 1_{|Ŵ| > 1}`. -/
noncomputable def rmLargePart (ν : Ω → Measure (ℝ≥0 × E)) (W : ℝ≥0 → Ω → E → ℝ)
    (s : ℝ≥0) (ω : Ω) (x : E) : ℝ :=
  (if 1 < |W s ω x - sliceIntegral ν W s ω| then W s ω x - sliceIntegral ν W s ω else 0) +
    if 1 < |sliceIntegral ν W s ω| then sliceIntegral ν W s ω else 0

/-- §2.2. The Hellinger-type functional `C'(W)` (Jacod–Shiryaev II.1.36) in `ℝ≥0∞`:
`C'(W)_t = (1 − √(1 + W − Ŵ))² * ν_t + ∑_{s ≤ t} (1 − a_s) (1 − √(1 − Ŵ_s))²`. -/
noncomputable def rmHellingerVar (ν : Ω → Measure (ℝ≥0 × E)) (W : ℝ≥0 → Ω → E → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  lintegralRandomMeasure ν
      (fun s ω x ↦ ‖1 - Real.sqrt (1 + W s ω x - sliceIntegral ν W s ω)‖ₑ ^ 2) t ω +
    ∑' s : Set.Iic t,
      (1 - atomMass ν s.1 ω) * ‖1 - Real.sqrt (1 - sliceIntegral ν W s.1 ω)‖ₑ ^ 2

variable [StandardBorelSpace E] [Nonempty E]
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]
  {μ ν : Ω → Measure (ℝ≥0 × E)}

/-- §2.2. **Agreement with `(W * μ) − (W * ν)`** (Jacod–Shiryaev Proposition II.1.28):
when `|W| * μ ∈ 𝒜_loc⁺`, `W ∈ G_loc(μ)` and `W * (μ − ν)` is indistinguishable from
`(W * μ) − (W * ν)`. -/
theorem compensatedRMIntegral_eq_sub_of_locIntegrable
    (hμ : IsIntegerValuedRandomMeasure 𝓕 P μ) (hν : IsRandomMeasureCompensator 𝓕 P μ ν)
    (hν_atom : ∀ ω t, atomMass ν t ω ≤ 1) {W : ℝ≥0 → Ω → E → ℝ}
    (hW : IsPredictableFunction 𝓕 W)
    (hW_int : IsLocIntegrableIncreasing 𝓕 P (lintegralRandomMeasure μ (fun s ω x ↦ ‖W s ω x‖ₑ))) :
    InGloc 𝓕 P μ ν W ∧
      ∀ᵐ ω ∂P, ∀ t, compensatedRMIntegral 𝓕 P μ ν W t ω =
        integralRandomMeasure μ W t ω - integralRandomMeasure ν W t ω := by
  sorry

/-- §2.2. **Stopping and associativity** (Jacod–Shiryaev Proposition II.1.30):
for `W ∈ G_loc(μ)` and a locally bounded predictable `H`, `H · W ∈ G_loc(μ)` and
`(H W) * (μ − ν) ≡ H ● (W * (μ − ν))`. -/
theorem InGloc.mul_predictable
    (hμ : IsIntegerValuedRandomMeasure 𝓕 P μ) (hν : IsRandomMeasureCompensator 𝓕 P μ ν)
    (hν_atom : ∀ ω t, atomMass ν t ω ≤ 1) {W : ℝ≥0 → Ω → E → ℝ} (hW : InGloc 𝓕 P μ ν W)
    {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable 𝓕 H)
    (hH_bdd : ∀ ω t, BddAbove ((fun s ↦ |H s ω|) '' Set.Iic t)) :
    InGloc 𝓕 P μ ν (fun s ω x ↦ H s ω * W s ω x) ∧
      ∀ᵐ ω ∂P, ∀ t,
        compensatedRMIntegral 𝓕 P μ ν (fun s ω x ↦ H s ω * W s ω x) t ω =
          semimartIntegral (ContinuousLinearMap.lsmul ℝ ℝ) H
            (compensatedRMIntegral 𝓕 P μ ν W) 𝓕 P t ω := by
  sorry

/-- §2.2. **Locally square-integrable criterion** (Jacod–Shiryaev Theorem II.1.33a):
`W ∈ G_loc(μ)` with `W * (μ − ν) ∈ ℳ²_loc` iff `W` is slice-integrable and `C(W) ∈ 𝒜_loc⁺`. -/
theorem inGloc_and_isLocallySquareIntegrable_iff
    (hμ : IsIntegerValuedRandomMeasure 𝓕 P μ) (hν : IsRandomMeasureCompensator 𝓕 P μ ν)
    (hν_atom : ∀ ω t, atomMass ν t ω ≤ 1) {W : ℝ≥0 → Ω → E → ℝ}
    (hW : IsPredictableFunction 𝓕 W) :
    (InGloc 𝓕 P μ ν W ∧ IsLocallySquareIntegrable (compensatedRMIntegral 𝓕 P μ ν W) 𝓕 P) ↔
      IsSliceIntegrable P ν W ∧ IsLocIntegrableIncreasing 𝓕 P (rmQuadVar ν W) := by
  sorry

/-- §2.2. **Predictable quadratic variation identity** (Jacod–Shiryaev II.1.34): when
`C(W) ∈ 𝒜_loc⁺`, `⟨W * (μ − ν)⟩_t = C(W)_t` almost surely for all `t`. -/
theorem predQuadVariation_compensatedRMIntegral_eq
    (hμ : IsIntegerValuedRandomMeasure 𝓕 P μ) (hν : IsRandomMeasureCompensator 𝓕 P μ ν)
    (hν_atom : ∀ ω t, atomMass ν t ω ≤ 1) {W : ℝ≥0 → Ω → E → ℝ}
    (hW : IsPredictableFunction 𝓕 W) (hW_slice : IsSliceIntegrable P ν W)
    (hCW : IsLocIntegrableIncreasing 𝓕 P (rmQuadVar ν W)) :
    ∀ᵐ ω ∂P, ∀ t,
      ENNReal.ofReal (predQuadVariation (compensatedRMIntegral 𝓕 P μ ν W) P 𝓕 t ω) =
        rmQuadVar ν W t ω := by
  sorry

/-- §2.2. **Locally integrable variation criterion** (Jacod–Shiryaev Theorem II.1.33b):
`W ∈ G_loc(μ)` with `W * (μ − ν) ∈ 𝒜_loc` iff `W` is slice-integrable and `C̄(W) ∈ 𝒜_loc⁺`. -/
theorem inGloc_and_hasLocallyIntegrableVariation_iff
    (hμ : IsIntegerValuedRandomMeasure 𝓕 P μ) (hν : IsRandomMeasureCompensator 𝓕 P μ ν)
    (hν_atom : ∀ ω t, atomMass ν t ω ≤ 1) {W : ℝ≥0 → Ω → E → ℝ}
    (hW : IsPredictableFunction 𝓕 W) :
    (InGloc 𝓕 P μ ν W ∧ HasLocallyIntegrableVariation (compensatedRMIntegral 𝓕 P μ ν W) 𝓕 P) ↔
      IsSliceIntegrable P ν W ∧ IsLocIntegrableIncreasing 𝓕 P (rmAbsVar ν W) := by
  sorry

/-- §2.2. **Full characterization of `G_loc(μ)`** (Jacod–Shiryaev Theorem II.1.33c):
`W ∈ G_loc(μ)` iff `W` is slice-integrable and `C(W') + C̄(W'') ∈ 𝒜_loc⁺`. -/
theorem inGloc_iff
    (hμ : IsIntegerValuedRandomMeasure 𝓕 P μ) (hν : IsRandomMeasureCompensator 𝓕 P μ ν)
    (hν_atom : ∀ ω t, atomMass ν t ω ≤ 1) {W : ℝ≥0 → Ω → E → ℝ}
    (hW : IsPredictableFunction 𝓕 W) :
    InGloc 𝓕 P μ ν W ↔
      IsSliceIntegrable P ν W ∧
        IsLocIntegrableIncreasing 𝓕 P
          (fun t ω ↦ rmQuadVar ν (rmSmallPart ν W) t ω + rmAbsVar ν (rmLargePart ν W) t ω) := by
  sorry

/-- §2.2. **Hellinger-type criterion when `W̃ ≥ −1`** (Jacod–Shiryaev Theorem II.1.33d):
if `W̃ ≥ −1` identically, then `Ŵ ≤ 1` on `{a < 1}` up to evanescence, and `W ∈ G_loc(μ)` iff
`C'(W) ∈ 𝒜_loc⁺`. -/
theorem inGloc_iff_rmHellingerVar
    (hμ : IsIntegerValuedRandomMeasure 𝓕 P μ) (hν : IsRandomMeasureCompensator 𝓕 P μ ν)
    (hν_atom : ∀ ω t, atomMass ν t ω ≤ 1) {W : ℝ≥0 → Ω → E → ℝ}
    (hW : IsPredictableFunction 𝓕 W) (hW_slice : IsSliceIntegrable P ν W)
    (hge : ∀ t ω, -1 ≤ compensatedJump μ ν W t ω) :
    (∀ᵐ ω ∂P, ∀ t, atomMass ν t ω < 1 → sliceIntegral ν W t ω ≤ 1) ∧
      (InGloc 𝓕 P μ ν W ↔ IsLocIntegrableIncreasing 𝓕 P (rmHellingerVar ν W)) := by
  sorry

/-- §2.2. **Homogeneous Poisson specialization** (bridge to
`StochasticDifferentialEquationsWithJumps`): when `μ` is an extended Poisson random measure of
intensity `nnvolume.prod F` and `W` has almost surely finite energy
`∫_{(0, t] × E} W² ds dF < ∞` for all `t`, then `W ∈ G_loc(μ)`,
`W * (μ − ν) ∈ ℳ²_loc`, and `⟨W * (μ − ν)⟩_t = ∫_{(0, t] × E} W² ds dF` almost surely. -/
theorem compensatedRMIntegral_of_homogeneous_poisson {F : Measure E} [SigmaFinite F]
    (hμ : IsExtendedPoissonRandomMeasure 𝓕 P μ (nnvolume.prod F))
    {W : ℝ≥0 → Ω → E → ℝ} (hW : IsPredictableFunction 𝓕 W)
    (hE : ∀ t, ∀ᵐ ω ∂P,
      ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, ‖W p.1 ω p.2‖ₑ ^ 2 ∂(nnvolume.prod F) < ∞) :
    InGloc 𝓕 P μ (fun _ ↦ nnvolume.prod F) W ∧
      IsLocallySquareIntegrable (compensatedRMIntegral 𝓕 P μ (fun _ ↦ nnvolume.prod F) W) 𝓕 P ∧
      ∀ᵐ ω ∂P, ∀ t,
        ENNReal.ofReal
            (predQuadVariation (compensatedRMIntegral 𝓕 P μ (fun _ ↦ nnvolume.prod F) W) P 𝓕 t ω) =
          ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, ‖W p.1 ω p.2‖ₑ ^ 2 ∂(nnvolume.prod F) := by
  sorry

end CompensatedIntegralCriteria

/-! ## Layer 3: Characteristics and canonical representation of semimartingales -/

/-! ### §3.1 Truncation functions and the triplet of characteristics -/

section CharacteristicsDef

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}

/-- §3.1. A **truncation function** `h ∈ 𝒞_t^d` (Jacod–Shiryaev Definition II.2.3): a Borel
measurable bounded function `ℝ^d → ℝ^d` that agrees with the identity on a neighborhood of `0`.
Continuity is not required so that `x ↦ x 1_{‖x‖ ≤ 1}` belongs to `𝒞_t^d`. -/
structure IsTruncationFunction (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Prop where
  measurable : Measurable h
  isBounded : Bornology.IsBounded (Set.range h)
  eventuallyEq_id : h =ᶠ[𝓝 0] id

/-- §3.1. The standard truncation function `h_0(x) = x 1_{‖x‖ ≤ 1}` on `EuclideanSpace ℝ (Fin d)`.
-/
noncomputable def standardTruncation (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if ‖x‖ ≤ 1 then x else 0

/-- §3.1. The large-jump process `X̌(h)_t = ∑_{s ≤ t} (ΔX_s − h(ΔX_s))`
(Jacod–Shiryaev II.2.4). On a càdlàg path only finitely many terms are nonzero on `[0, t]`. -/
noncomputable def largeJumpProcess (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ∑' s : Set.Iic t, (Δ (X · ω) s.1 - h (Δ (X · ω) s.1))

/-- §3.1. The truncated process `X(h) = X − X̌(h)` (Jacod–Shiryaev II.2.4). -/
noncomputable def truncatedProcess (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  X t ω - largeJumpProcess h X t ω

/-- §3.1. An **admissible (good) candidate triplet** `(B, C, ν)` relative to a truncation function
`h` (Jacod–Shiryaev II.2.9, II.2.12–2.15): includes all four boundary conditions
`B 0 = 0`, `C 0 = 0`, `ν(ω; {0} × ℝ^d) = 0` (via `IsPredictableRandomMeasure`), and
`ν(ω; ℝ≥0 × {0}) = 0`, positive-semidefinite increments of `C`, `ν(ω; {t} × ℝ^d) ≤ 1`,
`((‖x‖² ∧ 1) * ν)_t < ∞`, and the jump-drift compatibility `ΔB_t = ∫ h(x) ν({t} × dx)`. -/
structure IsAdmissibleTriplet (𝓕 : Filtration ℝ≥0 mΩ)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))) : Prop where
  B_predictable : IsStronglyPredictable 𝓕 B
  B_fv : HasFiniteVariation B
  B_zero : B 0 = 0
  C_adapted : StronglyAdapted 𝓕 C
  C_continuous : ∀ ω, Continuous (C · ω)
  C_zero : C 0 = 0
  C_posSemidef : ∀ ω s t, s ≤ t → (C t ω - C s ω).PosSemidef
  ν_predictable : IsPredictableRandomMeasure 𝓕 ν
  ν_no_zero_jump : ∀ ω, ν ω (Set.univ ×ˢ {0}) = 0
  ν_atom_le_one : ∀ ω t, atomMass ν t ω ≤ 1
  ν_integrates_min : ∀ ω t,
    lintegralRandomMeasure ν (fun _ _ x ↦ ENNReal.ofReal (min (‖x‖ ^ 2) 1)) t ω < ∞
  jump_B_eq : ∀ ω t, Δ (B · ω) t = sliceIntegral ν (fun _ _ x ↦ h x) t ω

/-- §3.1. `(B, C, ν)` is a version of the **characteristics** of a semimartingale `X` relative to
the truncation function `h` (Jacod–Shiryaev Definition II.2.6). -/
structure IsCharacteristics (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))) : Prop where
  isSemimartingale : IsSemimartingale X 𝓕 P
  B_predictable : IsStronglyPredictable 𝓕 B
  B_fv : HasFiniteVariation B
  B_zero : B 0 = 0
  localMartingale_truncated :
    IsLocalMartingale (fun t ω ↦ truncatedProcess h X t ω - X 0 ω - B t ω) 𝓕 P
  C_adapted : StronglyAdapted 𝓕 C
  C_continuous : ∀ ω, Continuous (C · ω)
  C_zero : C 0 = 0
  C_eq_predQuadCovariation : ∀ i j, ∀ᵐ ω ∂P, ∀ t,
    C t ω i j = predQuadCovariation
      (fun s ω ↦ semimartContinuousPart X 𝓕 P s ω i)
      (fun s ω ↦ semimartContinuousPart X 𝓕 P s ω j) P 𝓕 t ω
  ν_compensator : IsRandomMeasureCompensator 𝓕 P (jumpMeasure X) ν

/-- §3.1. `standardTruncation d` is a truncation function. -/
theorem isTruncationFunction_standardTruncation (d : ℕ) :
    IsTruncationFunction (standardTruncation d) := by
  sorry

variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- §3.1. **Special semimartingale property of `X(h)`** (Jacod–Shiryaev Lemma II.2.5):
for any semimartingale `X` and truncation function `h`, `X(h)` has bounded jumps and is a
special semimartingale. -/
theorem IsSemimartingale.isSpecialSemimartingale_truncatedProcess
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsSemimartingale X 𝓕 P) :
    IsSpecialSemimartingale (truncatedProcess h X) 𝓕 P := by
  sorry

/-- §3.1. **Existence of a good version and differential characteristics** (Jacod–Shiryaev
Proposition II.2.9): every semimartingale `X` admits an admissible (good) version `(B, C, ν)` of
its characteristics together with a predictable increasing càdlàg process `A`, predictable
densities `b`, `c`, and a predictable kernel `K` satisfying `B = b ● A`, `C = c ● A`,
`ν(dt, dx) = dA_t K_t(dx)`, and the fiberwise kernel bounds (2.11). -/
theorem IsSemimartingale.exists_good_characteristics
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsSemimartingale X 𝓕 P) :
    ∃ (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
      (C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
      (ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)))
      (A : ℝ≥0 → Ω → ℝ)
      (b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
      (c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
      (K : @Kernel (ℝ≥0 × Ω) (EuclideanSpace ℝ (Fin d)) 𝓕.predictable inferInstance),
      IsAdmissibleTriplet 𝓕 h B C ν ∧ IsCharacteristics 𝓕 P h X B C ν ∧
      IsStronglyPredictable 𝓕 A ∧ (∀ ω, Monotone (A · ω)) ∧ (∀ ω, IsRightContinuous (A · ω)) ∧
      (∀ ω, A 0 ω = 0) ∧
      IsStronglyPredictable 𝓕 b ∧ IsStronglyPredictable 𝓕 c ∧
      (∀ t ω, (c t ω).PosSemidef) ∧
      (∀ s ω, K (s, ω) {0} = 0) ∧
      (∀ s ω, ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(K (s, ω)) ≤ 1) ∧
      (∀ s ω, 0 < Δ (A · ω) s → b s ω = ∫ x, h x ∂(K (s, ω))) ∧
      (∀ s ω, ENNReal.ofReal (Δ (A · ω) s) * K (s, ω) Set.univ ≤ 1) ∧
      (∀ ω t, B t ω = stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip b A t ω) ∧
      (∀ ω t i j, C t ω i j =
        stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ↦ c s ω i j) (A · ω) t) ∧
      ∀ ω, ∀ W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ≥0∞, IsPredictableFunction 𝓕 W →
        ∫⁻ p, W p.1 ω p.2 ∂(ν ω) =
          ∫⁻ s, (∫⁻ x, W s ω x ∂(K (s, ω))) ∂(stieltjesMeasureOfMono (A · ω)) := by
  sorry

/-- §3.1. **Uniqueness of characteristics** (Jacod–Shiryaev Remark II.2.8): two versions
`(B, C, ν)` and `(B', C', ν')` of the characteristics of `X` relative to `h` have `B` and `C`
indistinguishable and `ν ω = ν' ω` almost surely. -/
theorem IsCharacteristics.unique
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X B B' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {C C' : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν ν' : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (h1 : IsCharacteristics 𝓕 P h X B C ν) (h2 : IsCharacteristics 𝓕 P h X B' C' ν') :
    (∀ᵐ ω ∂P, ∀ t, B t ω = B' t ω) ∧
      (∀ᵐ ω ∂P, ∀ t, C t ω = C' t ω) ∧
      (∀ᵐ ω ∂P, ν ω = ν' ω) := by
  sorry

end CharacteristicsDef

/-! ### §3.2 Modified second characteristic and local-martingale characterization -/

section ModifiedSecondChar

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}

/-- §3.2. The **modified second characteristic** `C̃(h)` (Jacod–Shiryaev Definition II.2.16 and
Proposition II.2.17, eq. 2.18):
`C̃^{ij}(h)_t = C^{ij}_t + (h^i h^j) * ν_t − ∑_{s ≤ t} ΔB^i_s ΔB^j_s`. -/
noncomputable def modifiedSecondChar
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))) (t : ℝ≥0) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    C t ω i j + integralRandomMeasure ν (fun _ _ x ↦ h x i * h x j) t ω -
      ∑' s : Set.Iic t, Δ (B · ω) s.1 i * Δ (B · ω) s.1 j

/-- §3.2. A nonnegative bounded Borel function on `ℝ^d` vanishing on a neighborhood of `0`
(the test class `𝒞_0^+(ℝ^d)` of Jacod–Shiryaev II.2.20). -/
structure IsVanishingNearZero (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  measurable : Measurable g
  nonneg : ∀ x, 0 ≤ g x
  isBounded : Bornology.IsBounded (Set.range g)
  eventuallyEq_zero : g =ᶠ[𝓝 0] 0

variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- §3.2. **Predictable bracket of `M(h)`** (Jacod–Shiryaev Proposition II.2.17):
`M(h) = X(h) − X_0 − B` is a locally square-integrable martingale with
`⟨M(h)^i, M(h)^j⟩ = C̃^{ij}(h)`. -/
theorem IsCharacteristics.predQuadCovariation_truncated
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hchar : IsCharacteristics 𝓕 P h X B C ν) (hadm : IsAdmissibleTriplet 𝓕 h B C ν) :
    IsLocallySquareIntegrable (fun t ω ↦ truncatedProcess h X t ω - X 0 ω - B t ω) 𝓕 P ∧
      ∀ i j, ∀ᵐ ω ∂P, ∀ t,
        predQuadCovariation
          (fun s ω ↦ truncatedProcess h X s ω i - X 0 ω i - B s ω i)
          (fun s ω ↦ truncatedProcess h X s ω j - X 0 ω j - B s ω j) P 𝓕 t ω =
          modifiedSecondChar h B C ν t ω i j := by
  sorry

/-- §3.2. **Local-martingale characterization of characteristics** (Jacod–Shiryaev Theorem
II.2.21): for an adapted càdlàg `X` and an admissible candidate triplet `(B, C, ν)` relative to
`h`, `X` is a semimartingale with characteristics `(B, C, ν)` iff (i) `M(h) = X(h) − X_0 − B` is
a local martingale, (ii) `M(h)^i M(h)^j − C̃^{ij}(h)` are local martingales, and
(iii) `g * μ^X − g * ν` is a local martingale for every `g ∈ 𝒞_0^+(ℝ^d)`. -/
theorem isCharacteristics_iff_isLocalMartingale
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hadm : IsAdmissibleTriplet 𝓕 h B C ν) :
    IsCharacteristics 𝓕 P h X B C ν ↔
      IsLocalMartingale (fun t ω ↦ truncatedProcess h X t ω - X 0 ω - B t ω) 𝓕 P ∧
      (∀ i j, IsLocalMartingale
        (fun t ω ↦
          (truncatedProcess h X t ω i - X 0 ω i - B t ω i) *
            (truncatedProcess h X t ω j - X 0 ω j - B t ω j) -
          modifiedSecondChar h B C ν t ω i j) 𝓕 P) ∧
      ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, IsVanishingNearZero g →
        IsLocalMartingale
          (fun t ω ↦ integralRandomMeasure (jumpMeasure X) (fun _ _ x ↦ g x) t ω -
            integralRandomMeasure ν (fun _ _ x ↦ g x) t ω) 𝓕 P := by
  sorry

end ModifiedSecondChar

/-! ### §3.3 Change of truncation, special/ℳ²_loc criteria, and canonical representation -/

section CanonicalRepresentation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- §3.3. **Change of truncation function** (Jacod–Shiryaev Proposition II.2.24):
`B(h') − B(h) = (h' − h) * ν` up to indistinguishability, while `C` and `ν` do not depend on `h`.
-/
theorem IsCharacteristics.change_truncation
    {h h' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hh : IsTruncationFunction h) (hh' : IsTruncationFunction h')
    {X B B' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (h1 : IsCharacteristics 𝓕 P h X B C ν) (h2 : IsCharacteristics 𝓕 P h' X B' C ν) :
    IsLocIntegrableIncreasing 𝓕 P
        (lintegralRandomMeasure ν (fun _ _ x ↦ ‖h' x - h x‖ₑ)) ∧
      ∀ᵐ ω ∂P, ∀ t, B' t ω - B t ω = integralRandomMeasure ν (fun _ _ x ↦ h' x - h x) t ω := by
  sorry

/-- §3.3. **Special semimartingale criterion** (Jacod–Shiryaev Proposition II.2.29a):
`X` is a special semimartingale iff `(‖x‖² ∧ ‖x‖) * ν ∈ 𝒜_loc⁺` (stated in `ℝ≥0∞`). -/
theorem IsCharacteristics.isSpecialSemimartingale_iff
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hchar : IsCharacteristics 𝓕 P h X B C ν) :
    IsSpecialSemimartingale X 𝓕 P ↔
      IsLocIntegrableIncreasing 𝓕 P
        (lintegralRandomMeasure ν (fun _ _ x ↦ ENNReal.ofReal (min (‖x‖ ^ 2) ‖x‖))) := by
  sorry

/-- §3.3. **Canonical drift of a special semimartingale** (Jacod–Shiryaev Proposition II.2.29a):
when `X` is special with canonical decomposition `X = X_0 + N + A`,
`A = B(h) + (x − h(x)) * ν` up to indistinguishability. -/
theorem IsCharacteristics.canonical_drift_eq
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X B N A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hchar : IsCharacteristics 𝓕 P h X B C ν)
    (hdec : IsSemimartingaleDecomposition X N A 𝓕 P) (hA_pred : IsStronglyPredictable 𝓕 A) :
    ∀ᵐ ω ∂P, ∀ t, A t ω = B t ω + integralRandomMeasure ν (fun _ _ x ↦ x - h x) t ω := by
  sorry

/-- §3.3. **Locally square-integrable semimartingale criterion** (Jacod–Shiryaev Proposition
II.2.29b): `X` is special with locally square-integrable martingale part `N` iff
`‖x‖² * ν ∈ 𝒜_loc⁺` (in `ℝ≥0∞`). -/
theorem IsCharacteristics.exists_locallySquareIntegrable_canonical_iff
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hchar : IsCharacteristics 𝓕 P h X B C ν) :
    (∃ N A, IsSemimartingaleDecomposition X N A 𝓕 P ∧ IsStronglyPredictable 𝓕 A ∧
        IsLocallySquareIntegrable N 𝓕 P) ↔
      IsLocIntegrableIncreasing 𝓕 P
        (lintegralRandomMeasure ν (fun _ _ x ↦ ‖x‖ₑ ^ 2)) := by
  sorry

/-- §3.3. **Characteristics of `X − B`** (Jacod–Shiryaev Proposition II.2.32): subtracting the
first characteristic `B` preserves `C`, transforms `ν` by shifting jumps by `−ΔB_s` and adding
`(1 − a_s) δ_{-ΔB_s}` on `{ΔB_s ≠ 0}`, and gives the corresponding first characteristic `B'`. -/
theorem IsCharacteristics.sub_firstCharacteristic
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hchar : IsCharacteristics 𝓕 P h X B C ν) (hadm : IsAdmissibleTriplet 𝓕 h B C ν) :
    ∃ (B' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
      (ν' : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))),
      IsCharacteristics 𝓕 P h (X - B) B' C ν' ∧
      (∀ᵐ ω ∂P, ∀ t, B' t ω =
        ∑' s : Set.Iic t,
          (sliceIntegral ν (fun _ _ x ↦ h (x - Δ (B · ω) s.1)) s.1 ω +
            (1 - (atomMass ν s.1 ω).toReal) • h (-Δ (B · ω) s.1))) ∧
      ∀ᵐ ω ∂P, ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞), Measurable g → g 0 = 0 → ∀ t,
        lintegralRandomMeasure ν' (fun _ _ x ↦ g x) t ω =
          lintegralRandomMeasure ν (fun s ω x ↦ g (x - Δ (B · ω) s)) t ω +
            ∑' s : Set.Iic t, (1 - atomMass ν s.1 ω) * g (-Δ (B · ω) s.1) := by
  sorry

/-- §3.3. **Canonical representation of a semimartingale** (Jacod–Shiryaev Theorem II.2.34):
for every coordinate `i`, `h^i ∈ G_loc(μ^X)` and almost surely for all `t`,
`X_t^i = X_0^i + (X^c)_t^i + (h^i * (μ^X − ν))_t + ((x^i − h^i(x)) * μ^X)_t + B(h)_t^i`. -/
theorem IsCharacteristics.canonical_representation
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hchar : IsCharacteristics 𝓕 P h X B C ν) (hadm : IsAdmissibleTriplet 𝓕 h B C ν) :
    (∀ i, InGloc 𝓕 P (jumpMeasure X) ν (fun _ _ x ↦ h x i)) ∧
      ∀ᵐ ω ∂P, ∀ t i,
        X t ω i = X 0 ω i + semimartContinuousPart X 𝓕 P t ω i +
          compensatedRMIntegral 𝓕 P (jumpMeasure X) ν (fun _ _ x ↦ h x i) t ω +
          integralRandomMeasure (jumpMeasure X) (fun _ _ x ↦ x i - h x i) t ω +
          B t ω i := by
  sorry

/-- §3.3. **Canonical representation of a special semimartingale** (Jacod–Shiryaev Corollary
II.2.38): when `X = X_0 + N + A` is the canonical decomposition of a special semimartingale,
`x^i ∈ G_loc(μ^X)` and `X_t^i = X_0^i + (X^c)_t^i + (x^i * (μ^X − ν))_t + A_t^i`. -/
theorem IsCharacteristics.canonical_representation_special
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X B N A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hchar : IsCharacteristics 𝓕 P h X B C ν) (hadm : IsAdmissibleTriplet 𝓕 h B C ν)
    (hdec : IsSemimartingaleDecomposition X N A 𝓕 P) (hA_pred : IsStronglyPredictable 𝓕 A) :
    (∀ i, InGloc 𝓕 P (jumpMeasure X) ν (fun _ _ x ↦ x i)) ∧
      ∀ᵐ ω ∂P, ∀ t i,
        X t ω i = X 0 ω i + semimartContinuousPart X 𝓕 P t ω i +
          compensatedRMIntegral 𝓕 P (jumpMeasure X) ν (fun _ _ x ↦ x i) t ω +
          A t ω i := by
  sorry

end CanonicalRepresentation

/-! ## Layer 4: Doléans-Dade exponential, exponential characterization, and discrete examples -/

/-! ### §4.1 The Doléans-Dade stochastic exponential -/

section DoleansDade

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- §4.1. A complex semimartingale: its real and imaginary parts are real semimartingales. -/
def IsComplexSemimartingale (X : ℝ≥0 → Ω → ℂ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) : Prop :=
  IsSemimartingale (fun t ω ↦ (X t ω).re) 𝓕 P ∧ IsSemimartingale (fun t ω ↦ (X t ω).im) 𝓕 P

/-- §4.1. A complex local martingale: its real and imaginary parts are real local martingales. -/
def IsComplexLocalMartingale (M : ℝ≥0 → Ω → ℂ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) : Prop :=
  IsLocalMartingale (fun t ω ↦ (M t ω).re) 𝓕 P ∧ IsLocalMartingale (fun t ω ↦ (M t ω).im) 𝓕 P

/-- §4.1. Complex stochastic integral `H ● X` built from the four real semimartingale integrals. -/
noncomputable def complexSemimartIntegral (H X : ℝ≥0 → Ω → ℂ) (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (t : ℝ≥0) (ω : Ω) : ℂ :=
  ((semimartIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun s ω ↦ (H s ω).re) (fun s ω ↦ (X s ω).re) 𝓕 P t ω -
    semimartIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun s ω ↦ (H s ω).im) (fun s ω ↦ (X s ω).im) 𝓕 P t ω : ℝ) : ℂ) +
  Complex.I * ((semimartIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun s ω ↦ (H s ω).re) (fun s ω ↦ (X s ω).im) 𝓕 P t ω +
    semimartIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun s ω ↦ (H s ω).im) (fun s ω ↦ (X s ω).re) 𝓕 P t ω : ℝ) : ℂ)

/-- §4.1. Bilinear (not sesquilinear) continuous quadratic variation `⟨Xᶜ, Xᶜ⟩` of a complex
semimartingale `X = U + i V`: `⟨Uᶜ⟩ − ⟨Vᶜ⟩ + 2 i ⟨Uᶜ, Vᶜ⟩`. -/
noncomputable def complexContQuadVar (X : ℝ≥0 → Ω → ℂ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] (t : ℝ≥0) (ω : Ω) : ℂ :=
  ((predQuadVariation (semimartContinuousPart (fun s ω ↦ (X s ω).re) 𝓕 P) P 𝓕 t ω -
    predQuadVariation (semimartContinuousPart (fun s ω ↦ (X s ω).im) 𝓕 P) P 𝓕 t ω : ℝ) : ℂ) +
  2 * Complex.I *
    (predQuadCovariation
      (semimartContinuousPart (fun s ω ↦ (X s ω).re) 𝓕 P)
      (semimartContinuousPart (fun s ω ↦ (X s ω).im) 𝓕 P) P 𝓕 t ω : ℂ)

/-- §4.1. Bilinear covariation `[X, Y]` of two complex semimartingales. -/
noncomputable def complexCovariation (X Y : ℝ≥0 → Ω → ℂ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (t : ℝ≥0) (ω : Ω) : ℂ :=
  ((semimartCovariation (fun s ω ↦ (X s ω).re) (fun s ω ↦ (Y s ω).re) 𝓕 P t ω -
    semimartCovariation (fun s ω ↦ (X s ω).im) (fun s ω ↦ (Y s ω).im) 𝓕 P t ω : ℝ) : ℂ) +
  Complex.I * ((semimartCovariation (fun s ω ↦ (X s ω).re) (fun s ω ↦ (Y s ω).im) 𝓕 P t ω +
    semimartCovariation (fun s ω ↦ (X s ω).im) (fun s ω ↦ (Y s ω).re) 𝓕 P t ω : ℝ) : ℂ)

open Classical in
/-- §4.1. The **real Doléans-Dade stochastic exponential** `ℰ(X)` (Jacod–Shiryaev Theorem I.4.61).
The jump product is split at `|ΔX_s| > 1/2` (`finprod` over the finitely many large jumps) times
`exp(∑'_{|ΔX_s| ≤ 1/2} (log(1 + ΔX_s) − ΔX_s))` to handle `ΔX_s = −1` and avoid `log` poles.
Guarding pathwise on local square-summability of jumps ensures càdlàg paths on every `ω` while
holding `P`-almost surely for every semimartingale and everywhere for finite-variation paths. -/
noncomputable def doleansDadeExpReal (X : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] (t : ℝ≥0) (ω : Ω) : ℝ :=
  if ∀ u : ℝ≥0, Summable (fun s : Set.Iic u ↦ ‖Δ (X · ω) s.1‖ ^ 2) then
    Real.exp (X t ω - X 0 ω -
        (1 / 2 : ℝ) * predQuadVariation (semimartContinuousPart X 𝓕 P) P 𝓕 t ω) *
      (∏ᶠ s : ℝ≥0,
        if s ≤ t ∧ (1 / 2 : ℝ) < |Δ (X · ω) s|
          then (1 + Δ (X · ω) s) * Real.exp (-Δ (X · ω) s) else 1) *
      Real.exp (∑' s : {s : Set.Iic t // |Δ (X · ω) s.1| ≤ 1 / 2},
        (Real.log (1 + Δ (X · ω) s.1.1) - Δ (X · ω) s.1.1))
  else 1

open Classical in
/-- §4.1. The **complex Doléans-Dade stochastic exponential** `ℰ(X)` (Jacod–Shiryaev Theorem
I.4.61 and I.4.63). Splitting at `‖ΔX_s‖ > 1/2` keeps `1 + ΔX_s` strictly inside the open disk
`B(1, 1/2)` away from the branch cut of `Complex.log` and handles `1 + ΔX_s = 0` cleanly;
guarding pathwise on local square-summability of jumps ensures càdlàg paths on every `ω`. -/
noncomputable def doleansDadeExpComplex (X : ℝ≥0 → Ω → ℂ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P] (t : ℝ≥0) (ω : Ω) : ℂ :=
  if ∀ u : ℝ≥0, Summable (fun s : Set.Iic u ↦ ‖Δ (X · ω) s.1‖ ^ 2) then
    Complex.exp (X t ω - X 0 ω - (1 / 2 : ℂ) * complexContQuadVar X 𝓕 P t ω) *
      (∏ᶠ s : ℝ≥0,
        if s ≤ t ∧ (1 / 2 : ℝ) < ‖Δ (X · ω) s‖
          then (1 + Δ (X · ω) s) * Complex.exp (-Δ (X · ω) s) else 1) *
      Complex.exp (∑' s : {s : Set.Iic t // ‖Δ (X · ω) s.1‖ ≤ 1 / 2},
        (Complex.log (1 + Δ (X · ω) s.1.1) - Δ (X · ω) s.1.1))
  else 1

variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- §4.1. **Doléans-Dade exponential theorem (real)** (Jacod–Shiryaev Theorem I.4.61):
for a real semimartingale `X` with `X 0 = 0`, `Y = ℰ(X)` is the unique (up to indistinguishability)
càdlàg semimartingale solving `Y = 1 + Y₋ ● X`. Moreover: (a) if `X` has finite variation, so has
`ℰ(X)`; (b) if `X` is a local martingale, so is `ℰ(X)`; (c) with `T = inf {t | ΔX_t = −1}`,
`ℰ(X) ≠ 0` on `[[0, T[[`, `ℰ(X)₋ ≠ 0` on `[[0, T]]`, and `ℰ(X) = 0` on `[[T, ∞[[` a.s.; and if
`ΔX > −1` everywhere, `ℰ(X) > 0` and `ℰ(X)₋ > 0` everywhere a.s. -/
theorem doleansDadeExpReal_spec {X : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale X 𝓕 P)
    (hX0 : ∀ ω, X 0 ω = 0) :
    let E := doleansDadeExpReal X 𝓕 P
    let T := hittingAfter (fun t ω ↦ Δ (X · ω) t) {-1} 0
    IsSemimartingale E 𝓕 P ∧
      (∀ᵐ ω ∂P, ∀ t, E t ω =
        1 + semimartIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (leftLimProcess E) X 𝓕 P t ω) ∧
      (∀ Y : ℝ≥0 → Ω → ℝ, IsSemimartingale Y 𝓕 P →
        (∀ᵐ ω ∂P, ∀ t, Y t ω =
          1 + semimartIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (leftLimProcess Y) X 𝓕 P t ω) →
        ∀ᵐ ω ∂P, ∀ t, Y t ω = E t ω) ∧
      (HasFiniteVariation X → HasFiniteVariation E) ∧
      (IsLocalMartingale X 𝓕 P → IsLocalMartingale E 𝓕 P) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        ((t : WithTop ℝ≥0) < T ω → E t ω ≠ 0) ∧
        ((t : WithTop ℝ≥0) ≤ T ω → leftLimProcess E t ω ≠ 0) ∧
        (T ω ≤ (t : WithTop ℝ≥0) → E t ω = 0)) ∧
      ((∀ ω t, -1 < Δ (X · ω) t) →
        ∀ᵐ ω ∂P, ∀ t, 0 < E t ω ∧ 0 < leftLimProcess E t ω) := by
  sorry

/-- §4.1. **Doléans-Dade exponential theorem (complex)** (Jacod–Shiryaev Theorem I.4.61 and
I.4.63): for a complex semimartingale `X` with `X 0 = 0`, `Y = ℰ(X)` is the unique complex
semimartingale solving `Y = 1 + Y₋ ● X`. Moreover: (a) if `X` has finite variation, so has `ℰ(X)`;
(b) if `X` is a complex local martingale, so is `ℰ(X)`; (c) with `T = inf {t | ΔX_t = −1}`,
`ℰ(X) ≠ 0` on `[[0, T[[`, `ℰ(X)₋ ≠ 0` on `[[0, T]]`, and `ℰ(X) = 0` on `[[T, ∞[[` a.s. -/
theorem doleansDadeExpComplex_spec {X : ℝ≥0 → Ω → ℂ} (hX : IsComplexSemimartingale X 𝓕 P)
    (hX0 : ∀ ω, X 0 ω = 0) :
    let E := doleansDadeExpComplex X 𝓕 P
    let T := hittingAfter (fun t ω ↦ Δ (X · ω) t) {-1} 0
    IsComplexSemimartingale E 𝓕 P ∧
      (∀ᵐ ω ∂P, ∀ t, E t ω =
        1 + complexSemimartIntegral (leftLimProcess E) X 𝓕 P t ω) ∧
      (∀ Y : ℝ≥0 → Ω → ℂ, IsComplexSemimartingale Y 𝓕 P →
        (∀ᵐ ω ∂P, ∀ t, Y t ω = 1 + complexSemimartIntegral (leftLimProcess Y) X 𝓕 P t ω) →
        ∀ᵐ ω ∂P, ∀ t, Y t ω = E t ω) ∧
      (HasFiniteVariation X → HasFiniteVariation E) ∧
      (IsComplexLocalMartingale X 𝓕 P → IsComplexLocalMartingale E 𝓕 P) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        ((t : WithTop ℝ≥0) < T ω → E t ω ≠ 0) ∧
        ((t : WithTop ℝ≥0) ≤ T ω → leftLimProcess E t ω ≠ 0) ∧
        (T ω ≤ (t : WithTop ℝ≥0) → E t ω = 0)) := by
  sorry

end DoleansDade

/-! ### §4.2 Exponential and bounded-`C²` characterizations of characteristics -/

section ExponentialCharacterization

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}

/-- §4.2. The `d`-dimensional Lévy–Khintchine exponent associated to `(b, c, F)` and truncation `h`
(Jacod–Shiryaev II.2.45): `ψ(u) = i⟪u, b⟫ − ½ uᵀ c u + ∫ (e^{i⟪u, x⟫} − 1 − i⟪u, h(x)⟫) F(dx)`.
-/
noncomputable def levyKhintchineExponent (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (c : Matrix (Fin d) (Fin d) ℝ)
    (F : Measure (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.I * (⟪u, b⟫ : ℂ) -
    (1 / 2 : ℂ) * ((∑ i, ∑ j, u i * c i j * u j : ℝ) : ℂ) +
    ∫ x, (Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1 - Complex.I * (⟪u, h x⟫ : ℂ)) ∂F

/-- §4.2. **Uniqueness of the `d`-dimensional Lévy–Khintchine representation** (Jacod–Shiryaev
Lemma II.2.44). -/
theorem levyKhintchineExponent_injective
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {b b' : EuclideanSpace ℝ (Fin d)} {c c' : Matrix (Fin d) (Fin d) ℝ}
    {F F' : Measure (EuclideanSpace ℝ (Fin d))}
    (hc : c.PosSemidef) (hc' : c'.PosSemidef)
    (hF0 : F {0} = 0) (hF'0 : F' {0} = 0)
    (hF : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂F < ∞)
    (hF' : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂F' < ∞)
    (heq : ∀ u, levyKhintchineExponent h b c F u = levyKhintchineExponent h b' c' F' u) :
    b = b' ∧ c = c' ∧ F = F' := by
  sorry

/-- §4.2. The complex predictable finite-variation Fourier cumulant process `A(u)`
(Jacod–Shiryaev II.2.40):
`A(u)_t = i⟪u, B_t⟫ − ½ uᵀ C_t u + ((e^{i⟪u, x⟫} − 1 − i⟪u, h(x)⟫) * ν)_t`. -/
noncomputable def characteristicCumulant
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) : ℂ :=
  Complex.I * (⟪u, B t ω⟫ : ℂ) -
    (1 / 2 : ℂ) * ((∑ i, ∑ j, u i * C t ω i j * u j : ℝ) : ℂ) +
    integralRandomMeasure ν
      (fun _ _ x ↦ Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) - 1 - Complex.I * (⟪u, h x⟫ : ℂ))
      t ω

/-- §4.2. The bounded-`C²` integro-differential drift term associated to `(B, C, ν)` and `f`
(Jacod–Shiryaev II.2.43):
`∑_j ∂_j f(X₋) ● B^j + ½ ∑_{j,k} ∂_{jk} f(X₋) ● C^{jk} + (f(X₋ + x) − f(X₋) − Df(X₋)(h(x))) * ν`.
-/
noncomputable def characteristicOperatorProcess
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  stieltjesIntegral (ContinuousLinearMap.apply ℝ ℝ).flip
      (fun s ↦ fderiv ℝ f (leftLimProcess X s ω)) (B · ω) t +
    (1 / 2 : ℝ) * ∑ j, ∑ k,
      stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
        (fun s ↦ fderiv ℝ (fderiv ℝ f) (leftLimProcess X s ω)
          (EuclideanSpace.single j 1) (EuclideanSpace.single k 1))
        (fun s ↦ C s ω j k) t +
    integralRandomMeasure ν
      (fun s ω x ↦ f (leftLimProcess X s ω + x) - f (leftLimProcess X s ω) -
        fderiv ℝ f (leftLimProcess X s ω) (h x)) t ω

/-- §4.2. A complex process `M` is a **local martingale on `[[0, T[[`** (Jacod–Shiryaev
Definition II.2.46) if `T` is a predictable time announced by a sequence `τ` such that each
stopped process `M^{τ_n}` is a complex local martingale. -/
def IsLocalMartingaleOnIco (M : ℝ≥0 → Ω → ℂ) (T : Ω → WithTop ℝ≥0)
    (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) : Prop :=
  IsPredictableTime 𝓕 T ∧
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsAnnouncingSequence 𝓕 τ T ∧
      ∀ n, IsComplexLocalMartingale (stoppedProcess M (τ n)) 𝓕 P

variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- §4.2. **Exponential and bounded-`C²` characterization of characteristics** (Jacod–Shiryaev
Theorem II.2.42): for an adapted càdlàg `X` and an admissible candidate triplet `(B, C, ν)`,
`(a)` `X` is a semimartingale with characteristics `(B, C, ν)`,
`(b)` for every `u ∈ ℝ^d`, `e^{i⟪u, X⟫} − e^{i⟪u, X_0⟫} − (e^{i⟪u, X₋⟫} ● A(u))` is a complex
local martingale, and
`(c)` for every bounded `C²` function `f` with bounded first and second derivatives,
`f(X) − f(X_0) − L_{B,C,ν} f(X₋)` is a local martingale,
are mutually equivalent. -/
theorem isCharacteristics_tfae
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hadm : IsAdmissibleTriplet 𝓕 h B C ν) :
    List.TFAE
      [IsCharacteristics 𝓕 P h X B C ν,
       ∀ u : EuclideanSpace ℝ (Fin d),
         IsComplexLocalMartingale
           (fun t ω ↦
             Complex.exp (Complex.I * (⟪u, X t ω⟫ : ℂ)) -
               Complex.exp (Complex.I * (⟪u, X 0 ω⟫ : ℂ)) -
               complexSemimartIntegral
                 (fun s ω ↦ Complex.exp (Complex.I * (⟪u, leftLimProcess X s ω⟫ : ℂ)))
                 (characteristicCumulant h B C ν u) 𝓕 P t ω) 𝓕 P,
       ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 f →
         Bornology.IsBounded (Set.range f) →
         Bornology.IsBounded (Set.range (fderiv ℝ f)) →
         Bornology.IsBounded (Set.range (fderiv ℝ (fderiv ℝ f))) →
         IsLocalMartingale
           (fun t ω ↦ f (X t ω) - f (X 0 ω) -
             characteristicOperatorProcess h B C ν X f t ω) 𝓕 P] := by
  sorry

/-- §4.2. **Quotient exponential local martingale on `[[0, T(u)[[` and non-vanishing equivalence**
(Jacod–Shiryaev Theorem II.2.47 and Corollary II.2.48): with `G(u) = ℰ(A(u))` and
`T(u) = inf {t | ΔA(u)_t = −1}`, `e^{i⟪u, X⟫} / G(u)` is a local martingale on `[[0, T(u)[[`;
when `ΔA(u) ≠ −1` identically for all `u`, `e^{i⟪u, X⟫} / G(u) ∈ ℳ_loc` for all `u` is
equivalent to `X` having characteristics `(B, C, ν)`. -/
theorem isCharacteristics_exponential_quotient
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hadm : IsAdmissibleTriplet 𝓕 h B C ν) :
    (IsCharacteristics 𝓕 P h X B C ν →
      ∀ u : EuclideanSpace ℝ (Fin d),
        let G := doleansDadeExpComplex (characteristicCumulant h B C ν u) 𝓕 P
        let T := hittingAfter (fun t ω ↦ Δ (characteristicCumulant h B C ν u · ω) t) {-1} 0
        IsLocalMartingaleOnIco
          (fun t ω ↦ Complex.exp (Complex.I * (⟪u, X t ω⟫ : ℂ)) / G t ω) T 𝓕 P) ∧
    ((∀ u t ω, Δ (characteristicCumulant h B C ν u · ω) t ≠ -1) →
      (IsCharacteristics 𝓕 P h X B C ν ↔
        ∀ u : EuclideanSpace ℝ (Fin d),
          IsComplexLocalMartingale
            (fun t ω ↦ Complex.exp (Complex.I * (⟪u, X t ω⟫ : ℂ)) /
              doleansDadeExpComplex (characteristicCumulant h B C ν u) 𝓕 P t ω) 𝓕 P)) := by
  sorry

/-- §4.2. **Conditional characteristic function of a jump at a predictable time**
(Jacod–Shiryaev Lemma II.2.54): `E[e^{i⟪u, ΔX_T⟫} | 𝓕_{T-}] = 1 + ΔA(u)_T` on `{T < ∞}`. -/
theorem IsCharacteristics.condExp_exp_jumpAt
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hchar : IsCharacteristics 𝓕 P h X B C ν) (hadm : IsAdmissibleTriplet 𝓕 h B C ν)
    (u : EuclideanSpace ℝ (Fin d)) {T : Ω → WithTop ℝ≥0} (hT : IsPredictableTime 𝓕 T) :
    P[{ω | T ω ≠ ⊤}.indicator
        (fun ω ↦ Complex.exp (Complex.I * (⟪u, jumpAt X T ω⟫ : ℂ))) |
        leftMeasurableSpace 𝓕 T] =ᵐ[P]
      {ω | T ω ≠ ⊤}.indicator
        (stoppedValue (fun t ω ↦ 1 + Δ (characteristicCumulant h B C ν u · ω) t) T) := by
  sorry

end ExponentialCharacterization

/-! ### §4.3 Time-changed discrete semimartingales, one-point, and empirical processes -/

/-- Helper: `𝓕.nullAugment P` is complete with respect to `P.completion`. -/
scoped instance isComplete_nullAugment {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} :
    (𝓕.nullAugment P).IsComplete P.completion where
  measurableSet_of_null _ hs t := 𝓕.measurableSet_nullAugment_of_null P t hs

/-- Helper: `P.completion` is a finite measure when `P` is. -/
scoped instance isFiniteMeasure_completion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] :
    @IsFiniteMeasure Ω (eventuallyMeasurableSpace mΩ (ae P)) P.completion where
  measure_univ_lt_top := by change P Set.univ < ∞; exact measure_lt_top P Set.univ

section DiscreteExamples

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}

/-- §4.3. A **discrete-to-continuous change of time** on a discrete filtration `𝓖` (Jacod–Shiryaev
Definition II.3.5): each `σ t` is a finite `𝓖`-stopping time, `σ 0 = 0`, and every path is
nondecreasing, right-continuous, with jumps of size at most `1`. -/
structure IsTimeChange (𝓖 : Filtration ℕ mΩ) (σ : ℝ≥0 → Ω → ℕ) : Prop where
  isStoppingTime : ∀ t : ℝ≥0, IsStoppingTime 𝓖 (fun ω ↦ (σ t ω : WithTop ℕ))
  zero : ∀ ω, σ 0 ω = 0
  monotone : ∀ ω, Monotone (σ · ω)
  isRightContinuous : ∀ ω, IsRightContinuous (σ · ω)
  unit_jumps : ∀ ω t, σ t ω ≤ Function.leftLim (σ · ω) t + 1

/-- §4.3. The time-changed continuous-time filtration `𝓕_t = 𝓖_{σ_t}` (Jacod–Shiryaev II.3.6). -/
def timeChangedFiltration (𝓖 : Filtration ℕ mΩ) (σ : ℝ≥0 → Ω → ℕ) (hσ : IsTimeChange 𝓖 σ) :
    Filtration ℝ≥0 mΩ where
  seq t := (hσ.isStoppingTime t).measurableSpace
  mono' s t hst := (hσ.isStoppingTime s).measurableSpace_mono (hσ.isStoppingTime t)
    (fun ω ↦ WithTop.coe_le_coe.mpr (hσ.monotone ω hst))
  le' t := (hσ.isStoppingTime t).measurableSpace_le

/-- §4.3. The time-changed partial-sum process `Y_t = ∑_{1 ≤ k ≤ σ_t} U_k` (Jacod–Shiryaev
II.3.9). -/
noncomputable def timeChangedPartialSum (σ : ℝ≥0 → Ω → ℕ)
    (U : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ∑ k ∈ Finset.Icc 1 (σ t ω), U k ω

/-- §4.3. **Characteristics of a time-changed discrete process** (Jacod–Shiryaev Theorem II.3.11):
for a time change `σ` with `timeChangedFiltration 𝓖 σ hσ` right-continuous and a `𝓖`-adapted
increment sequence `U`, `Y_t = ∑_{1 ≤ k ≤ σ_t} U_k` is a semimartingale on the completed basis
with `C = 0`, first characteristic `B_t = ∑_{1 ≤ k ≤ σ_t} E[h(U_k) | 𝓖_{k−1}]`, and third
characteristic `ν([0, t] × g) = ∑_{1 ≤ k ≤ σ_t} E[g(U_k) 1_{U_k ≠ 0} | 𝓖_{k−1}]`. -/
theorem timeChangedPartialSum_characteristics {𝓖 : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hh : IsTruncationFunction h) {σ : ℝ≥0 → Ω → ℕ} (hσ : IsTimeChange 𝓖 σ)
    [(timeChangedFiltration 𝓖 σ hσ).IsRightContinuous]
    {U : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hU : ∀ k, StronglyMeasurable[𝓖 k] (U k)) :
    let 𝓕 := (timeChangedFiltration 𝓖 σ hσ).nullAugment P
    let Y : ℝ≥0 → NullMeasurableSpace Ω P → EuclideanSpace ℝ (Fin d) :=
      fun t ω ↦ timeChangedPartialSum σ U t ω
    ∃ (B : ℝ≥0 → NullMeasurableSpace Ω P → EuclideanSpace ℝ (Fin d))
      (ν : NullMeasurableSpace Ω P → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))),
      IsCharacteristics 𝓕 P.completion h Y B 0 ν ∧
      (∀ᵐ ω ∂P, ∀ t, B t ω = ∑ k ∈ Finset.Icc 1 (σ t ω), P[fun ω' ↦ h (U k ω') | 𝓖 (k - 1)] ω) ∧
      ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, IsVanishingNearZero g →
        ∀ᵐ ω ∂P, ∀ t,
          integralRandomMeasure ν (fun _ _ x ↦ g x) t ω =
            ∑ k ∈ Finset.Icc 1 (σ t ω),
              P[fun ω' ↦ if U k ω' = 0 then 0 else g (U k ω') | 𝓖 (k - 1)] ω := by
  sorry

/-- §4.3. The **one-point process** `N_t = 1_{T ≤ t}` associated to a positive random time `T`
(Jacod–Shiryaev §II.3c). -/
noncomputable def onePointProcess (T : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if T ω ≤ (t : WithTop ℝ≥0) then 1 else 0

/-- §4.3. The **cumulative hazard function** `α(t) = ∫_{(0, t]} F([s, ∞])⁻¹ F(ds)` of a law `F`
on `WithTop ℝ≥0` (Jacod–Shiryaev II.3.25). -/
noncomputable def cumulativeHazard (F : Measure (WithTop ℝ≥0)) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ioc (0 : WithTop ℝ≥0) (t : WithTop ℝ≥0), (F (Set.Ici s))⁻¹ ∂F

/-- §4.3. **Compensator of a one-point process** (Jacod–Shiryaev Theorem II.3.26): in its completed
natural filtration, `N_t = 1_{T ≤ t}` admits a predictable compensator `A` agreeing almost surely
for all `t` with the finite-valued cumulative hazard `α(t ∧ T)`. -/
theorem onePointProcess_compensator {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → WithTop ℝ≥0} (hT_meas : Measurable T) (hT_pos : ∀ ω, (0 : WithTop ℝ≥0) < T ω) :
    have hN_meas : ∀ t, StronglyMeasurable (onePointProcess T t) := fun t ↦ by
      unfold onePointProcess
      exact (stronglyMeasurable_const.ite (measurableSet_le hT_meas measurable_const)
        stronglyMeasurable_const)
    let 𝓕 := ((Filtration.natural (onePointProcess T) hN_meas).rightCont).nullAugment P
    let N : ℝ≥0 → NullMeasurableSpace Ω P → ℝ := fun t ω ↦ onePointProcess T t ω
    ∃ A : ℝ≥0 → NullMeasurableSpace Ω P → ℝ,
      IsPredictableCompensator N A 𝓕 P.completion ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        (if h : T ω = ⊤ then cumulativeHazard (P.map T) t
          else cumulativeHazard (P.map T) (min t ((T ω).untop h))) < ∞ ∧
        A t ω =
          (if h : T ω = ⊤ then (cumulativeHazard (P.map T) t).toReal
            else (cumulativeHazard (P.map T) (min t ((T ω).untop h))).toReal) := by
  sorry

/-- §4.3. **Compensator and characteristics of the empirical process** (Jacod–Shiryaev Propositions
II.3.32 and II.3.36): for i.i.d. positive variables `Z_1, …, Z_n` with continuous distribution `G`
having density `g` with respect to `nnvolume`, the empirical counting process
`Y^n_t = ∑_i 1_{Z_i ≤ t}` admits a compensator `A^n` agreeing almost surely with
`∫_{(0, t]} (n − Y^n_{s−}) g(s) / G([s, ∞)) ds` in its completed natural filtration, and the
normalized centered empirical process `V^n_t = n^{-1/2}(Y^n_t − n G((0, t]))` has characteristics
`(B^n, 0, ν^n)` agreeing almost surely with `B^n_t = −∫_{(0, t]} V^n_{s−} g(s) / G([s, ∞)) ds` and
`ν^n(dt, dx) = (n − Y^n_{t−}) (g(t) / G([t, ∞))) dt ⊗ δ_{n^{-1/2}}(dx)` relative to any
truncation function agreeing with `id` on `[−1, 1]`. -/
theorem empiricalProcess_characteristics {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {Z : Fin n → Ω → ℝ≥0} (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_indep : iIndepFun Z P) {G : Measure ℝ≥0} [IsProbabilityMeasure G] {g : ℝ≥0 → ℝ≥0∞}
    (hg : Measurable g) (hG : G = nnvolume.withDensity g) (hZ_law : ∀ i, HasLaw (Z i) G P)
    (hZ_pos : ∀ i ω, 0 < Z i ω)
    {h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} (hh : IsTruncationFunction h)
    (hh1 : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ≤ 1 → h x = x) :
    let Yn : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ i : Fin n, if Z i ω ≤ t then (1 : ℝ) else 0
    have hYn_meas : ∀ t, StronglyMeasurable (Yn t) := fun t ↦
      Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        stronglyMeasurable_const.ite (measurableSet_le (hZ_meas i) measurable_const)
          stronglyMeasurable_const
    let 𝓕 := ((Filtration.natural Yn hYn_meas).rightCont).nullAugment P
    let Y : ℝ≥0 → NullMeasurableSpace Ω P → ℝ := fun t ω ↦ Yn t ω
    let Vn : ℝ≥0 → NullMeasurableSpace Ω P → EuclideanSpace ℝ (Fin 1) := fun t ω ↦
      WithLp.toLp 2 fun _ ↦
        (Real.sqrt n)⁻¹ * (Yn t ω - (n : ℝ) * (G (Set.Ioc 0 t)).toReal)
    ∃ (An : ℝ≥0 → NullMeasurableSpace Ω P → ℝ)
      (Bn : ℝ≥0 → NullMeasurableSpace Ω P → EuclideanSpace ℝ (Fin 1))
      (νn : NullMeasurableSpace Ω P → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin 1))),
      IsPredictableCompensator Y An 𝓕 P.completion ∧
      IsCharacteristics 𝓕 P.completion h Vn Bn 0 νn ∧
      (∀ᵐ ω ∂P, ∀ t,
        An t ω = ∫ s in Set.Ioc 0 t,
          ((n : ℝ) - leftLimProcess Y s ω) * (g s).toReal / (G (Set.Ici s)).toReal ∂nnvolume) ∧
      (∀ᵐ ω ∂P, ∀ t,
        Bn t ω = WithLp.toLp 2 fun _ ↦
          -∫ s in Set.Ioc 0 t,
            leftLimProcess (fun r ω' ↦ Vn r ω' 0) s ω * (g s).toReal / (G (Set.Ici s)).toReal
            ∂nnvolume) ∧
      (∀ᵐ ω ∂P,
        νn ω = (nnvolume.withDensity fun s ↦
          ENNReal.ofReal (((n : ℝ) - leftLimProcess Y s ω) * (g s).toReal /
            (G (Set.Ici s)).toReal)).prod
          (Measure.dirac (WithLp.toLp 2 fun _ ↦ (Real.sqrt n)⁻¹))) := by
  sorry

end DiscreteExamples

/-! ## Layer 5: PII, extended Poisson, Gaussian, and conditional PII -/

/-! ### §5.1 Watanabe's characterization of extended Poisson random measures and processes -/

section Watanabe

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]

/-- §5.1. A **point process** relative to `𝓕` (Jacod–Shiryaev I.3.26): an adapted càdlàg
nondecreasing `ℕ`-valued (cast to `ℝ`) process starting at `0` with jumps of size `0` or `1`. -/
structure IsPointProcess (𝓕 : Filtration ℝ≥0 mΩ) (N : ℝ≥0 → Ω → ℝ) : Prop where
  stronglyAdapted : StronglyAdapted 𝓕 N
  isCadlag : ∀ ω, IsCadlag (N · ω)
  monotone : ∀ ω, Monotone (N · ω)
  zero : ∀ ω, N 0 ω = 0
  nat_valued : ∀ ω t, ∃ n : ℕ, N t ω = n
  unit_jumps : ∀ ω t, Δ (N · ω) t = 0 ∨ Δ (N · ω) t = 1

/-- §5.1. An **extended Poisson process** relative to `𝓕` with deterministic intensity `A`
(Jacod–Shiryaev II.4.5): a point process whose future increments `N t − N s` are independent of
`𝓕 s` and have mean `A t − A s`. -/
structure IsExtendedPoissonProcess (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (N : ℝ≥0 → Ω → ℝ) (A : ℝ≥0 → ℝ) : Prop where
  isPointProcess : IsPointProcess 𝓕 N
  A_monotone : Monotone A
  A_rc : IsRightContinuous A
  A_zero : A 0 = 0
  indep_increments : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω ↦ N t ω - N s ω) inferInstance) (𝓕 s) P
  integrable : ∀ t, Integrable (N t) P
  mean_eq : ∀ t, ∫ ω, N t ω ∂P = A t

variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- §5.1. **Watanabe's characterization of extended Poisson random measures** (Jacod–Shiryaev
Theorem II.4.8): an integer-valued random measure `μ` on `ℝ≥0 × E` is an extended Poisson random
measure with deterministic σ-finite intensity `m` iff `m` is the compensator of `μ`. Moreover,
when `m({t} × E) = 0` for all `t`, `μ` is a Poisson random measure (`IsPoissonRandomMeasure`) of
intensity `m`. -/
theorem watanabe_randomMeasure [StandardBorelSpace E] [Nonempty E]
    {μ : Ω → Measure (ℝ≥0 × E)} (hμ : IsIntegerValuedRandomMeasure 𝓕 P μ)
    {m : Measure (ℝ≥0 × E)} [SigmaFinite m] (hm0 : m ({0} ×ˢ Set.univ) = 0) :
    (IsExtendedPoissonRandomMeasure 𝓕 P μ m ↔ IsRandomMeasureCompensator 𝓕 P μ (fun _ ↦ m)) ∧
      (IsExtendedPoissonRandomMeasure 𝓕 P μ m → (∀ t : ℝ≥0, m ({t} ×ˢ Set.univ) = 0) →
        IsPoissonRandomMeasure P μ m) := by
  sorry

/-- §5.1. **Watanabe's characterization of extended Poisson processes** (Jacod–Shiryaev Theorem
II.4.5): a point process `N` is an extended Poisson process with deterministic intensity `A` iff
`N − A` is a local martingale. When `A t = α * t`, `N` is a homogeneous filtered Poisson process
(`IsFilteredPoissonProcess 𝓕 α N P`). -/
theorem watanabe_pointProcess {N : ℝ≥0 → Ω → ℝ} (hN : IsPointProcess 𝓕 N)
    {A : ℝ≥0 → ℝ} (hA_mono : Monotone A) (hA_rc : IsRightContinuous A) (hA0 : A 0 = 0) :
    (IsExtendedPoissonProcess 𝓕 P N A ↔
      IsLocalMartingale (fun t ω ↦ N t ω - A t) 𝓕 P) ∧
    (∀ α : ℝ≥0, IsExtendedPoissonProcess 𝓕 P N (fun t ↦ (α : ℝ) * (t : ℝ)) →
      IsFilteredPoissonProcess 𝓕 α N P) := by
  sorry

end Watanabe

/-! ### §5.2 PII-semimartingales, inhomogeneous Lévy–Khintchine formula, and law uniqueness -/

section PIISemimartingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}

/-- §5.2. A `d`-dimensional **process with independent increments** relative to `𝓕` (`PII`,
Jacod–Shiryaev Definition II.4.1): adapted càdlàg process with `X 0 = 0` a.s. whose increments
`X t − X s` are independent of `𝓕 s` for all `s ≤ t`. -/
structure IsFilteredPII (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop where
  stronglyAdapted : StronglyAdapted 𝓕 X
  isCadlag : ∀ ω, IsCadlag (X · ω)
  ae_zero : ∀ᵐ ω ∂P, X 0 ω = 0
  indep_increments : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance) (𝓕 s) P

/-- §5.2. A `d`-dimensional **process with stationary independent increments** relative to `𝓕`
(`PIIS`, Jacod–Shiryaev Definition II.4.1). -/
structure IsFilteredPIIS (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop extends IsFilteredPII 𝓕 P X where
  stationary : ∀ s t : ℝ≥0, IdentDistrib (fun ω ↦ X (s + t) ω - X s ω) (X t) P P

/-- §5.2. The **inhomogeneous Lévy–Khintchine characteristic function formula** (Jacod–Shiryaev
eq. II.4.16) on `(s, t]` for a deterministic triplet `(B, C, ν)` relative to truncation `h`:
`exp(i⟪u, B_t − B_s⟫ − ½ uᵀ(C_t − C_s)u + ∫_{(s, t] × ℝ^d} 1_{J^c}(r)(e^{i⟪u, x⟫} − 1 − i⟪u, h(x)⟫) ν(dr, dx))`
`× ∏'_{s < r ≤ t, r ∈ J} (e^{−i⟪u, ΔB_r⟫} (1 + ∫ (e^{i⟪u, x⟫} − 1) ν({r} × dx)))`. -/
noncomputable def piiCharFunFormula (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (C : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ)
    (ν : Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) (s t : ℝ≥0) : ℂ :=
  let J : Set ℝ≥0 := {r | 0 < ν ({r} ×ˢ Set.univ)}
  Complex.exp
      (Complex.I * (⟪u, B t - B s⟫ : ℂ) -
        (1 / 2 : ℂ) * ((∑ i, ∑ j, u i * (C t i j - C s i j) * u j : ℝ) : ℂ) +
        ∫ p in (Set.Ioc s t ∩ Jᶜ) ×ˢ Set.univ,
          (Complex.exp (Complex.I * (⟪u, p.2⟫ : ℂ)) - 1 - Complex.I * (⟪u, h p.2⟫ : ℂ))
          ∂ν) *
    ∏' r : {r : ℝ≥0 // s < r ∧ r ≤ t ∧ r ∈ J},
      Complex.exp (-Complex.I * (⟪u, Δ B r.1⟫ : ℂ)) *
        (1 + ∫ p in ({r.1} ×ˢ Set.univ),
          (Complex.exp (Complex.I * (⟪u, p.2⟫ : ℂ)) - 1) ∂ν)

variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- §5.2. **Semimartingale criterion for a PII** (Jacod–Shiryaev Theorem II.4.14): a filtered PII
`X` is a semimartingale iff `t ↦ E[e^{i⟪u, X_t⟫}]` has locally bounded variation on `ℝ≥0` for
every `u ∈ ℝ^d`. -/
theorem IsFilteredPII.isSemimartingale_iff {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsFilteredPII 𝓕 P X) :
    IsSemimartingale X 𝓕 P ↔
      ∀ u : EuclideanSpace ℝ (Fin d),
        LocallyBoundedVariationOn
          (fun t : ℝ≥0 ↦ ∫ ω, Complex.exp (Complex.I * (⟪u, X t ω⟫ : ℂ)) ∂P) Set.univ := by
  sorry

/-- §5.2. **Characterization of PII-semimartingales and inhomogeneous Lévy–Khintchine formula**
(Jacod–Shiryaev Theorem II.4.15): a semimartingale `X` with `X 0 = 0` a.s. is a filtered PII iff
it admits a deterministic version `(B, C, ν)` of its characteristics, in which case
`E[e^{i⟪u, X_t − X_s⟫}]` is given by `piiCharFunFormula h B C ν u s t` for all `s ≤ t`, `u`. -/
theorem isFilteredPII_iff_exists_deterministic_characteristics
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsSemimartingale X 𝓕 P)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) :
    IsFilteredPII 𝓕 P X ↔
      ∃ (B : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (C : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ)
        (ν : Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))),
        IsAdmissibleTriplet 𝓕 h (fun t _ ↦ B t) (fun t _ ↦ C t) (fun _ ↦ ν) ∧
        IsCharacteristics 𝓕 P h X (fun t _ ↦ B t) (fun t _ ↦ C t) (fun _ ↦ ν) ∧
        ∀ s t, s ≤ t → ∀ u : EuclideanSpace ℝ (Fin d),
          ∫ ω, Complex.exp (Complex.I * (⟪u, X t ω - X s ω⟫ : ℂ)) ∂P =
            piiCharFunFormula h B C ν u s t := by
  sorry

/-- §5.2. **Characteristics of `d`-dimensional PIIS (Lévy processes)** (Jacod–Shiryaev Corollary
II.4.19): `X` is a filtered PIIS iff it is a semimartingale with deterministic linear
characteristics `B_t = t • b`, `C_t = t • c`, `ν = nnvolume.prod F`, and in that case
`E[e^{i⟪u, X_t⟫}] = exp(t · levyKhintchineExponent h b c F u)`. -/
theorem isFilteredPIIS_iff_linear_characteristics
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) :
    IsFilteredPIIS 𝓕 P X ↔
      ∃ (b : EuclideanSpace ℝ (Fin d)) (c : Matrix (Fin d) (Fin d) ℝ)
        (F : Measure (EuclideanSpace ℝ (Fin d))),
        c.PosSemidef ∧ F {0} = 0 ∧
        (∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂F < ∞) ∧
        IsCharacteristics 𝓕 P h X (fun t _ ↦ (t : ℝ) • b) (fun t _ ↦ (t : ℝ) • c)
          (fun _ ↦ nnvolume.prod F) ∧
        ∀ (t : ℝ≥0) (u : EuclideanSpace ℝ (Fin d)),
          ∫ ω, Complex.exp (Complex.I * (⟪u, X t ω⟫ : ℂ)) ∂P =
            Complex.exp ((t : ℂ) * levyKhintchineExponent h b c F u) := by
  sorry

/-- §5.2. **1D bridge to Tau Ceti's `IsLevyProcess` and `HasLevyTriplet`**: for a 1D filtered
PIIS `X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)` with linear characteristics `(b, c, F)` relative to
`standardTruncation 1`, the scalar coordinate `t ↦ X t ω 0` is a `TauCeti.IsLevyProcess` whose
time-`1` law has `TauCeti.LevyTriplet` `(b 0, c 0 0, F.map (· 0))`. -/
theorem isFilteredPIIS_bridge_isLevyProcess
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} (hX : IsFilteredPIIS 𝓕 P X)
    {b : EuclideanSpace ℝ (Fin 1)} {c : Matrix (Fin 1) (Fin 1) ℝ}
    {F : Measure (EuclideanSpace ℝ (Fin 1))}
    (hc : c.PosSemidef) (hF0 : F {0} = 0)
    (hF : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂F < ∞)
    (hchar : IsCharacteristics 𝓕 P (standardTruncation 1) X
      (fun t _ ↦ (t : ℝ) • b) (fun t _ ↦ (t : ℝ) • c) (fun _ ↦ nnvolume.prod F)) :
    IsLevyProcess (fun t ω ↦ X t ω 0) P ∧
      ∃ T : LevyTriplet,
        T.drift = b 0 ∧ (T.gaussVar : ℝ) = c 0 0 ∧
        T.levyMeasure = F.map (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ∧
        HasLevyTriplet (P.map (fun ω ↦ X 1 ω 0)) T := by
  sorry

/-- §5.2. **Inhomogeneous Wiener / continuous filtered Gaussian martingale characterization**
(Jacod–Shiryaev Theorem II.4.4): a continuous adapted process `X` with `X 0 = 0` a.s. is a
continuous filtered Gaussian PII-martingale (`IsFilteredPII 𝓕 P X ∧ IsGaussianProcess X P ∧
Martingale X 𝓕 P`) iff `X` is a local martingale whose predictable covariation `⟨X^i, X^j⟩` is a
deterministic continuous matrix function `C`. -/
theorem continuous_gaussianMartingale_iff
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : StronglyAdapted 𝓕 X)
    (hX_cont : ∀ ω, Continuous (X · ω)) (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) :
    (IsFilteredPII 𝓕 P X ∧ IsGaussianProcess X P ∧ Martingale X 𝓕 P) ↔
      (IsLocalMartingale X 𝓕 P ∧
        ∃ C : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ,
          Continuous C ∧ C 0 = 0 ∧ (∀ s t, s ≤ t → (C t - C s).PosSemidef) ∧
          ∀ i j, ∀ᵐ ω ∂P, ∀ t,
            predQuadCovariation (fun s ω ↦ X s ω i) (fun s ω ↦ X s ω j) P 𝓕 t ω = C t i j) := by
  sorry

/-- §5.2. **Structure of Gaussian martingales with fixed discontinuities** (Jacod–Shiryaev
Theorem II.4.36): for any càdlàg `d`-dimensional Gaussian martingale `X` (`IsGaussianProcess X P ∧
Martingale X 𝓕 P`) with `X 0 = 0` a.s. and covariance function `c(t)_{ij} = E[X_t^i X_t^j]`, let
`J = {t > 0 | Δc(t) ≠ 0}` and let `K_s` (`s ∈ J`) be the centered Gaussian law with covariance
`Δc(s)`. On its completed right-continuous natural filtration `𝒢`, `X` is a PII with
characteristics (4.37): `B_t = ∑_{s ≤ t, s ∈ J} ∫ h(x) K_s(dx)`,
`C_t = c(t) − ∑_{s ≤ t, s ∈ J} Δc(s)`, and `ν = ∑_{s ∈ J} δ_s ⊗ K_s`; and almost every path of
`X` is continuous outside `J`. -/
theorem gaussianMartingale_structure
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) (hG : IsGaussianProcess X P) (hM : Martingale X 𝓕 P) :
    have hX_meas : ∀ t, StronglyMeasurable (X t) := fun t ↦ (hM.stronglyAdapted t).mono (𝓕.le t)
    let 𝒢 := ((Filtration.natural X hX_meas).rightCont).nullAugment P
    let c : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ :=
      fun t ↦ Matrix.of fun i j ↦ ∫ ω, X t ω i * X t ω j ∂P
    let J : Set ℝ≥0 := {t | 0 < t ∧ Δ c t ≠ 0}
    ∃ K : ℝ≥0 → Measure (EuclideanSpace ℝ (Fin d)),
      (∀ s ∈ J, IsProbabilityMeasure (K s) ∧ K s {0} = 0 ∧
        ∀ u : EuclideanSpace ℝ (Fin d),
          ∫ x, Complex.exp (Complex.I * (⟪u, x⟫ : ℂ)) ∂(K s) =
            Complex.exp (-(1 / 2 : ℂ) * ((∑ i, ∑ j, u i * Δ c s i j * u j : ℝ) : ℂ))) ∧
      let B : ℝ≥0 → EuclideanSpace ℝ (Fin d) :=
        fun t ↦ ∑' s : {s : ℝ≥0 // s ≤ t ∧ s ∈ J}, ∫ x, h x ∂(K s.1)
      let C : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ :=
        fun t ↦ c t - Matrix.of fun i j ↦ ∑' s : {s : ℝ≥0 // s ≤ t ∧ s ∈ J}, Δ c s.1 i j
      let ν : Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)) :=
        Measure.sum fun s : {s : ℝ≥0 // s ∈ J} ↦ (Measure.dirac s.1).prod (K s.1)
      IsFilteredPII 𝒢 P.completion (fun t (ω : NullMeasurableSpace Ω P) ↦ X t ω) ∧
      IsCharacteristics 𝒢 P.completion h (fun t (ω : NullMeasurableSpace Ω P) ↦ X t ω)
        (fun t _ ↦ B t) (fun t _ ↦ C t) (fun _ ↦ ν) ∧
      ∀ᵐ ω ∂P, ∀ t, t ∉ J → Δ (X · ω) t = 0 := by
  sorry

/-- §5.2. **Laplace transform of jump sums of a PII-semimartingale** (Jacod–Shiryaev Proposition
II.4.26): for `g ∈ 𝒞_0^+(ℝ^d)`, `g * μ^X` is a filtered PII with explicit Laplace transform in
terms of `ν`. -/
theorem IsFilteredPII.laplace_jumpSum
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsFilteredPII 𝓕 P X)
    {B : ℝ≥0 → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ}
    {ν : Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hchar : IsCharacteristics 𝓕 P h X (fun t _ ↦ B t) (fun t _ ↦ C t) (fun _ ↦ ν))
    (hadm : IsAdmissibleTriplet 𝓕 h (fun t _ ↦ B t) (fun t _ ↦ C t) (fun _ ↦ ν))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IsVanishingNearZero g) :
    let J : Set ℝ≥0 := {r | 0 < ν ({r} ×ˢ Set.univ)}
    IsFilteredPII 𝓕 P
      (fun t ω ↦ WithLp.toLp 2 fun _ : Fin 1 ↦
        integralRandomMeasure (jumpMeasure X) (fun _ _ x ↦ g x) t ω) ∧
    ∀ t : ℝ≥0,
      ∫ ω, Real.exp (-integralRandomMeasure (jumpMeasure X) (fun _ _ x ↦ g x) t ω) ∂P =
        Real.exp (-∫ p in (Set.Iic t ∩ Jᶜ) ×ˢ Set.univ, (1 - Real.exp (-g p.2)) ∂ν) *
          ∏' r : {r : ℝ≥0 // r ≤ t ∧ r ∈ J},
            (1 - ∫ p in ({r.1} ×ˢ Set.univ), (1 - Real.exp (-g p.2)) ∂ν) := by
  sorry

end PIISemimartingale

section PIILawUnique

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}

/-- §5.2. **Uniqueness of the law of a PII-semimartingale from its deterministic characteristics**
(Jacod–Shiryaev Theorem II.4.25): on a raw right-continuous filtration `𝒢` generated by `ℋ ≤ mΩ`
and `X`, if two probability measures `P` and `Q` on `(Ω, mΩ)` agree on `ℋ`, satisfy `X 0 = 0` a.s.,
and give `X` the same deterministic characteristics `(B, C, ν)` on their respective completed bases
`(𝒢.nullAugment P, P.completion)` and `(𝒢.nullAugment Q, Q.completion)`, then `P = Q` on
`⨆ t, 𝒢 t`. -/
theorem piiSemimartingale_law_unique
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ℋ : MeasurableSpace Ω} (hℋ : ℋ ≤ mΩ)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ t, StronglyMeasurable[mΩ] (X t))
    (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {B : ℝ≥0 → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ}
    {ν : Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hPQ_init : ∀ A, MeasurableSet[ℋ] A → P A = Q A)
    (hX0P : ∀ᵐ ω ∂P, X 0 ω = 0) (hX0Q : ∀ᵐ ω ∂Q, X 0 ω = 0) :
    let 𝒢₀ : Filtration ℝ≥0 mΩ :=
      Filtration.natural X hX_meas ⊔ Filtration.const ℝ≥0 ℋ hℋ
    let 𝒢 : Filtration ℝ≥0 mΩ := 𝒢₀.rightCont
    IsCharacteristics (𝒢.nullAugment P) P.completion h
        (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ X t ω)
        (fun t _ ↦ B t) (fun t _ ↦ C t) (fun _ ↦ ν) →
    IsCharacteristics (𝒢.nullAugment Q) Q.completion h
        (fun t (ω : @NullMeasurableSpace Ω mΩ Q) ↦ X t ω)
        (fun t _ ↦ B t) (fun t _ ↦ C t) (fun _ ↦ ν) →
    ∀ A : Set Ω, MeasurableSet[⨆ t, 𝒢 t] A → P A = Q A := by
  sorry

end PIILawUnique

/-! ### §5.3 General (non-semimartingale) PIIs and generalized characteristics -/

section GeneralPII

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}

/-- §5.3. **Generalized deterministic PII characteristics** `(B, C, ν)` relative to a truncation
function `h` (Jacod–Shiryaev II.5.3–5.5): `B` is merely càdlàg (not necessarily of finite
variation!), `C` is continuous symmetric increasing, and `ν` satisfies (5.5i–v). -/
structure IsGeneralizedPIICharacteristics
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (C : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ)
    (ν : Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))) : Prop where
  B_cadlag : IsCadlag B
  B_zero : B 0 = 0
  C_continuous : Continuous C
  C_zero : C 0 = 0
  C_posSemidef : ∀ s t, s ≤ t → (C t - C s).PosSemidef
  ν_zero_time : ν ({0} ×ˢ Set.univ) = 0
  ν_zero_space : ν (Set.univ ×ˢ {0}) = 0
  ν_finite_outside : ∀ (t : ℝ≥0) {ε : ℝ}, 0 < ε → ν (Set.Iic t ×ˢ {x | ε < ‖x‖}) < ∞
  ν_atom_le_one : ∀ t : ℝ≥0, ν ({t} ×ˢ Set.univ) ≤ 1
  ν_sq_finite : ∀ t : ℝ≥0,
    (∫⁻ p in Set.Iic t ×ˢ Set.univ, ‖h (p.2 - Δ B p.1)‖ₑ ^ 2 ∂ν) +
      ∑' s : Set.Iic t, (1 - ν ({s.1} ×ˢ Set.univ)) * ‖h (-Δ B s.1)‖ₑ ^ 2 < ∞
  ν_drift_summable : ∀ t : ℝ≥0,
    ∑' s : Set.Iic t,
      ‖(∫ p in ({s.1} ×ˢ Set.univ), h (p.2 - Δ B s.1) ∂ν) +
        (1 - (ν ({s.1} ×ˢ Set.univ)).toReal) • h (-Δ B s.1)‖ₑ < ∞
  jump_B_eq : ∀ t : ℝ≥0, Δ B t = ∫ p in ({t} ×ˢ Set.univ), h p.2 ∂ν

/-- §5.3. The **generalized modified second characteristic** `C̃(h)` for a non-semimartingale PII
(Jacod–Shiryaev eq. II.5.7), well defined even when `|h|² * ν_t = ∞`:
`C̃^{ij}_t = C^{ij}_t + ∫_{[0, t] × ℝ^d} (h^i(x) − ΔB^i_s)(h^j(x) − ΔB^j_s) ν(ds, dx)`
`+ ∑_{s ≤ t} (1 − ν({s} × ℝ^d)) ΔB^i_s ΔB^j_s`. -/
noncomputable def generalizedModifiedSecondChar
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (C : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ)
    (ν : Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))) (t : ℝ≥0) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    C t i j +
      ∫ p in Set.Iic t ×ˢ Set.univ, (h p.2 i - Δ B p.1 i) * (h p.2 j - Δ B p.1 j) ∂ν +
      ∑' s : Set.Iic t, (1 - (ν ({s.1} ×ˢ Set.univ)).toReal) * (Δ B s.1 i * Δ B s.1 j)

variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- §5.3. **Decomposition of a general PII** (Jacod–Shiryaev Theorem II.5.1): a càdlàg adapted
process `X` with `X 0 = 0` is a filtered PII iff `X = Y + A` for a filtered PII-semimartingale
`Y` and a deterministic càdlàg function `A` with `A 0 = 0`. -/
theorem isFilteredPII_iff_exists_piiSemimartingale_add_deterministic
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) :
    IsFilteredPII 𝓕 P X ↔
      ∃ (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (A : ℝ≥0 → EuclideanSpace ℝ (Fin d)),
        IsFilteredPII 𝓕 P Y ∧ IsSemimartingale Y 𝓕 P ∧ IsCadlag A ∧ A 0 = 0 ∧
        ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω + A t := by
  sorry

/-- §5.3. **Generalized characteristics of a general PII: existence, uniqueness, and canonical
path-space law** (Jacod–Shiryaev Theorem II.5.2): (a) every filtered PII admits a unique
generalized triplet `(B, C, ν)` satisfying `piiCharFunFormula`; (b) conversely, every generalized
triplet `(B, C, ν)` determines a unique probability measure on `TauCeti.Cadlag (EuclideanSpace ℝ (Fin d))`
under which the canonical coordinate process is a PII with formula (4.16). -/
theorem generalPII_characteristics_and_canonical_law
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h) :
    (∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), IsFilteredPII 𝓕 P X →
      ∃! T : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) × (ℝ≥0 → Matrix (Fin d) (Fin d) ℝ) ×
          Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)),
        IsGeneralizedPIICharacteristics h T.1 T.2.1 T.2.2 ∧
        ∀ s t, s ≤ t → ∀ u : EuclideanSpace ℝ (Fin d),
          ∫ ω, Complex.exp (Complex.I * (⟪u, X t ω - X s ω⟫ : ℂ)) ∂P =
            piiCharFunFormula h T.1 T.2.1 T.2.2 u s t) ∧
    (∀ (B : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (C : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ)
        (ν : Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))),
      IsGeneralizedPIICharacteristics h B C ν →
      letI : MeasurableSpace (Cadlag (EuclideanSpace ℝ (Fin d))) :=
        ⨆ t : ℝ≥0, MeasurableSpace.comap (fun x : Cadlag (EuclideanSpace ℝ (Fin d)) ↦ x t)
          inferInstance
      ∃! Q : Measure (Cadlag (EuclideanSpace ℝ (Fin d))),
        IsProbabilityMeasure Q ∧
        (∀ᵐ x ∂Q, x 0 = 0) ∧
        HasIndepIncrements (fun t (x : Cadlag (EuclideanSpace ℝ (Fin d))) ↦ x t) Q ∧
        ∀ s t, s ≤ t → ∀ u : EuclideanSpace ℝ (Fin d),
          ∫ x, Complex.exp (Complex.I * (⟪u, x t - x s⟫ : ℂ)) ∂Q =
            piiCharFunFormula h B C ν u s t) := by
  sorry

/-- §5.3. **Martingale characterization of a general PII** (Jacod–Shiryaev Theorem II.5.10 and
Corollary II.5.11): for a generalized triplet `(B, C, ν)` with `C̃` from eq. (5.7), `X` is a
filtered PII with characteristics `(B, C, ν)` iff `M(h) = X(h) − B`, `M(h)^i M(h)^j − C̃^{ij}`,
and `g * μ^X − g * ν` (`g ∈ 𝒞_0^+`) are local martingales (equivalently, martingales). Moreover,
such a PII is a semimartingale iff `B` has locally bounded variation. -/
theorem isFilteredPII_iff_martingales
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : StronglyAdapted 𝓕 X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω)) (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    {B : ℝ≥0 → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ}
    {ν : Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hgen : IsGeneralizedPIICharacteristics h B C ν) :
    ((IsFilteredPII 𝓕 P X ∧
        ∀ s t, s ≤ t → ∀ u : EuclideanSpace ℝ (Fin d),
          ∫ ω, Complex.exp (Complex.I * (⟪u, X t ω - X s ω⟫ : ℂ)) ∂P =
            piiCharFunFormula h B C ν u s t) ↔
      IsLocalMartingale (fun t ω ↦ truncatedProcess h X t ω - B t) 𝓕 P ∧
      (∀ i j, IsLocalMartingale
        (fun t ω ↦
          (truncatedProcess h X t ω i - B t i) * (truncatedProcess h X t ω j - B t j) -
            generalizedModifiedSecondChar h B C ν t i j) 𝓕 P) ∧
      ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, IsVanishingNearZero g →
        IsLocalMartingale
          (fun t ω ↦ integralRandomMeasure (jumpMeasure X) (fun _ _ x ↦ g x) t ω -
            integralRandomMeasure (fun _ ↦ ν) (fun _ _ x ↦ g x) t ω) 𝓕 P) ∧
    (IsFilteredPII 𝓕 P X →
      (∀ s t, s ≤ t → ∀ u : EuclideanSpace ℝ (Fin d),
        ∫ ω, Complex.exp (Complex.I * (⟪u, X t ω - X s ω⟫ : ℂ)) ∂P =
          piiCharFunFormula h B C ν u s t) →
      (IsSemimartingale X 𝓕 P ↔ LocallyBoundedVariationOn B Set.univ)) := by
  sorry

end GeneralPII

/-! ### §5.4 Conditionally independent increments (`ℋ`-PII) -/

section ConditionalPII

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}

/-- §5.4. A `d`-dimensional **process with `ℋ`-conditionally independent increments** (`ℋ`-PII,
Jacod–Shiryaev Definition II.6.2, eq. 6.1): `ℋ ≤ 𝓕 0`, `X` is adapted and càdlàg with `X 0 = 0`
a.s., and for all `s ≤ t`, bounded Borel `f`, and bounded `𝓕 s`-measurable `Z`,
`E[f(X_t − X_s) Z | ℋ] = E[f(X_t − X_s) | ℋ] E[Z | ℋ]` almost surely. -/
structure IsConditionallyIndependentIncrements (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (ℋ : MeasurableSpace Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop where
  le_zero : ℋ ≤ 𝓕 0
  stronglyAdapted : StronglyAdapted 𝓕 X
  isCadlag : ∀ ω, IsCadlag (X · ω)
  ae_zero : ∀ᵐ ω ∂P, X 0 ω = 0
  condIndep : ∀ (s t : ℝ≥0), s ≤ t →
    ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), Measurable f → Bornology.IsBounded (Set.range f) →
    ∀ (Z : Ω → ℝ), Measurable[𝓕 s] Z → Bornology.IsBounded (Set.range Z) →
      P[fun ω ↦ f (X t ω - X s ω) * Z ω | ℋ] =ᵐ[P]
        fun ω ↦ P[fun ω' ↦ f (X t ω' - X s ω') | ℋ] ω * P[Z | ℋ] ω

/-- §5.4. **Regular conditional probability hypothesis** (Jacod–Shiryaev Hypothesis II.6.4):
existence of a Markov kernel `R` from `(Ω, ℋ)` to `(Ω, mΩ)` disintegrating `P` over `ℋ`
together with a countably generated filtration decomposition `𝓕_t = ⋂_{s > t} (ℋ ⊔ 𝒢_s)`. -/
structure HasRegularCondProbBasis (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (ℋ : MeasurableSpace Ω) : Prop where
  le_zero : ℋ ≤ 𝓕 0
  exists_kernel : ∃ R : @Kernel Ω Ω ℋ mΩ, IsMarkovKernel R ∧
    ∀ (A : Set Ω), MeasurableSet A →
      (fun ω ↦ (R ω A).toReal) =ᵐ[P] P[A.indicator (1 : Ω → ℝ) | ℋ]
  exists_sep_filtration : ∃ 𝒢 : Filtration ℝ≥0 mΩ,
    (∀ t, ∃ S : Set (Set Ω), S.Countable ∧ 𝒢 t = MeasurableSpace.generateFrom S) ∧
    ∀ t, 𝓕 t = ⨅ (s : ℝ≥0) (_ : t < s), (ℋ ⊔ 𝒢 s)

variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- §5.4. **Semimartingale criterion for an `ℋ`-PII** (Jacod–Shiryaev Theorem II.6.5): under
Hypothesis II.6.4, an `ℋ`-PII `X` is a semimartingale iff for every `u ∈ ℝ^d` there is an
`ℋ`-measurable càdlàg finite-variation version of `t ↦ E[e^{i⟪u, X_t⟫} | ℋ]`. -/
theorem IsConditionallyIndependentIncrements.isSemimartingale_iff
    {ℋ : MeasurableSpace Ω} (hbasis : HasRegularCondProbBasis 𝓕 P ℋ)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsConditionallyIndependentIncrements 𝓕 P ℋ X) :
    IsSemimartingale X 𝓕 P ↔
      ∀ u : EuclideanSpace ℝ (Fin d), ∃ G : ℝ≥0 → Ω → ℂ,
        (∀ t, Measurable[ℋ] (G t)) ∧ HasFiniteVariation G ∧
        ∀ t, G t =ᵐ[P] P[fun ω ↦ Complex.exp (Complex.I * (⟪u, X t ω⟫ : ℂ)) | ℋ] := by
  sorry

/-- §5.4. **Characterization of `ℋ`-PII-semimartingales** (Jacod–Shiryaev Theorem II.6.6): under
Hypothesis II.6.4, a semimartingale `X` with `X 0 = 0` a.s. is an `ℋ`-PII iff it admits an
`ℋ`-measurable version `(B, C, ν)` of its characteristics, in which case
`E[e^{i⟪u, X_t − X_s⟫} | ℋ]` is given by `piiCharFunFormula h (B · ω) (C · ω) (ν ω) u s t`. -/
theorem isConditionallyIndependentIncrements_iff_measurable_characteristics
    {ℋ : MeasurableSpace Ω} (hbasis : HasRegularCondProbBasis 𝓕 P ℋ)
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsSemimartingale X 𝓕 P)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) :
    IsConditionallyIndependentIncrements 𝓕 P ℋ X ↔
      ∃ (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
        (C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
        (ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))),
        (∀ t, Measurable[ℋ] (B t)) ∧ (∀ t, Measurable[ℋ] (C t)) ∧
        (∀ A : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), MeasurableSet A →
          Measurable[ℋ] (fun ω ↦ ν ω A)) ∧
        IsAdmissibleTriplet 𝓕 h B C ν ∧ IsCharacteristics 𝓕 P h X B C ν ∧
        ∀ s t, s ≤ t → ∀ u : EuclideanSpace ℝ (Fin d),
          P[fun ω ↦ Complex.exp (Complex.I * (⟪u, X t ω - X s ω⟫ : ℂ)) | ℋ] =ᵐ[P]
            fun ω ↦ piiCharFunFormula h (B · ω) (C · ω) (ν ω) u s t := by
  sorry

end ConditionalPII

section ConditionalPIILawUnique

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}

/-- §5.4. **Uniqueness of the law of an `ℋ`-PII-semimartingale** (Jacod–Shiryaev Theorem
II.6.11): if `P` and `Q` on `(Ω, mΩ)` coincide on `ℋ ≤ mΩ`, satisfy `X 0 = 0` a.s., and give `X`
the same `ℋ`-measurable characteristics `(B, C, ν)` on their completed canonical bases, then
`P = Q` on `⨆ t, 𝒢 t`. -/
theorem conditionalPIISemimartingale_law_unique
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ℋ : MeasurableSpace Ω} (hℋ : ℋ ≤ mΩ)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ t, StronglyMeasurable[mΩ] (X t))
    (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hB_meas : ∀ t, Measurable[ℋ] (B t)) (hC_meas : ∀ t, Measurable[ℋ] (C t))
    (hν_meas : ∀ A : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), MeasurableSet A →
      Measurable[ℋ] (fun ω ↦ ν ω A))
    (hPQ_init : ∀ A, MeasurableSet[ℋ] A → P A = Q A)
    (hX0P : ∀ᵐ ω ∂P, X 0 ω = 0) (hX0Q : ∀ᵐ ω ∂Q, X 0 ω = 0) :
    let 𝒢₀ : Filtration ℝ≥0 mΩ :=
      Filtration.natural X hX_meas ⊔ Filtration.const ℝ≥0 ℋ hℋ
    let 𝒢 : Filtration ℝ≥0 mΩ := 𝒢₀.rightCont
    IsCharacteristics (𝒢.nullAugment P) P.completion h
        (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ X t ω)
        (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ B t ω)
        (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ C t ω)
        (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ ν ω) →
    IsCharacteristics (𝒢.nullAugment Q) Q.completion h
        (fun t (ω : @NullMeasurableSpace Ω mΩ Q) ↦ X t ω)
        (fun t (ω : @NullMeasurableSpace Ω mΩ Q) ↦ B t ω)
        (fun t (ω : @NullMeasurableSpace Ω mΩ Q) ↦ C t ω)
        (fun (ω : @NullMeasurableSpace Ω mΩ Q) ↦ ν ω) →
    ∀ A : Set Ω, MeasurableSet[⨆ t, 𝒢 t] A → P A = Q A := by
  sorry

end ConditionalPIILawUnique

/-! ## Layer 6: Stochastic logarithm, multiplicative decomposition, and exponential compensators -/

/-! ### §6.1 The stochastic logarithm and Yor's formulas -/

section StochasticLog

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- §6.1. The **real stochastic logarithm** `ℒog(Y) = Y₋⁻¹ ● Y` (Jacod–Shiryaev Theorem II.8.3),
meaningful for a real semimartingale `Y` with `Y_t ≠ 0` and `Y_{t−} ≠ 0` everywhere. -/
noncomputable def stochasticLogReal (Y : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    ℝ≥0 → Ω → ℝ :=
  semimartIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (fun t ω ↦ (leftLimProcess Y t ω)⁻¹) Y 𝓕 P

/-- §6.1. The **complex stochastic logarithm** `ℒog(Y) = Y₋⁻¹ ● Y`. -/
noncomputable def stochasticLogComplex (Y : ℝ≥0 → Ω → ℂ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    ℝ≥0 → Ω → ℂ :=
  complexSemimartIntegral (fun t ω ↦ (leftLimProcess Y t ω)⁻¹) Y 𝓕 P

variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- §6.1. **Inverse relationship between `ℰ` and `ℒog` (real)** (Jacod–Shiryaev Theorem II.8.3
and Corollary II.8.7):
(a) if `Y` is a real semimartingale with `Y ≠ 0` and `Y₋ ≠ 0`, then `X = ℒog(Y)` is the unique
semimartingale with `X 0 = 0` such that `Y = Y_0 · ℰ(X)`, satisfies `ΔX = ΔY / Y₋ ≠ −1`, and
is a local martingale iff `Y` is;
(b) if `X` is a real semimartingale with `ΔX ≠ −1` everywhere, then `ℒog(ℰ(X)) = X − X_0`. -/
theorem stochasticLogReal_doleansDadeExpReal_inv :
    (∀ Y : ℝ≥0 → Ω → ℝ, IsSemimartingale Y 𝓕 P →
      (∀ ω t, Y t ω ≠ 0 ∧ leftLimProcess Y t ω ≠ 0) →
      let X := stochasticLogReal Y 𝓕 P
      IsSemimartingale X 𝓕 P ∧
        (∀ᵐ ω ∂P, ∀ t, Y t ω = Y 0 ω * doleansDadeExpReal X 𝓕 P t ω) ∧
        (∀ X' : ℝ≥0 → Ω → ℝ, IsSemimartingale X' 𝓕 P → (∀ ω, X' 0 ω = 0) →
          (∀ᵐ ω ∂P, ∀ t, Y t ω = Y 0 ω * doleansDadeExpReal X' 𝓕 P t ω) →
          ∀ᵐ ω ∂P, ∀ t, X' t ω = X t ω) ∧
        (∀ᵐ ω ∂P, ∀ t, Δ (X · ω) t = Δ (Y · ω) t / leftLimProcess Y t ω ∧ Δ (X · ω) t ≠ -1) ∧
        (IsLocalMartingale Y 𝓕 P ↔ IsLocalMartingale X 𝓕 P)) ∧
    (∀ X : ℝ≥0 → Ω → ℝ, IsSemimartingale X 𝓕 P → (∀ ω t, Δ (X · ω) t ≠ -1) →
      ∀ᵐ ω ∂P, ∀ t, stochasticLogReal (doleansDadeExpReal X 𝓕 P) 𝓕 P t ω = X t ω - X 0 ω) := by
  sorry

/-- §6.1. **Inverse relationship between `ℰ` and `ℒog` (complex)**:
(a) if `Y` is a complex semimartingale with `Y ≠ 0` and `Y₋ ≠ 0`, then `X = ℒog(Y)` is the unique
complex semimartingale with `X 0 = 0` such that `Y = Y_0 · ℰ(X)`, satisfies `ΔX = ΔY / Y₋ ≠ −1`,
and is a complex local martingale iff `Y` is;
(b) if `X` is a complex semimartingale with `ΔX ≠ −1` everywhere, then `ℒog(ℰ(X)) = X − X_0`. -/
theorem stochasticLogComplex_doleansDadeExpComplex_inv :
    (∀ Y : ℝ≥0 → Ω → ℂ, IsComplexSemimartingale Y 𝓕 P →
      (∀ ω t, Y t ω ≠ 0 ∧ leftLimProcess Y t ω ≠ 0) →
      let X := stochasticLogComplex Y 𝓕 P
      IsComplexSemimartingale X 𝓕 P ∧
        (∀ᵐ ω ∂P, ∀ t, Y t ω = Y 0 ω * doleansDadeExpComplex X 𝓕 P t ω) ∧
        (∀ X' : ℝ≥0 → Ω → ℂ, IsComplexSemimartingale X' 𝓕 P → (∀ ω, X' 0 ω = 0) →
          (∀ᵐ ω ∂P, ∀ t, Y t ω = Y 0 ω * doleansDadeExpComplex X' 𝓕 P t ω) →
          ∀ᵐ ω ∂P, ∀ t, X' t ω = X t ω) ∧
        (∀ᵐ ω ∂P, ∀ t, Δ (X · ω) t = Δ (Y · ω) t / leftLimProcess Y t ω ∧ Δ (X · ω) t ≠ -1) ∧
        (IsComplexLocalMartingale Y 𝓕 P ↔ IsComplexLocalMartingale X 𝓕 P)) ∧
    (∀ X : ℝ≥0 → Ω → ℂ, IsComplexSemimartingale X 𝓕 P → (∀ ω t, Δ (X · ω) t ≠ -1) →
      ∀ᵐ ω ∂P, ∀ t,
        stochasticLogComplex (doleansDadeExpComplex X 𝓕 P) 𝓕 P t ω = X t ω - X 0 ω) := by
  sorry

/-- §6.1. **Yor's multiplication formulas (real)** (Jacod–Shiryaev eqs. II.8.19 and II.8.20):
`ℰ(X) · ℰ(X') = ℰ(X + X' + [X, X'])`, and for non-vanishing `Y, Y'`,
`ℒog(Y · Y') = ℒog(Y) + ℒog(Y') + [ℒog(Y), ℒog(Y')]`. -/
theorem yor_formulas :
    (∀ X X' : ℝ≥0 → Ω → ℝ, IsSemimartingale X 𝓕 P → IsSemimartingale X' 𝓕 P →
      (∀ ω, X 0 ω = 0) → (∀ ω, X' 0 ω = 0) →
      ∀ᵐ ω ∂P, ∀ t,
        doleansDadeExpReal X 𝓕 P t ω * doleansDadeExpReal X' 𝓕 P t ω =
          doleansDadeExpReal (fun s ω ↦ X s ω + X' s ω + semimartCovariation X X' 𝓕 P s ω)
            𝓕 P t ω) ∧
    (∀ Y Y' : ℝ≥0 → Ω → ℝ, IsSemimartingale Y 𝓕 P → IsSemimartingale Y' 𝓕 P →
      (∀ ω t, Y t ω ≠ 0 ∧ leftLimProcess Y t ω ≠ 0) →
      (∀ ω t, Y' t ω ≠ 0 ∧ leftLimProcess Y' t ω ≠ 0) →
      ∀ᵐ ω ∂P, ∀ t,
        stochasticLogReal (fun s ω ↦ Y s ω * Y' s ω) 𝓕 P t ω =
          stochasticLogReal Y 𝓕 P t ω + stochasticLogReal Y' 𝓕 P t ω +
            semimartCovariation (stochasticLogReal Y 𝓕 P) (stochasticLogReal Y' 𝓕 P) 𝓕 P t ω) := by
  sorry

/-- §6.1. **Yor's multiplication formulas (complex)**: with bilinear `complexCovariation`,
`ℰ(X) · ℰ(X') = ℰ(X + X' + [X, X'])`, and for non-vanishing complex `Y, Y'`,
`ℒog(Y · Y') = ℒog(Y) + ℒog(Y') + [ℒog(Y), ℒog(Y')]`. -/
theorem yor_formulas_complex :
    (∀ X X' : ℝ≥0 → Ω → ℂ, IsComplexSemimartingale X 𝓕 P → IsComplexSemimartingale X' 𝓕 P →
      (∀ ω, X 0 ω = 0) → (∀ ω, X' 0 ω = 0) →
      ∀ᵐ ω ∂P, ∀ t,
        doleansDadeExpComplex X 𝓕 P t ω * doleansDadeExpComplex X' 𝓕 P t ω =
          doleansDadeExpComplex (fun s ω ↦ X s ω + X' s ω + complexCovariation X X' 𝓕 P s ω)
            𝓕 P t ω) ∧
    (∀ Y Y' : ℝ≥0 → Ω → ℂ, IsComplexSemimartingale Y 𝓕 P → IsComplexSemimartingale Y' 𝓕 P →
      (∀ ω t, Y t ω ≠ 0 ∧ leftLimProcess Y t ω ≠ 0) →
      (∀ ω t, Y' t ω ≠ 0 ∧ leftLimProcess Y' t ω ≠ 0) →
      ∀ᵐ ω ∂P, ∀ t,
        stochasticLogComplex (fun s ω ↦ Y s ω * Y' s ω) 𝓕 P t ω =
          stochasticLogComplex Y 𝓕 P t ω + stochasticLogComplex Y' 𝓕 P t ω +
            complexCovariation (stochasticLogComplex Y 𝓕 P) (stochasticLogComplex Y' 𝓕 P)
              𝓕 P t ω) := by
  sorry

end StochasticLog

/-! ### §6.2 Characteristics of `ℒog(e^X)` and multiplicative decomposition -/

section MultiplicativeDecomposition

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- §6.2. A **multiplicative decomposition** `X = L · D` of a positive semimartingale `X`
(Jacod–Shiryaev Theorem II.8.21): `L` is a strictly positive càdlàg adapted local martingale,
`D` is a strictly positive predictable finite-variation process, `L 0 = D 0 = 1`, and
`X ≡ L · D`. -/
structure IsMultiplicativeDecomposition (X L D : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) : Prop where
  isLocalMartingale_L : IsLocalMartingale L 𝓕 P
  stronglyAdapted_L : StronglyAdapted 𝓕 L
  isCadlag_L : ∀ ω, IsCadlag (L · ω)
  isStronglyPredictable_D : IsStronglyPredictable 𝓕 D
  hasFiniteVariation_D : HasFiniteVariation D
  L_zero : ∀ ω, L 0 ω = 1
  D_zero : ∀ ω, D 0 ω = 1
  pos : ∀ ω t, 0 < L t ω ∧ 0 < leftLimProcess L t ω ∧ 0 < D t ω ∧ 0 < leftLimProcess D t ω
  ae_eq : ∀ᵐ ω ∂P, ∀ t, X t ω = L t ω * D t ω

variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- §6.2. **Characteristic transformation between `X` and `X̃ = ℒog(e^X)`** (Jacod–Shiryaev
Theorem II.8.10 and Corollary II.8.16): for a real semimartingale `X` with `X 0 = 0` and
characteristics `(B, C, ν)` relative to `h` (viewing `ℝ` as `EuclideanSpace ℝ (Fin 1)`),
`X̃ = ℒog(e^X)` satisfies `e^X = ℰ(X̃)`, `ΔX̃ = e^{ΔX} − 1 > −1`, and has characteristics
`B̃ = B + ½ C + (h̃(e^x − 1) − h(x)) * ν`, `C̃ = C`, and `ν̃ = (x ↦ e^x − 1)_* ν`. -/
theorem characteristics_stochasticLog_exp
    {h h' : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hh : IsTruncationFunction h) (hh' : IsTruncationFunction h')
    {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} {C : ℝ≥0 → Ω → Matrix (Fin 1) (Fin 1) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin 1))}
    (hX0 : ∀ ω, X 0 ω = 0)
    (hchar : IsCharacteristics 𝓕 P h X B C ν) (hadm : IsAdmissibleTriplet 𝓕 h B C ν) :
    let Xtilde : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) :=
      fun t ω ↦ WithLp.toLp 2 fun _ ↦
        stochasticLogReal (fun s ω ↦ Real.exp (X s ω 0)) 𝓕 P t ω
    let Btilde : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) :=
      fun t ω ↦ WithLp.toLp 2 fun _ ↦
        B t ω 0 + (1 / 2 : ℝ) * C t ω 0 0 +
          integralRandomMeasure ν
            (fun _ _ x ↦ h' (WithLp.toLp 2 fun _ ↦ Real.exp (x 0) - 1) 0 - h x 0) t ω
    let νtilde : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin 1)) :=
      fun ω ↦ (ν ω).map fun p ↦ (p.1, WithLp.toLp 2 fun _ ↦ Real.exp (p.2 0) - 1)
    (∀ᵐ ω ∂P, ∀ t, Real.exp (X t ω 0) =
        doleansDadeExpReal (fun s ω ↦ Xtilde s ω 0) 𝓕 P t ω) ∧
      (∀ᵐ ω ∂P, ∀ t, Δ (fun s ↦ Xtilde s ω 0) t = Real.exp (Δ (fun s ↦ X s ω 0) t) - 1 ∧
        -1 < Δ (fun s ↦ Xtilde s ω 0) t) ∧
      IsCharacteristics 𝓕 P h' Xtilde Btilde C νtilde := by
  sorry

/-- §6.2. **Multiplicative decomposition of positive special semimartingales** (Jacod–Shiryaev
Theorem II.8.21): a strictly positive semimartingale `X` with `X 0 = 1`, `X > 0`, `X₋ > 0` admits
a multiplicative decomposition `X = L · D` (`IsMultiplicativeDecomposition`) iff `X` is a special
semimartingale. In that case `(L, D)` is unique up to indistinguishability, and in terms of any
canonical additive decomposition `X = 1 + M + A` one has `X₋ + ΔA > 0` a.s.,
`L ≡ ℰ((X₋ + ΔA)⁻¹ ● M)`, and `D ≡ (ℰ(−(X₋ + ΔA)⁻¹ ● A))⁻¹`. -/
theorem multiplicative_decomposition_iff {X : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingale X 𝓕 P) (hX0 : ∀ ω, X 0 ω = 1)
    (hX_pos : ∀ ω t, 0 < X t ω ∧ 0 < leftLimProcess X t ω) :
    (IsSpecialSemimartingale X 𝓕 P ↔
      ∃ L D : ℝ≥0 → Ω → ℝ, IsMultiplicativeDecomposition X L D 𝓕 P) ∧
    (∀ M A L' D' : ℝ≥0 → Ω → ℝ, IsSemimartingaleDecomposition X M A 𝓕 P →
      IsStronglyPredictable 𝓕 A → HasLocallyIntegrableVariation A 𝓕 P →
      IsMultiplicativeDecomposition X L' D' 𝓕 P →
      let H : ℝ≥0 → Ω → ℝ := fun t ω ↦ (leftLimProcess X t ω + Δ (A · ω) t)⁻¹
      let L := doleansDadeExpReal (semimartIntegral (ContinuousLinearMap.lsmul ℝ ℝ) H M 𝓕 P) 𝓕 P
      let D := fun t ω ↦
        (doleansDadeExpReal
          (semimartIntegral (ContinuousLinearMap.lsmul ℝ ℝ) (-H) A 𝓕 P) 𝓕 P t ω)⁻¹
      (∀ᵐ ω ∂P, ∀ t, 0 < leftLimProcess X t ω + Δ (A · ω) t) ∧
        (∀ᵐ ω ∂P, ∀ t, L' t ω = L t ω) ∧
        (∀ᵐ ω ∂P, ∀ t, D' t ω = D t ω)) ∧
    (∀ L L' D D' : ℝ≥0 → Ω → ℝ,
      IsMultiplicativeDecomposition X L D 𝓕 P →
      IsMultiplicativeDecomposition X L' D' 𝓕 P →
      (∀ᵐ ω ∂P, ∀ t, L t ω = L' t ω) ∧ (∀ᵐ ω ∂P, ∀ t, D t ω = D' t ω)) := by
  sorry

end MultiplicativeDecomposition

/-! ### §6.3 Exponentially special semimartingales and exponential compensators -/

section ExponentiallySpecial

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- §6.3. A real semimartingale `X` is **exponentially special** (Jacod–Shiryaev Definition
II.8.25) if `exp(X − X_0)` is a special semimartingale. -/
def IsExponentiallySpecial (X : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) : Prop :=
  IsSemimartingale X 𝓕 P ∧ IsSpecialSemimartingale (fun t ω ↦ Real.exp (X t ω - X 0 ω)) 𝓕 P

/-- §6.3. A predictable finite-variation process `V` vanishing at `0` is an **exponential
compensator** of `X` (Jacod–Shiryaev Definition II.8.28) if `exp(X − X_0 − V)` is a local
martingale. -/
structure IsExponentialCompensator (X V : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    Prop where
  isStronglyPredictable : IsStronglyPredictable 𝓕 V
  hasFiniteVariation : HasFiniteVariation V
  zero : V 0 = 0
  isLocalMartingale_exp : IsLocalMartingale (fun t ω ↦ Real.exp (X t ω - X 0 ω - V t ω)) 𝓕 P

variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- §6.3. **Characteristic criteria for exponential speciality** (Jacod–Shiryaev Proposition
II.8.26): for a real semimartingale `X` with characteristics `(B, C, ν)` relative to `h`,
`X` is exponentially special iff `|e^x − 1 − h(x)| * ν ∈ 𝒜_loc⁺` iff `e^x 1_{x > 1} * ν ∈ 𝒜_loc⁺`
(both stated in `ℝ≥0∞`). -/
theorem isExponentiallySpecial_tfae
    {h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} (hh : IsTruncationFunction h)
    {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} {C : ℝ≥0 → Ω → Matrix (Fin 1) (Fin 1) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin 1))}
    (hchar : IsCharacteristics 𝓕 P h X B C ν) :
    List.TFAE
      [IsExponentiallySpecial (fun t ω ↦ X t ω 0) 𝓕 P,
       IsLocIntegrableIncreasing 𝓕 P
         (lintegralRandomMeasure ν (fun _ _ x ↦ ‖Real.exp (x 0) - 1 - h x 0‖ₑ)),
       IsLocIntegrableIncreasing 𝓕 P
         (lintegralRandomMeasure ν
           (fun _ _ x ↦ if 1 < x 0 then ENNReal.ofReal (Real.exp (x 0)) else 0))] := by
  sorry

/-- §6.3. **Existence and uniqueness of the exponential compensator** (Jacod–Shiryaev Proposition
II.8.29): a real semimartingale `X` admits an exponential compensator `V` iff `X` is exponentially
special, and `V` is unique up to indistinguishability. -/
theorem exists_isExponentialCompensator_iff {X : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale X 𝓕 P) :
    (IsExponentiallySpecial X 𝓕 P ↔ ∃ V, IsExponentialCompensator X V 𝓕 P) ∧
      ∀ V V', IsExponentialCompensator X V 𝓕 P → IsExponentialCompensator X V' 𝓕 P →
        ∀ᵐ ω ∂P, ∀ t, V t ω = V' t ω := by
  sorry

/-- §6.3. **Formula for the exponential compensator in terms of characteristics**: for an
exponentially special real semimartingale `X` with characteristics `(B, C, ν)` relative to `h`
and exponential compensator `V`, the predictable finite-variation process
`K = B + ½ C + (e^x − 1 − h(x)) * ν` satisfies `ΔK > −1` and `e^V = ℰ(K)` up to
indistinguishability. -/
theorem exponentialCompensator_exp_eq_doleansDadeExp
    {h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} (hh : IsTruncationFunction h)
    {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} {C : ℝ≥0 → Ω → Matrix (Fin 1) (Fin 1) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin 1))}
    (hchar : IsCharacteristics 𝓕 P h X B C ν) (hadm : IsAdmissibleTriplet 𝓕 h B C ν)
    {V : ℝ≥0 → Ω → ℝ} (hV : IsExponentialCompensator (fun t ω ↦ X t ω 0) V 𝓕 P) :
    let K : ℝ≥0 → Ω → ℝ := fun t ω ↦
      B t ω 0 + (1 / 2 : ℝ) * C t ω 0 0 +
        integralRandomMeasure ν (fun _ _ x ↦ Real.exp (x 0) - 1 - h x 0) t ω
    (∀ᵐ ω ∂P, ∀ t, -1 < Δ (K · ω) t) ∧
      ∀ᵐ ω ∂P, ∀ t, Real.exp (V t ω) = doleansDadeExpReal K 𝓕 P t ω := by
  sorry

end ExponentiallySpecial

end TauCetiRoadmap.SemimartingaleCharacteristics
