/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Martingale.ClassD
public import TauCeti.Probability.Process.Filtration.Natural
public import TauCeti.Probability.Process.Filtration.NullAugmentation
public import TauCeti.Probability.Process.SkorokhodSpace.Basic
public import TauCetiRoadmap.GeneralTheoryOfProcesses.Suggested
public import TauCetiRoadmap.SemimartingaleIntegration.Suggested
public import TauCetiRoadmap.SemimartingaleCharacteristics.Suggested

/-!
# Semimartingale Girsanov theorems, martingale problems, and martingale representation: suggested signatures

These signatures are suggested forms, not an exhaustive checklist. `README.md` is the definitive
roadmap.

The file follows the six layers of `README.md` (Jacod–Shiryaev, *Limit Theorems for Stochastic
Processes*, 2nd ed., Chapter III §§1–7; Dellacherie–Meyer, *Probabilities and Potential, Part B*,
VII.48–50 and VIII.46–58; Lépingle–Mémin 1978, Kazamaki 1979, Yan 1982, Kallsen–Shiryaev 2002,
and Protter–Shimbo 2008). Time is `ℝ≥0`, mark spaces `(E, mE)` are nonempty standard Borel spaces,
and finite-dimensional state spaces are `EuclideanSpace ℝ (Fin d)`. All definitions and structures
have real bodies with no `sorry`; target theorems are stated with `sorry`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal RealInnerProductSpace Function Matrix
open TauCetiRoadmap.GeneralTheoryOfProcesses TauCetiRoadmap.SemimartingaleIntegration
open TauCetiRoadmap.SemimartingaleCharacteristics
open scoped TauCetiRoadmap.SemimartingaleIntegration
open scoped TauCetiRoadmap.SemimartingaleCharacteristics

namespace TauCetiRoadmap.SemimartingaleGirsanovAndMartingaleProblems

/-! ## Layer 1: Martingale problems and local uniqueness -/

/-! ### §1.1 General and random-measure martingale problems -/

section GeneralAndRMMartingaleProblems

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]

/-- §1.1. A probability measure `P` on a raw filtered space `(Ω, mΩ, 𝓕₀)` solves the **general
martingale problem** associated with initial σ-field `ℋ ≤ 𝓕₀ 0`, initial probability `P_H`, and a
family `𝓜` of optional real processes (Jacod–Shiryaev Definition III.1.3) if `P` agrees with
`P_H` on `ℋ` and every `X ∈ 𝓜` is a local martingale on the completed basis
`(𝓕₀.nullAugment P, P.completion)`. -/
def IsMartingaleProblemSolution (𝓕₀ : Filtration ℝ≥0 mΩ) (ℋ : MeasurableSpace Ω)
    (P_H : @Measure Ω ℋ) (𝓜 : Set (ℝ≥0 → Ω → ℝ)) (P : @Measure Ω mΩ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ A : Set Ω, MeasurableSet[ℋ] A → P A = P_H A) ∧
    ∀ X ∈ 𝓜, IsLocalMartingale (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ X t ω)
      (𝓕₀.nullAugment P) P.completion

/-- §1.1. Uniform measure-free `P̃`-σ-finiteness of a random measure `μ` (Jacod–Shiryaev
III.1.7–III.1.8): there is a strictly positive finite-valued `P̃`-measurable `V` with
`(V * μ)_∞(ω) < ∞` for every `ω`, making `μ` `P̃`-σ-finite under every probability measure on
`(Ω, mΩ)`. -/
def HasUniformPredictableBound (𝓕₀ : Filtration ℝ≥0 mΩ) (μ : Ω → Measure (ℝ≥0 × E)) : Prop :=
  ∃ V : ℝ≥0 → Ω → E → ℝ≥0∞, IsPredictableFunction 𝓕₀ V ∧
    (∀ s ω x, 0 < V s ω x ∧ V s ω x < ∞) ∧ ∀ ω, ∫⁻ p, V p.1 ω p.2 ∂(μ ω) < ∞

/-- §1.1. A probability measure `P` on `(Ω, mΩ)` solves the **random-measure martingale problem**
`𝒮(ℋ, μ | P_H; ν)` (Jacod–Shiryaev Definition III.1.9) if `P` agrees with `P_H` on `ℋ` and `ν` is
the predictable compensator of `μ` on `(𝓕₀.nullAugment P, P.completion)`. -/
structure IsRMMartingaleProblemSolution (𝓕₀ : Filtration ℝ≥0 mΩ) (ℋ : MeasurableSpace Ω)
    (P_H : @Measure Ω ℋ) (μ ν : Ω → Measure (ℝ≥0 × E)) (P : @Measure Ω mΩ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  init_eq : ∀ A : Set Ω, MeasurableSet[ℋ] A → P A = P_H A
  isCompensator : IsRandomMeasureCompensator (𝓕₀.nullAugment P) P.completion
    (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ μ ω)
    (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ ν ω)

/-- §1.1. A **multivariate point process** on `(Ω, mΩ, 𝓕₀)` with marks in `E` (Jacod–Shiryaev
Definition III.1.23): an optional `ℕ ∪ {∞}`-valued random measure with at most one mark at each
time and finitely many points in `[0, t] × E` for every `ω` and `t`. -/
structure IsMultivariatePointProcess (𝓕₀ : Filtration ℝ≥0 mΩ)
    (μ : Ω → Measure (ℝ≥0 × E)) : Prop where
  isOptionalRandomMeasure : IsOptionalRandomMeasure 𝓕₀ μ
  atom_le_one : ∀ ω (t : ℝ≥0), μ ω ({t} ×ˢ Set.univ) ≤ 1
  nat_or_top : ∀ ω (A : Set (ℝ≥0 × E)), MeasurableSet A → μ ω A = ∞ ∨ ∃ n : ℕ, μ ω A = n
  finite_Iic : ∀ ω (t : ℝ≥0), μ ω (Set.Iic t ×ˢ Set.univ) < ∞

/-- §1.1. The `n`-th event time `T_n(ω) = inf {t : μ(ω; [0, t] × E) ≥ n}` of a multivariate point
process `μ` (with `T_0 = 0`, in `WithTop ℝ≥0`; Jacod–Shiryaev III.1.24). -/
noncomputable def mppEventTime (μ : Ω → Measure (ℝ≥0 × E)) (n : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  if n = 0 then (0 : WithTop ℝ≥0)
  else sInf {u : WithTop ℝ≥0 | ∃ t : ℝ≥0, (t : WithTop ℝ≥0) = u ∧
    (n : ℝ≥0∞) ≤ μ ω (Set.Iic t ×ˢ Set.univ)}

/-- §1.1. `(Ω, mΩ, 𝓕₀)` is **generated by `(ℋ, μ)`** (Jacod–Shiryaev III.1.25): `ℋ ≤ 𝓕₀ 0`,
`mΩ = ⨆ t, 𝓕₀ t`, and `𝓕₀` is the right-continuous filtration generated by `ℋ` and the counts
`μ([0, r] × B)`. -/
structure IsGeneratedByRM (𝓕₀ : Filtration ℝ≥0 mΩ) (ℋ : MeasurableSpace Ω)
    (μ : Ω → Measure (ℝ≥0 × E)) : Prop where
  le_zero : ℋ ≤ 𝓕₀ 0
  ambient_eq : mΩ = ⨆ t : ℝ≥0, 𝓕₀ t
  filtration_eq : ∀ t : ℝ≥0,
    𝓕₀ t = ⨅ (s : ℝ≥0) (_ : t < s),
      (ℋ ⊔ ⨆ (r : ℝ≥0) (_ : r ≤ s) (B : Set E) (_ : MeasurableSet B),
        MeasurableSpace.comap (fun ω ↦ μ ω (Set.Iic r ×ˢ B)) inferInstance)

/-- §1.1. **Reduction of a random-measure martingale problem to a process martingale problem and
convexity** (Jacod–Shiryaev Propositions III.1.10 and III.1.13): under
`HasUniformPredictableBound 𝓕₀ μ`, there exists a strictly positive `P̃`-measurable weight `V` with
`(V * μ)_∞ < ∞` everywhere such that `P ∈ 𝒮(ℋ, μ | P_H; ν)` (with `(V * ν)_t < ∞` everywhere) iff
`P` solves the general martingale problem for `{(W V) * μ − (W V) * ν}` over bounded nonnegative
`P̃`-measurable `W`; moreover `𝒮(ℋ, μ | P_H; ν)` is convex. -/
theorem isRMMartingaleProblemSolution_iff_and_convex
    {𝓕₀ : Filtration ℝ≥0 mΩ} [𝓕₀.IsRightContinuous]
    {ℋ : MeasurableSpace Ω} (hℋ : ℋ ≤ 𝓕₀ 0) {P_H : @Measure Ω ℋ}
    {μ ν : Ω → Measure (ℝ≥0 × E)}
    (hμ_opt : IsOptionalRandomMeasure 𝓕₀ μ) (hμ_ub : HasUniformPredictableBound 𝓕₀ μ)
    (hν_pred : IsPredictableRandomMeasure 𝓕₀ ν) :
    (∃ V : ℝ≥0 → Ω → E → ℝ,
      IsPredictableFunction 𝓕₀ V ∧ (∀ t ω x, 0 < V t ω x) ∧
      (∀ ω, ∫⁻ p, ‖V p.1 ω p.2‖ₑ ∂(μ ω) < ∞) ∧
      ∀ P : @Measure Ω mΩ,
        (IsRMMartingaleProblemSolution 𝓕₀ ℋ P_H μ ν P ∧
          ∀ t ω, ∫⁻ p in Set.Iic t ×ˢ Set.univ, ‖V p.1 ω p.2‖ₑ ∂(ν ω) < ∞) ↔
        (∀ t ω, ∫⁻ p in Set.Iic t ×ˢ Set.univ, ‖V p.1 ω p.2‖ₑ ∂(ν ω) < ∞) ∧
          IsMartingaleProblemSolution 𝓕₀ ℋ P_H
            {X | ∃ W : ℝ≥0 → Ω → E → ℝ, IsPredictableFunction 𝓕₀ W ∧
              (∀ t ω x, 0 ≤ W t ω x ∧ W t ω x ≤ 1) ∧
              X = fun t ω ↦
                integralRandomMeasure μ (fun s ω' x ↦ W s ω' x * V s ω' x) t ω -
                  integralRandomMeasure ν (fun s ω' x ↦ W s ω' x * V s ω' x) t ω} P) ∧
    (∀ {P Q : @Measure Ω mΩ} {a b : ℝ≥0}, a + b = 1 →
      IsRMMartingaleProblemSolution 𝓕₀ ℋ P_H μ ν P →
      IsRMMartingaleProblemSolution 𝓕₀ ℋ P_H μ ν Q →
      IsRMMartingaleProblemSolution 𝓕₀ ℋ P_H μ ν (a • P + b • Q)) := by
  sorry

/-- §1.1. **Extended Poisson martingale problem and uniqueness** (Jacod–Shiryaev Theorem III.1.14):
for a deterministic σ-finite intensity `m`, `P ∈ 𝒮(ℋ, μ | P_H; m)` iff `P|_ℋ = P_H` and `μ` is an
extended Poisson random measure of intensity `m` under `(𝓕₀.nullAugment P, P.completion)`. When
`(Ω, mΩ, 𝓕₀)` is generated by `(ℋ, μ)`, there is at most one solution. -/
theorem isRMMartingaleProblemSolution_extendedPoisson_iff_and_unique
    [StandardBorelSpace E] [Nonempty E]
    {𝓕₀ : Filtration ℝ≥0 mΩ} [𝓕₀.IsRightContinuous]
    {ℋ : MeasurableSpace Ω} (hℋ : ℋ ≤ 𝓕₀ 0) {P_H : @Measure Ω ℋ}
    {μ : Ω → Measure (ℝ≥0 × E)} (hμ_opt : IsOptionalRandomMeasure 𝓕₀ μ)
    (hμ_atom : ∀ ω t, μ ω ({t} ×ˢ Set.univ) ≤ 1)
    (hμ_nat : ∀ ω (A : Set (ℝ≥0 × E)), MeasurableSet A → μ ω A = ∞ ∨ ∃ n : ℕ, μ ω A = n)
    (hμ_ub : HasUniformPredictableBound 𝓕₀ μ)
    {m : Measure (ℝ≥0 × E)} [SigmaFinite m] (hm0 : m ({0} ×ˢ Set.univ) = 0) :
    (∀ P : @Measure Ω mΩ, [IsProbabilityMeasure P] →
      (IsRMMartingaleProblemSolution 𝓕₀ ℋ P_H μ (fun _ ↦ m) P ↔
        (∀ A : Set Ω, MeasurableSet[ℋ] A → P A = P_H A) ∧
        IsExtendedPoissonRandomMeasure (𝓕₀.nullAugment P) P.completion
          (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ μ ω) m)) ∧
    (IsGeneratedByRM 𝓕₀ ℋ μ →
      ∀ P Q : @Measure Ω mΩ,
        IsRMMartingaleProblemSolution 𝓕₀ ℋ P_H μ (fun _ ↦ m) P →
        IsRMMartingaleProblemSolution 𝓕₀ ℋ P_H μ (fun _ ↦ m) Q → P = Q) := by
  sorry

/-- §1.1. **Explicit compensator of a multivariate point process from conditional event laws**
(Jacod–Shiryaev Theorem III.1.33, eq. III.1.34): on `(Ω, mΩ, 𝓕₀)` generated by `(ℋ, μ)`, given
regular conditional laws `G_n` of `(T_{n+1}, Z_{n+1})` given
`𝒢(n) = ℋ ∨ σ(T_1, Z_1, …, T_n, Z_n)`, the `P`-compensator of `μ` is given almost surely by
`ν(dt, dx) = ∑_n 1_{(T_n, T_{n+1}]}(t) G_n([t, ∞] × E)⁻¹ G_n(dt, dx)`. -/
theorem multivariatePointProcess_compensator_from_condLaw
    [StandardBorelSpace E] [Nonempty E]
    {𝓕₀ : Filtration ℝ≥0 mΩ} [𝓕₀.IsRightContinuous] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℋ : MeasurableSpace Ω} {μ : Ω → Measure (ℝ≥0 × E)}
    (hμ : IsMultivariatePointProcess 𝓕₀ μ) (hgen : IsGeneratedByRM 𝓕₀ ℋ μ)
    {Z : ℕ → Ω → E}
    (hrepr : ∀ ω, μ ω = Measure.sum fun n : {n : ℕ // 0 < n ∧ mppEventTime μ n ω ≠ ⊤} ↦
      Measure.dirac ((mppEventTime μ n.1 ω).untop n.2.2, Z n.1 ω))
    {𝒢 : ℕ → MeasurableSpace Ω}
    (h𝒢0 : 𝒢 0 = ℋ)
    (h𝒢succ : ∀ n, 𝒢 (n + 1) =
      𝒢 n ⊔ MeasurableSpace.comap (mppEventTime μ (n + 1)) inferInstance ⊔
        MeasurableSpace.comap (Z (n + 1)) mE)
    (h𝒢_le : ∀ n, 𝒢 n ≤ mΩ)
    {G : (n : ℕ) → @Kernel Ω (WithTop ℝ≥0 × E) (𝒢 n) inferInstance}
    (hG_markov : ∀ n, IsMarkovKernel (G n))
    (hG_cond : ∀ n (A : Set (WithTop ℝ≥0 × E)), MeasurableSet A →
      (fun ω ↦ (G n ω A).toReal) =ᵐ[P]
        P[(fun ω ↦ A.indicator (1 : WithTop ℝ≥0 × E → ℝ) (mppEventTime μ (n + 1) ω, Z (n + 1) ω)) |
          𝒢 n]) :
    ∃ ν : @NullMeasurableSpace Ω mΩ P → Measure (ℝ≥0 × E),
      IsRandomMeasureCompensator (𝓕₀.nullAugment P) P.completion
        (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ μ ω) ν ∧
      ∀ᵐ ω ∂P, ∀ W : ℝ≥0 → E → ℝ≥0∞, Measurable (Function.uncurry W) →
        ∫⁻ p, W p.1 p.2 ∂(ν ω) =
          ∑' n : ℕ, ∫⁻ q in {q : WithTop ℝ≥0 × E |
              mppEventTime μ n ω < q.1 ∧ q.1 ≤ mppEventTime μ (n + 1) ω ∧ q.1 ≠ ⊤},
            (G n ω (Set.Ici q.1 ×ˢ Set.univ))⁻¹ *
              (if h : q.1 = ⊤ then 0 else W (q.1.untop h) q.2) ∂(G n ω) := by
  sorry

/-- §1.1. **Uniqueness for the multivariate point-process martingale problem** (Jacod–Shiryaev
Theorem III.1.26 and Corollary III.1.21): on `(Ω, mΩ, 𝓕₀)` generated by `(ℋ, μ)`,
`𝒮(ℋ, μ | P_H; ν)` has at most one solution. -/
theorem multivariatePointProcess_martingaleProblem_unique
    [StandardBorelSpace E] [Nonempty E]
    {𝓕₀ : Filtration ℝ≥0 mΩ} [𝓕₀.IsRightContinuous]
    {ℋ : MeasurableSpace Ω} {P_H : @Measure Ω ℋ}
    {μ : Ω → Measure (ℝ≥0 × E)} (hμ : IsMultivariatePointProcess 𝓕₀ μ)
    (hgen : IsGeneratedByRM 𝓕₀ ℋ μ)
    {ν : Ω → Measure (ℝ≥0 × E)} (hν : IsPredictableRandomMeasure 𝓕₀ ν)
    {P Q : @Measure Ω mΩ}
    (hP : IsRMMartingaleProblemSolution 𝓕₀ ℋ P_H μ ν P)
    (hQ : IsRMMartingaleProblemSolution 𝓕₀ ℋ P_H μ ν Q) :
    P = Q := by
  sorry

end GeneralAndRMMartingaleProblems

/-! ### §1.2 Semimartingale martingale problems, convexity, and jump-diffusion equivalence -/

section SemimartingaleProblems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}

/-- §1.2. A probability measure `P` on a raw right-continuous filtered space `(Ω, mΩ, 𝓕₀)` solves
the **semimartingale martingale problem** `𝒮(ℋ, X | P_H; B, C, ν)` relative to truncation `h`
(Jacod–Shiryaev Definition III.2.4) if `P` agrees with `P_H` on `ℋ` and `X` has characteristics
`(B, C, ν)` on the completed basis `(𝓕₀.nullAugment P, P.completion)`. -/
structure IsSemimartingaleProblemSolution (𝓕₀ : Filtration ℝ≥0 mΩ) [𝓕₀.IsRightContinuous]
    (ℋ : MeasurableSpace Ω) (P_H : @Measure Ω ℋ)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)))
    (P : @Measure Ω mΩ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  init_eq : ∀ A : Set Ω, MeasurableSet[ℋ] A → P A = P_H A
  isCharacteristics :
    haveI : IsProbabilityMeasure P := isProbabilityMeasure
    IsCharacteristics (𝓕₀.nullAugment P) P.completion h
      (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ X t ω)
      (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ B t ω)
      (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ C t ω)
      (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ ν ω)

/-- §1.2. `(Ω, mΩ, 𝓕₀)` is **generated by `(ℋ, X)`** (Jacod–Shiryaev III.2.12): `ℋ ≤ 𝓕₀ 0`,
`mΩ = ⨆ t, 𝓕₀ t`, and `𝓕₀ = (Filtration.natural X hX_meas ⊔ Filtration.const ℝ≥0 ℋ hℋ).rightCont`.
-/
structure IsGeneratedByProcess (𝓕₀ : Filtration ℝ≥0 mΩ) (ℋ : MeasurableSpace Ω)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop where
  le_zero : ℋ ≤ 𝓕₀ 0
  stronglyMeasurable : ∀ t, StronglyMeasurable[mΩ] (X t)
  ambient_eq : mΩ = ⨆ t : ℝ≥0, 𝓕₀ t
  filtration_eq :
    𝓕₀ = (Filtration.natural X stronglyMeasurable ⊔
      Filtration.const ℝ≥0 ℋ (le_zero.trans (𝓕₀.le 0))).rightCont

/-- §1.2. Borel coefficients `(β, γ, δ)` of a `d`-dimensional **jump-diffusion SDE** driven by an
`m`-dimensional standard Wiener process and a Poisson random measure on `ℝ≥0 × E` of intensity
`dt ⊗ F(dz)` (Jacod–Shiryaev III.2.21). -/
structure JumpDiffusionCoefficients (d m : ℕ) (E : Type*) [MeasurableSpace E] where
  drift : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  diffusion : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin m) ℝ
  jump : ℝ≥0 → EuclideanSpace ℝ (Fin d) → E → EuclideanSpace ℝ (Fin d)
  measurable_drift : Measurable (Function.uncurry drift)
  measurable_diffusion : Measurable (Function.uncurry diffusion)
  measurable_jump : Measurable fun p : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × E ↦ jump p.1.1 p.1.2 p.2

/-- §1.2. Candidate canonical jump-diffusion triplet `(B, C, ν)` on `Cadlag (EuclideanSpace ℝ (Fin d))`
associated to `(β, γ, δ)` and `F` (Jacod–Shiryaev Definition III.2.18, eqs. III.2.19 and III.2.27):
`B_t(ω) = ∫_0^t β(s, ω_{s-}) ds`, `C_t(ω) = ∫_0^t (γ γᵀ)(s, ω_{s-}) ds`, and
`ν(ω; ds, dy) = ds ⊗ ((F.map (δ(s, ω_{s-}, ·))).restrict {0}ᶜ)(dy)`. Evaluating at `ω_{s-}`
ensures `𝓕₀`-predictability while agreeing `ds`-a.e. with `ω_s` on every càdlàg path. -/
noncomputable def jumpDiffusionTriplet {m : ℕ} {E : Type*} [MeasurableSpace E]
    (coeff : JumpDiffusionCoefficients d m E) (F : Measure E) :
    (ℝ≥0 → Cadlag (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) ×
    (ℝ≥0 → Cadlag (EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin d) ℝ) ×
    (Cadlag (EuclideanSpace ℝ (Fin d)) → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))) :=
  (fun t ω ↦ ∫ s in Set.Iic t, coeff.drift s (Function.leftLim (⇑ω) s) ∂nnvolume,
   fun t ω ↦ Matrix.of fun i j ↦
     ∫ s in Set.Iic t, (∑ k : Fin m, coeff.diffusion s (Function.leftLim (⇑ω) s) i k *
       coeff.diffusion s (Function.leftLim (⇑ω) s) j k) ∂nnvolume,
   fun ω ↦ nnvolume.bind fun s ↦
     ((F.map (coeff.jump s (Function.leftLim (⇑ω) s))).restrict {0}ᶜ).map fun y ↦ (s, y))

/-- §1.2. A **solution-process** `Y` to the jump-diffusion SDE (Jacod–Shiryaev Definition III.2.24a,
eq. III.2.25) on a completed stochastic basis `(Ω', mΩ', 𝓕', P')` driven by a continuous
`m`-dimensional standard filtered Wiener process `W` and an extended Poisson random measure `p` of
intensity `nnvolume ⊗ F`. -/
structure IsJumpSDEStrongSolution {Ω' E : Type*} {mΩ' : MeasurableSpace Ω'} {m : ℕ}
    [MeasurableSpace E] (𝓕' : Filtration ℝ≥0 mΩ') (P' : Measure Ω')
    [IsProbabilityMeasure P'] [𝓕'.IsRightContinuous] [𝓕'.IsComplete P']
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (coeff : JumpDiffusionCoefficients d m E) (F : Measure E)
    (W : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin m))
    (p : Ω' → Measure (ℝ≥0 × E))
    (ξ : Ω' → EuclideanSpace ℝ (Fin d))
    (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)) : Prop where
  stronglyAdapted_Y : StronglyAdapted 𝓕' Y
  isCadlag_Y : ∀ ω', IsCadlag (Y · ω')
  measurable_init : StronglyMeasurable[𝓕' 0] ξ
  wiener_W : (∀ ω', Continuous (W · ω')) ∧ (∀ ω', W 0 ω' = 0) ∧
    IsFilteredPII 𝓕' P' W ∧ IsGaussianProcess W P' ∧ Martingale W 𝓕' P' ∧
    ∀ i j, ∀ᵐ ω' ∂P', ∀ t : ℝ≥0,
      predQuadCovariation (fun s ω ↦ W s ω i) (fun s ω ↦ W s ω j) P' 𝓕' t ω' =
        if i = j then (t : ℝ) else 0
  poisson_p : IsExtendedPoissonRandomMeasure 𝓕' P' p (nnvolume.prod F)
  drift_integrable : ∀ᵐ ω' ∂P', ∀ t : ℝ≥0,
    IntegrableOn (fun s ↦ coeff.drift s (Y s ω')) (Set.Iic t) nnvolume
  diffusion_integrable : ∀ i k,
    IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun s ω' ↦ coeff.diffusion s (leftLimProcess Y s ω') i k)
      (fun s ω' ↦ W s ω' k) 𝓕' P'
  smallJump_inGloc : ∀ i,
    InGloc 𝓕' P' p (fun _ ↦ nnvolume.prod F)
      (fun s ω' z ↦ h (coeff.jump s (leftLimProcess Y s ω') z) i)
  largeJump_integrable : ∀ᵐ ω' ∂P', ∀ t : ℝ≥0,
    ∫⁻ q in Set.Iic t ×ˢ Set.univ,
      ‖coeff.jump q.1 (leftLimProcess Y q.1 ω') q.2 -
        h (coeff.jump q.1 (leftLimProcess Y q.1 ω') q.2)‖ₑ ∂(p ω') < ∞
  ae_eq : ∀ᵐ ω' ∂P', ∀ t i,
    Y t ω' i = ξ ω' i +
      (∫ s in Set.Iic t, coeff.drift s (Y s ω') i ∂nnvolume) +
      (∑ k : Fin m,
        semimartIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
          (fun s ω'' ↦ coeff.diffusion s (leftLimProcess Y s ω'') i k)
          (fun s ω'' ↦ W s ω'' k) 𝓕' P' t ω') +
      compensatedRMIntegral 𝓕' P' p (fun _ ↦ nnvolume.prod F)
        (fun s ω'' z ↦ h (coeff.jump s (leftLimProcess Y s ω'') z) i) t ω' +
      integralRandomMeasure p
        (fun s ω'' z ↦ coeff.jump s (leftLimProcess Y s ω'') z i -
          h (coeff.jump s (leftLimProcess Y s ω'') z) i) t ω'

/-- §1.2. **Reduction to a general martingale problem and convexity** (Jacod–Shiryaev Theorem
III.2.7 and Corollary III.2.8): for an admissible triplet `(B, C, ν)` relative to `h`,
`P ∈ 𝒮(ℋ, X | P_H; B, C, ν)` iff `P` solves the general martingale problem for
`{M(h)^i, M(h)^i M(h)^j − C̃^{ij}(h), g * μ^X − g * ν}`; consequently `𝒮(ℋ, X | P_H; B, C, ν)` is
convex. -/
theorem isSemimartingaleProblemSolution_iff_and_convex
    {𝓕₀ : Filtration ℝ≥0 mΩ} [𝓕₀.IsRightContinuous]
    {ℋ : MeasurableSpace Ω} (hℋ : ℋ ≤ 𝓕₀ 0) {P_H : @Measure Ω ℋ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : StronglyAdapted 𝓕₀ X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hadm : IsAdmissibleTriplet 𝓕₀ h B C ν) :
    let M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
      fun t ω ↦ truncatedProcess h X t ω - X 0 ω - B t ω
    let 𝓜 : Set (ℝ≥0 → Ω → ℝ) :=
      {Y | (∃ i : Fin d, Y = fun t ω ↦ M t ω i) ∨
           (∃ i j : Fin d, Y = fun t ω ↦ M t ω i * M t ω j - modifiedSecondChar h B C ν t ω i j) ∨
           (∃ g : EuclideanSpace ℝ (Fin d) → ℝ, IsVanishingNearZero g ∧
             Y = fun t ω ↦ integralRandomMeasure (jumpMeasure X) (fun _ _ x ↦ g x) t ω -
               integralRandomMeasure ν (fun _ _ x ↦ g x) t ω)}
    (∀ P : @Measure Ω mΩ,
      IsSemimartingaleProblemSolution 𝓕₀ ℋ P_H h X B C ν P ↔
        IsMartingaleProblemSolution 𝓕₀ ℋ P_H 𝓜 P) ∧
    (∀ {P Q : @Measure Ω mΩ} {a b : ℝ≥0}, a + b = 1 →
      IsSemimartingaleProblemSolution 𝓕₀ ℋ P_H h X B C ν P →
      IsSemimartingaleProblemSolution 𝓕₀ ℋ P_H h X B C ν Q →
      IsSemimartingaleProblemSolution 𝓕₀ ℋ P_H h X B C ν (a • P + b • Q)) := by
  sorry

/-- §1.2. **PII and `ℋ`-PII martingale problems** (Jacod–Shiryaev Theorems III.2.16–III.2.17):
on `(Ω, mΩ, 𝓕₀)` generated by `(ℋ, X)` with `X 0` `ℋ`-measurable, an `ℋ`-measurable admissible
triplet `(B, C, ν)` has at most one solution `P ∈ 𝒮(ℋ, X | P_H; B, C, ν)` (under which `X − X_0`
is an `ℋ`-PII). On canonical càdlàg path space with a deterministic admissible triplet `(B, C, ν)`
and any initial probability `η` on `ℝ^d`, there exists a unique solution. -/
theorem isSemimartingaleProblemSolution_pii_and_conditionalPII
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h) :
    (∀ {𝓕₀ : Filtration ℝ≥0 mΩ} [𝓕₀.IsRightContinuous]
        {ℋ : MeasurableSpace Ω} (P_H : @Measure Ω ℋ)
        (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (_hX_cadlag : ∀ ω, IsCadlag (X · ω))
        (_hX0_meas : Measurable[ℋ] (X 0)) (_hgen : IsGeneratedByProcess 𝓕₀ ℋ X)
        (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
        (ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))),
      IsAdmissibleTriplet 𝓕₀ h B C ν →
      (∀ t, Measurable[ℋ] (B t)) → (∀ t, Measurable[ℋ] (C t)) →
      (∀ A : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), MeasurableSet A →
        Measurable[ℋ] (fun ω ↦ ν ω A)) →
      ∀ P Q : @Measure Ω mΩ,
        IsSemimartingaleProblemSolution 𝓕₀ ℋ P_H h X B C ν P →
        IsSemimartingaleProblemSolution 𝓕₀ ℋ P_H h X B C ν Q → P = Q) ∧
    (∀ (B : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (C : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ)
        (ν : Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)))
        (η : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure η],
      letI mD : MeasurableSpace (Cadlag (EuclideanSpace ℝ (Fin d))) :=
        ⨆ t : ℝ≥0, MeasurableSpace.comap
          (fun ω : Cadlag (EuclideanSpace ℝ (Fin d)) ↦ ω t) inferInstance
      let X : ℝ≥0 → Cadlag (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
        fun t ω ↦ ω t
      have hX_meas : ∀ t, StronglyMeasurable[mD] (X t) := fun t ↦
        (measurable_iff_comap_le.mpr (le_iSup (fun s : ℝ≥0 ↦
          MeasurableSpace.comap (fun ω : Cadlag (EuclideanSpace ℝ (Fin d)) ↦ ω s) inferInstance)
          t)).stronglyMeasurable
      let 𝓕₀ : Filtration ℝ≥0 mD := (Filtration.natural X hX_meas).rightCont
      IsAdmissibleTriplet 𝓕₀ h (fun t _ ↦ B t) (fun t _ ↦ C t) (fun _ ↦ ν) →
      ∃! P : @Measure (Cadlag (EuclideanSpace ℝ (Fin d))) mD,
        ∃ hP : IsProbabilityMeasure P,
          haveI : IsProbabilityMeasure P := hP
          P.map (X 0) = η ∧
          IsCharacteristics (𝓕₀.nullAugment P) P.completion h
            (fun t (ω : @NullMeasurableSpace (Cadlag (EuclideanSpace ℝ (Fin d))) mD P) ↦ X t ω)
            (fun t _ ↦ B t) (fun t _ ↦ C t) (fun _ ↦ ν)) := by
  sorry

/-- §1.2. **Equivalence of weak jump-SDE solutions and canonical jump-diffusion martingale
problems** (Jacod–Shiryaev Theorem III.2.26): on canonical path space
`Cadlag (EuclideanSpace ℝ (Fin d))`, for an atomless infinite σ-finite mark measure `F` on a
standard Borel mark space `E` and `m`-dimensional driving Brownian motion, a probability measure
`P` with initial law `η` solves the jump-diffusion martingale problem for
`jumpDiffusionTriplet coeff F` iff `P` is the path law of a solution-process `Y` on some
stochastic basis `(Ω', mΩ', 𝓕', P')`. -/
theorem jumpSDEWeakSolution_iff_martingaleProblem {m : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E]
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    (coeff : JumpDiffusionCoefficients d m E)
    {F : Measure E} [SigmaFinite F] [NoAtoms F] (hF_inf : F Set.univ = ∞)
    (η : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure η] :
    let mD : MeasurableSpace (Cadlag (EuclideanSpace ℝ (Fin d))) :=
      ⨆ t : ℝ≥0, MeasurableSpace.comap
        (fun ω : Cadlag (EuclideanSpace ℝ (Fin d)) ↦ ω t) inferInstance
    let X : ℝ≥0 → Cadlag (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
      fun t ω ↦ ω t
    have hX_meas : ∀ t, StronglyMeasurable[mD] (X t) := fun t ↦
      (measurable_iff_comap_le.mpr (le_iSup (fun s : ℝ≥0 ↦
        MeasurableSpace.comap (fun ω : Cadlag (EuclideanSpace ℝ (Fin d)) ↦ ω s) inferInstance)
        t)).stronglyMeasurable
    let 𝓕c : Filtration ℝ≥0 mD := (Filtration.natural X hX_meas).rightCont
    let T := jumpDiffusionTriplet coeff F
    IsAdmissibleTriplet 𝓕c h T.1 T.2.1 T.2.2 →
    ∀ P : @Measure (Cadlag (EuclideanSpace ℝ (Fin d))) mD,
      (letI : MeasurableSpace (Cadlag (EuclideanSpace ℝ (Fin d))) := mD
       ∃ hP : IsProbabilityMeasure P,
         haveI : IsProbabilityMeasure P := hP
         P.map (fun ω ↦ ω 0) = η ∧
         IsCharacteristics (𝓕c.nullAugment P) P.completion h
           (fun t (ω : @NullMeasurableSpace _ mD P) ↦ X t ω)
           (fun t (ω : @NullMeasurableSpace _ mD P) ↦ T.1 t ω)
           (fun t (ω : @NullMeasurableSpace _ mD P) ↦ T.2.1 t ω)
           (fun (ω : @NullMeasurableSpace _ mD P) ↦ T.2.2 ω)) ↔
      (letI : MeasurableSpace (Cadlag (EuclideanSpace ℝ (Fin d))) := mD
       ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (𝓕' : Filtration ℝ≥0 mΩ')
         (P' : Measure Ω') (_ : IsProbabilityMeasure P') (_ : 𝓕'.IsRightContinuous)
         (_ : 𝓕'.IsComplete P')
         (W : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin m))
         (p : Ω' → Measure (ℝ≥0 × E))
         (ξ : Ω' → EuclideanSpace ℝ (Fin d))
         (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)),
         P'.map ξ = η ∧
         IsJumpSDEStrongSolution 𝓕' P' h coeff F W p ξ Y ∧
         P = P'.map (fun ω' ↦ Cadlag.ofFun (Y · ω'))) := by
  sorry

end SemimartingaleProblems

/-! ### §1.3 Strict stopping times, stopped martingale problems, and local uniqueness -/

section LocalUniqueness

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E] {d : ℕ}

/-- §1.3. The unright-continuous raw filtration `𝓕^0_t = ℋ ⊔ σ(X_r : r ≤ t)` generated by an
initial σ-algebra `ℋ` and a process `X` (Jacod–Shiryaev III.2.12i). -/
def rawProcessFiltration (ℋ : MeasurableSpace Ω) (hℋ : ℋ ≤ mΩ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX_meas : ∀ t, StronglyMeasurable[mΩ] (X t)) : Filtration ℝ≥0 mΩ :=
  Filtration.natural X hX_meas ⊔ Filtration.const ℝ≥0 ℋ hℋ

/-- §1.3. A **strict stopping time** relative to an unright-continuous filtration `𝓕_raw`
(Jacod–Shiryaev Definition III.2.35): `{T ≤ t} ∈ 𝓕_raw t` for every `t : ℝ≥0`. -/
def IsStrictStoppingTime (𝓕_raw : Filtration ℝ≥0 mΩ) (T : Ω → WithTop ℝ≥0) : Prop :=
  IsStoppingTime 𝓕_raw T

/-- §1.3. The strict stopped σ-algebra `(𝓕_raw)_T` associated to a strict stopping time `T`
(Jacod–Shiryaev Definition III.2.35). -/
@[instance_reducible]
def strictStoppedMeasurableSpace (𝓕_raw : Filtration ℝ≥0 mΩ) (T : Ω → WithTop ℝ≥0)
    (hT : IsStrictStoppingTime 𝓕_raw T) : MeasurableSpace Ω :=
  hT.measurableSpace

/-- §1.3. The **stopped random measure** `ν^T(ω; ds, dx) = 1_{s ≤ T(ω)} ν(ω; ds, dx)`
(Jacod–Shiryaev §III.2d, p. 160). -/
noncomputable def stoppedRandomMeasure (ν : Ω → Measure (ℝ≥0 × E)) (T : Ω → WithTop ℝ≥0)
    (ω : Ω) : Measure (ℝ≥0 × E) :=
  (ν ω).restrict {p : ℝ≥0 × E | (p.1 : WithTop ℝ≥0) ≤ T ω}

/-- §1.3. **Local uniqueness** for the semimartingale martingale problem
`𝒮(ℋ, X | P_H; B, C, ν)` on `𝓕₀ = 𝓕_raw.rightCont` (Jacod–Shiryaev Definition III.2.37): for
every strict stopping time `T` relative to `𝓕_raw`, any two solutions of the stopped martingale
problem `𝒮(ℋ, X^T | P_H; B^T, C^T, ν^T)` coincide on `(𝓕_raw)_T`. -/
def HasLocalUniqueness (𝓕_raw : Filtration ℝ≥0 mΩ) (ℋ : MeasurableSpace Ω) (P_H : @Measure Ω ℋ)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ (T : Ω → WithTop ℝ≥0) (hT : IsStrictStoppingTime 𝓕_raw T) (P Q : @Measure Ω mΩ),
    IsSemimartingaleProblemSolution 𝓕_raw.rightCont ℋ P_H h
      (stoppedProcess X T) (stoppedProcess B T) (stoppedProcess C T) (stoppedRandomMeasure ν T) P →
    IsSemimartingaleProblemSolution 𝓕_raw.rightCont ℋ P_H h
      (stoppedProcess X T) (stoppedProcess B T) (stoppedProcess C T) (stoppedRandomMeasure ν T) Q →
    ∀ A : Set Ω, MeasurableSet[strictStoppedMeasurableSpace 𝓕_raw T hT] A → P A = Q A

/-- §1.3. The canonical time-shift operator `(θ_t ω)(u) = ω(t + u)` on `Cadlag E`
(Jacod–Shiryaev III.2.38). -/
noncomputable def cadlagShift {E : Type*} [TopologicalSpace E] (t : ℝ≥0) (ω : Cadlag E) :
    Cadlag E :=
  Cadlag.ofFun (fun u ↦ ω (t + u))

/-- §1.3. **Shift-compatible family of triplets** `(p_t B, p_t C, p_t ν)` on canonical càdlàg path
space (Jacod–Shiryaev eq. III.2.39) relative to `cadlagShift`. -/
structure IsShiftCompatibleTriplet
    (B : ℝ≥0 → Cadlag (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (C : ℝ≥0 → Cadlag (EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin d) ℝ)
    (ν : Cadlag (EuclideanSpace ℝ (Fin d)) → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)))
    (pB : ℝ≥0 → ℝ≥0 → Cadlag (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (pC : ℝ≥0 → ℝ≥0 → Cadlag (EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin d) ℝ)
    (pν : ℝ≥0 → Cadlag (EuclideanSpace ℝ (Fin d)) → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))) :
    Prop where
  shift_B : ∀ (t s : ℝ≥0) (ω : Cadlag (EuclideanSpace ℝ (Fin d))),
    pB t s (cadlagShift t ω) = B (t + s) ω - B t ω
  shift_C : ∀ (t s : ℝ≥0) (ω : Cadlag (EuclideanSpace ℝ (Fin d))),
    pC t s (cadlagShift t ω) = C (t + s) ω - C t ω
  shift_ν : ∀ (t s : ℝ≥0) (ω : Cadlag (EuclideanSpace ℝ (Fin d)))
    (A : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet A →
    pν t (cadlagShift t ω) (Set.Ioc 0 s ×ˢ A) = ν ω (Set.Ioc t (t + s) ×ˢ A)

/-- §1.3. **Local uniqueness implies global uniqueness** (Jacod–Shiryaev §III.2d, p. 160):
specializing `HasLocalUniqueness` to `T ≡ ⊤` gives equality of any two solutions on
`mΩ = ⨆ t, 𝓕_raw t`. -/
theorem HasLocalUniqueness.unique
    {𝓕_raw : Filtration ℝ≥0 mΩ} {ℋ : MeasurableSpace Ω} {P_H : @Measure Ω ℋ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hloc : HasLocalUniqueness 𝓕_raw ℋ P_H h X B C ν) (hmΩ : mΩ = ⨆ t, 𝓕_raw t)
    {P Q : @Measure Ω mΩ}
    (hP : IsSemimartingaleProblemSolution 𝓕_raw.rightCont ℋ P_H h X B C ν P)
    (hQ : IsSemimartingaleProblemSolution 𝓕_raw.rightCont ℋ P_H h X B C ν Q) :
    P = Q := by
  sorry

/-- §1.3. **Markov-type pasting criterion for local uniqueness** (Jacod–Shiryaev Theorem III.2.40):
on canonical càdlàg path space, a shift-compatible admissible family `(p_t B, p_t C, p_t ν)`
equipped with a measurable Markov kernel `P_{x, t}` solving each shifted martingale problem from
`x` at time `t`, together with global uniqueness at a single initial state `x` at `t = 0`, yields
local uniqueness at `x`. -/
theorem hasLocalUniqueness_of_markov_kernel
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {B : ℝ≥0 → Cadlag (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    {C : ℝ≥0 → Cadlag (EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin d) ℝ}
    {ν : Cadlag (EuclideanSpace ℝ (Fin d)) → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    {pB : ℝ≥0 → ℝ≥0 → Cadlag (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    {pC : ℝ≥0 → ℝ≥0 → Cadlag (EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin d) ℝ}
    {pν : ℝ≥0 → Cadlag (EuclideanSpace ℝ (Fin d)) → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hshift : IsShiftCompatibleTriplet B C ν pB pC pν) :
    letI mD : MeasurableSpace (Cadlag (EuclideanSpace ℝ (Fin d))) :=
      ⨆ t : ℝ≥0, MeasurableSpace.comap
        (fun ω : Cadlag (EuclideanSpace ℝ (Fin d)) ↦ ω t) inferInstance
    let X : ℝ≥0 → Cadlag (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
      fun t ω ↦ ω t
    have hX_meas : ∀ t, StronglyMeasurable[mD] (X t) := fun t ↦
      (measurable_iff_comap_le.mpr (le_iSup (fun s : ℝ≥0 ↦
        MeasurableSpace.comap (fun ω : Cadlag (EuclideanSpace ℝ (Fin d)) ↦ ω s) inferInstance)
        t)).stronglyMeasurable
    let ℋ : MeasurableSpace (Cadlag (EuclideanSpace ℝ (Fin d))) :=
      MeasurableSpace.comap (X 0) inferInstance
    have hℋ : ℋ ≤ mD := le_iSup (fun s : ℝ≥0 ↦
      MeasurableSpace.comap (fun ω : Cadlag (EuclideanSpace ℝ (Fin d)) ↦ ω s) inferInstance) 0
    let 𝓕_raw : Filtration ℝ≥0 mD := rawProcessFiltration ℋ hℋ X hX_meas
    (∀ t, IsAdmissibleTriplet 𝓕_raw.rightCont h (pB t) (pC t) (pν t)) →
    (∀ s, Measurable[mD.prod inferInstance]
      (fun q : Cadlag (EuclideanSpace ℝ (Fin d)) × ℝ≥0 ↦ pB q.2 s q.1)) →
    (∀ s, Measurable[mD.prod inferInstance]
      (fun q : Cadlag (EuclideanSpace ℝ (Fin d)) × ℝ≥0 ↦ pC q.2 s q.1)) →
    (∀ A : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), MeasurableSet A →
      Measurable[mD.prod inferInstance]
        (fun q : Cadlag (EuclideanSpace ℝ (Fin d)) × ℝ≥0 ↦ pν q.2 q.1 A)) →
    ∀ (Pker : @Kernel (EuclideanSpace ℝ (Fin d) × ℝ≥0) (Cadlag (EuclideanSpace ℝ (Fin d)))
        inferInstance mD),
      IsMarkovKernel Pker →
      (∀ x t,
        let δx : @Measure (Cadlag (EuclideanSpace ℝ (Fin d))) ℋ := (Pker (x, t)).trim hℋ
        Pker (x, t) {ω | X 0 ω = x} = 1 ∧
        IsSemimartingaleProblemSolution 𝓕_raw.rightCont ℋ δx h X (pB t) (pC t) (pν t)
          (Pker (x, t))) →
      ∀ x : EuclideanSpace ℝ (Fin d),
        let δx : @Measure (Cadlag (EuclideanSpace ℝ (Fin d))) ℋ := (Pker (x, 0)).trim hℋ
        (∀ Q : @Measure (Cadlag (EuclideanSpace ℝ (Fin d))) mD,
          IsSemimartingaleProblemSolution 𝓕_raw.rightCont ℋ δx h X B C ν Q → Q = Pker (x, 0)) →
        HasLocalUniqueness 𝓕_raw ℋ δx h X B C ν := by
  sorry

/-- §1.3. **Local uniqueness for PIIs** (Jacod–Shiryaev Corollary III.2.42): on canonical càdlàg
path space, every deterministic admissible triplet `(B, C, ν)` has local uniqueness. -/
theorem hasLocalUniqueness_pii
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {B : ℝ≥0 → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ}
    {ν : Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))} :
    letI mD : MeasurableSpace (Cadlag (EuclideanSpace ℝ (Fin d))) :=
      ⨆ t : ℝ≥0, MeasurableSpace.comap
        (fun ω : Cadlag (EuclideanSpace ℝ (Fin d)) ↦ ω t) inferInstance
    let X : ℝ≥0 → Cadlag (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
      fun t ω ↦ ω t
    have hX_meas : ∀ t, StronglyMeasurable[mD] (X t) := fun t ↦
      (measurable_iff_comap_le.mpr (le_iSup (fun s : ℝ≥0 ↦
        MeasurableSpace.comap (fun ω : Cadlag (EuclideanSpace ℝ (Fin d)) ↦ ω s) inferInstance)
        t)).stronglyMeasurable
    let ℋ : MeasurableSpace (Cadlag (EuclideanSpace ℝ (Fin d))) :=
      MeasurableSpace.comap (X 0) inferInstance
    have hℋ : ℋ ≤ mD := le_iSup (fun s : ℝ≥0 ↦
      MeasurableSpace.comap (fun ω : Cadlag (EuclideanSpace ℝ (Fin d)) ↦ ω s) inferInstance) 0
    let 𝓕_raw : Filtration ℝ≥0 mD := rawProcessFiltration ℋ hℋ X hX_meas
    IsAdmissibleTriplet 𝓕_raw.rightCont h (fun t _ ↦ B t) (fun t _ ↦ C t) (fun _ ↦ ν) →
    ∀ P_H : @Measure (Cadlag (EuclideanSpace ℝ (Fin d))) ℋ,
      HasLocalUniqueness 𝓕_raw ℋ P_H h X (fun t _ ↦ B t) (fun t _ ↦ C t) (fun _ ↦ ν) := by
  sorry

end LocalUniqueness

/-! ## Layer 2: Local absolute continuity and general Girsanov theorems -/

/-! ### §2.1 Local absolute continuity and the density process -/

section DensityProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- §2.1. **Local absolute continuity** `P' ≪_loc P` on a raw filtration `𝓕₀` (Jacod–Shiryaev
Definition III.3.2): `P'|_{𝓕₀ t} ≪ P|_{𝓕₀ t}` for every `t : ℝ≥0`. -/
def IsLocallyAbsCont (𝓕₀ : Filtration ℝ≥0 mΩ) (P' P : @Measure Ω mΩ) : Prop :=
  ∀ t : ℝ≥0, P'.trim (𝓕₀.le t) ≪ P.trim (𝓕₀.le t)

/-- §2.1. **Local equivalence** `P' ~_loc P` on a raw filtration `𝓕₀`: mutual local absolute
continuity `P' ≪_loc P` and `P ≪_loc P'`. -/
def IsLocallyEquivalent (𝓕₀ : Filtration ℝ≥0 mΩ) (P' P : @Measure Ω mΩ) : Prop :=
  IsLocallyAbsCont 𝓕₀ P' P ∧ IsLocallyAbsCont 𝓕₀ P P'

/-- §2.1. The **density process** `Z` of `P'` relative to `P` on a raw filtration `𝓕₀`
(Jacod–Shiryaev Theorem III.3.4): a nonnegative càdlàg process adapted to the joint null
augmentation `𝓕₀.nullAugment (P + P')` that is a `(𝓕₀.nullAugment P, P.completion)`-martingale
representing `dP'|_{𝓕₀ t} / dP|_{𝓕₀ t}` for every `t : ℝ≥0`. Joint `(P + P')`-augmentation
preserves singular-tail `P' ≪_loc P`, yields unconditional càdlàg existence, and enforces
uniqueness up to both `P`- and `P'`-indistinguishability. -/
structure IsDensityProcess (𝓕₀ : Filtration ℝ≥0 mΩ) (P' P : @Measure Ω mΩ) (Z : ℝ≥0 → Ω → ℝ) :
    Prop where
  nonneg : ∀ t ω, 0 ≤ Z t ω
  isCadlag : ∀ ω, IsCadlag (Z · ω)
  adapted_joint : StronglyAdapted (𝓕₀.nullAugment (P + P'))
    (fun t (ω : @NullMeasurableSpace Ω mΩ (P + P')) ↦ Z t ω)
  martingale : Martingale (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ Z t ω)
    (𝓕₀.nullAugment P) P.completion
  density_eq : ∀ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕₀ t] A →
    P' A = ∫⁻ ω in A, ENNReal.ofReal (Z t ω) ∂P.completion

/-- §2.1. The **first zero / left-zero time** `R = inf {t : Z_t = 0 or Z_{t−} = 0}` of a
nonnegative càdlàg process `Z` (Jacod–Shiryaev Lemma III.3.6). -/
noncomputable def densityZeroTime (Z : ℝ≥0 → Ω → ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  sInf {u : WithTop ℝ≥0 | ∃ t : ℝ≥0, (t : WithTop ℝ≥0) = u ∧
    (Z t ω = 0 ∨ leftLimProcess Z t ω = 0)}

/-- §2.1. **Stopping-time characterization of `P' ≪_loc P`** (Jacod–Shiryaev Lemma III.3.3):
`P' ≪_loc P` iff there is a nondecreasing sequence of `𝓕₀`-stopping times `T_n` increasing to `⊤`
`P'`-a.s. with `P'|_{𝓕₀_{T_n}} ≪ P|_{𝓕₀_{T_n}}`. -/
theorem isLocallyAbsCont_iff_exists_stoppingTimes {𝓕₀ : Filtration ℝ≥0 mΩ}
    {P' P : Measure Ω} [IsProbabilityMeasure P'] [IsProbabilityMeasure P] :
    IsLocallyAbsCont 𝓕₀ P' P ↔
      ∃ T : ℕ → Ω → WithTop ℝ≥0,
        (∀ n, IsStoppingTime 𝓕₀ (T n)) ∧
        (∀ ω, Monotone (fun n ↦ T n ω)) ∧
        (∀ᵐ ω ∂P', ⨆ n, T n ω = ⊤) ∧
        ∀ n (hTn : IsStoppingTime 𝓕₀ (T n)),
          P'.trim hTn.measurableSpace_le ≪ P.trim hTn.measurableSpace_le := by
  sorry

/-- §2.1. **Existence, uniqueness, and stopping-time identities of the density process**
(Jacod–Shiryaev Theorem III.3.4): on a raw right-continuous filtration `𝓕₀`, if `P' ≪_loc P`,
there exists a density process `Z`, unique up to `P`- and `P'`-indistinguishability, satisfying
`dP'|_{𝓕_Q_T} = Z_T dP|_{𝓕_Q_T}` on `{T < ∞}` for `𝓕_Q`-stopping times `T` and
`dP'|_{𝓕_Q_{T−}} = Z_{T−} dP|_{𝓕_Q_{T−}}` on `{T < ∞}` for `𝓕_Q`-predictable times `T`
(where `𝓕_Q = 𝓕₀.nullAugment (P + P')`). -/
theorem exists_isDensityProcess {𝓕₀ : Filtration ℝ≥0 mΩ} [𝓕₀.IsRightContinuous]
    {P' P : Measure Ω} [IsProbabilityMeasure P'] [IsProbabilityMeasure P]
    (hlac : IsLocallyAbsCont 𝓕₀ P' P) :
    let 𝓕_Q := 𝓕₀.nullAugment (P + P')
    (∃ Z : ℝ≥0 → Ω → ℝ, IsDensityProcess 𝓕₀ P' P Z) ∧
    (∀ Z Z', IsDensityProcess 𝓕₀ P' P Z → IsDensityProcess 𝓕₀ P' P Z' →
      (∀ᵐ ω ∂P, ∀ t, Z t ω = Z' t ω) ∧ (∀ᵐ ω ∂P', ∀ t, Z t ω = Z' t ω)) ∧
    (∀ Z, IsDensityProcess 𝓕₀ P' P Z →
      (∀ (T : Ω → WithTop ℝ≥0) (hT : IsStoppingTime 𝓕_Q T) (A : Set Ω),
        MeasurableSet[hT.measurableSpace] A →
        P'.completion (A ∩ {ω | T ω ≠ ⊤}) =
          ∫⁻ ω in A ∩ {ω | T ω ≠ ⊤}, ENNReal.ofReal (stoppedValue Z T ω) ∂P.completion) ∧
      (∀ (T : Ω → WithTop ℝ≥0), IsPredictableTime 𝓕_Q T → ∀ A : Set Ω,
        MeasurableSet[leftMeasurableSpace 𝓕_Q T] A →
        P'.completion (A ∩ {ω | T ω ≠ ⊤}) =
          ∫⁻ ω in A ∩ {ω | T ω ≠ ⊤},
            ENNReal.ofReal (stoppedValue (leftLimProcess Z) T ω) ∂P.completion)) := by
  sorry

/-- §2.1. **Positivity, absorption at zero, uniform integrability, and predictable transfer**
(Jacod–Shiryaev Proposition III.3.5, Lemmas III.3.6–III.3.7): on a raw right-continuous filtration
`𝓕₀` with joint augmentation `𝓕_Q = 𝓕₀.nullAugment (P + P')`, `R = densityZeroTime Z` is an
`𝓕_Q`-stopping time with `Z = 0` on `[[R, ∞[[` `P`-a.s., `inf_t Z_t > 0` and `R = ⊤` `P'`-a.s.,
`P' ≪ P` on `⨆ t, 𝓕₀ t` iff `Z` is bounded `P'`-a.s. iff `Z` is `P`-uniformly integrable, and two
`𝓕_Q`-predictable processes are `P'`-indistinguishable iff they agree `P`-a.s. on `{Z₋ > 0}`. -/
theorem IsDensityProcess.properties {𝓕₀ : Filtration ℝ≥0 mΩ} [𝓕₀.IsRightContinuous]
    {P' P : Measure Ω} [IsProbabilityMeasure P'] [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsDensityProcess 𝓕₀ P' P Z) :
    let 𝓕_Q := 𝓕₀.nullAugment (P + P')
    IsStoppingTime 𝓕_Q (densityZeroTime Z) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, densityZeroTime Z ω ≤ (t : WithTop ℝ≥0) → Z t ω = 0) ∧
    (∀ᵐ ω ∂P', ∃ ε > 0, ∀ t : ℝ≥0, ε ≤ Z t ω) ∧
    (∀ᵐ ω ∂P', densityZeroTime Z ω = ⊤) ∧
    List.TFAE
      [P'.trim (iSup_le 𝓕₀.le) ≪ P.trim (iSup_le 𝓕₀.le),
       ∀ᵐ ω ∂P', BddAbove (Set.range (Z · ω)),
       UniformIntegrable (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ Z t ω) 1 P.completion] ∧
    ∀ {F : Type*} [NormedAddCommGroup F] (X Y : ℝ≥0 → Ω → F),
      IsStronglyPredictable 𝓕_Q X → IsStronglyPredictable 𝓕_Q Y →
      ((∀ᵐ ω ∂P', ∀ t, X t ω = Y t ω) ↔
        ∀ᵐ ω ∂P, ∀ t, 0 < leftLimProcess Z t ω → X t ω = Y t ω) := by
  sorry

end DensityProcess

/-! ### §2.2 Girsanov–Meyer and Lenglart theorems for local martingales -/

section GirsanovLocalMartingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- §2.2. The **Girsanov–Meyer predictable transform** `M − (Z₋⁻¹ 1_{Z₋ > 0}) ● A`
(Jacod–Shiryaev eq. III.3.12; Dellacherie–Meyer VII.49a) evaluated against a jointly predictable
version `A` of `⟨M, Z⟩`. -/
noncomputable def girsanovPredictableTransform (M Z A : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  M t ω - stieltjesIntegralProcess (ContinuousLinearMap.mul ℝ ℝ)
    (fun s ω ↦ if 0 < leftLimProcess Z s ω then (leftLimProcess Z s ω)⁻¹ else 0) A t ω

/-- §2.2. The **Lenglart–Dellacherie–Meyer optional-bracket transform** `M − (Z⁻¹ 1_{Z > 0}) ● Q`
(Dellacherie–Meyer VII.49b, eq. 49.2) evaluated against a jointly adapted version `Q` of `[M, Z]`.
-/
noncomputable def girsanovOptionalTransform (M Z Q : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  M t ω - stieltjesIntegralProcess (ContinuousLinearMap.mul ℝ ℝ)
    (fun s ω ↦ if 0 < Z s ω then (Z s ω)⁻¹ else 0) Q t ω

/-- §2.2. **Bayes martingale transfer, local-martingale criterion, and generalized Bayes formula**
(Jacod–Shiryaev Proposition III.3.8, eq. III.3.9, Corollary III.3.10; Dellacherie–Meyer VII.48):
for a jointly `𝓕_Q`-adapted càdlàg `M'` and density process `Z` of `P' ≪_loc P`,
`M'` is a `P'`-martingale iff `M' Z` is a `P`-martingale, `M' Z ∈ ℳ_loc(P)` (or `(M' Z)^{T_n} ∈ ℳ_loc(P)`
for `T_n = inf {t : Z_t < (n + 1)⁻¹}`) implies `M' ∈ ℳ_loc(P')` (with equivalence under `P' ~_loc P`),
and `Z_t E'[Y | 𝓕₀ t] = E[Y Z_s | 𝓕₀ t]` `P'`-a.s. for `t ≤ s`. -/
theorem IsDensityProcess.martingale_iff_mul_and_bayes {𝓕₀ : Filtration ℝ≥0 mΩ} [𝓕₀.IsRightContinuous]
    {P' P : Measure Ω} [IsProbabilityMeasure P'] [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsDensityProcess 𝓕₀ P' P Z) :
    let 𝓕_Q := 𝓕₀.nullAugment (P + P')
    (∀ M' : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕_Q M' → (∀ ω, IsCadlag (M' · ω)) →
      (Martingale (fun t (ω : @NullMeasurableSpace Ω mΩ P') ↦ M' t ω)
          (𝓕₀.nullAugment P') P'.completion ↔
        Martingale (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ M' t ω * Z t ω)
          (𝓕₀.nullAugment P) P.completion) ∧
      (IsLocalMartingale (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ M' t ω * Z t ω)
          (𝓕₀.nullAugment P) P.completion →
        IsLocalMartingale (fun t (ω : @NullMeasurableSpace Ω mΩ P') ↦ M' t ω)
          (𝓕₀.nullAugment P') P'.completion) ∧
      ((∀ n : ℕ,
        let Tn : Ω → WithTop ℝ≥0 := fun ω ↦
          sInf {u : WithTop ℝ≥0 | ∃ t : ℝ≥0, (t : WithTop ℝ≥0) = u ∧ Z t ω < ((n : ℝ) + 1)⁻¹}
        IsLocalMartingale
          (stoppedProcess (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ M' t ω * Z t ω) Tn)
          (𝓕₀.nullAugment P) P.completion) →
        IsLocalMartingale (fun t (ω : @NullMeasurableSpace Ω mΩ P') ↦ M' t ω)
          (𝓕₀.nullAugment P') P'.completion) ∧
      (IsLocallyEquivalent 𝓕₀ P' P →
        (IsLocalMartingale (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ M' t ω * Z t ω)
            (𝓕₀.nullAugment P) P.completion ↔
          IsLocalMartingale (fun t (ω : @NullMeasurableSpace Ω mΩ P') ↦ M' t ω)
            (𝓕₀.nullAugment P') P'.completion))) ∧
    (∀ {t s : ℝ≥0}, t ≤ s → ∀ {Y : Ω → ℝ}, StronglyMeasurable[𝓕₀ s] Y → Integrable Y P' →
      (fun ω ↦ Z t ω * P'[Y | 𝓕₀ t] ω) =ᵐ[P'] P[fun ω ↦ Y ω * Z s ω | 𝓕₀ t]) := by
  sorry

/-- §2.2. **Girsanov–Meyer theorem for local martingales (predictable bracket form)**
(Jacod–Shiryaev Theorem III.3.11; Dellacherie–Meyer VII.49a): for a jointly `𝓕_Q`-adapted càdlàg
`P`-local martingale `M` with `M 0 = 0`, if `[M, Z]` has `P`-locally integrable variation then
there exist an `𝓕_Q`-predictable version `A` of `⟨M, Z⟩` and an `𝓕_Q`-predictable common version
`C_M` of `⟨Mᶜ⟩` such that `M' = girsanovPredictableTransform M Z A` is a
`(𝓕₀.nullAugment P', P'.completion)`-local martingale with `⟨(M')ᶜ⟩ = C_M = ⟨Mᶜ⟩`. Under
`P' ~_loc P`, `M` is `P'`-special iff `[M, Z]` has `P`-locally integrable variation. -/
theorem girsanov_localMartingale_predictable {𝓕₀ : Filtration ℝ≥0 mΩ} [𝓕₀.IsRightContinuous]
    {P' P : Measure Ω} [IsProbabilityMeasure P'] [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsDensityProcess 𝓕₀ P' P Z)
    {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ M t ω)
      (𝓕₀.nullAugment P) P.completion)
    (hM_ad : StronglyAdapted (𝓕₀.nullAugment (P + P')) M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hM0 : ∀ ω, M 0 ω = 0) :
    let 𝓕_Q := 𝓕₀.nullAugment (P + P')
    let Pc : @Measure Ω (eventuallyMeasurableSpace mΩ (ae P)) := P.completion
    let P'c : @Measure Ω (eventuallyMeasurableSpace mΩ (ae P')) := P'.completion
    (HasLocallyIntegrableVariation
        (semimartCovariation M Z (𝓕₀.nullAugment P) Pc) (𝓕₀.nullAugment P) Pc →
      ∃ A C_M : ℝ≥0 → Ω → ℝ,
        IsStronglyPredictable 𝓕_Q A ∧ IsStronglyPredictable 𝓕_Q C_M ∧
        (∀ᵐ ω ∂P, ∀ t, A t ω =
          compensator (semimartCovariation M Z (𝓕₀.nullAugment P) Pc) (𝓕₀.nullAugment P) Pc t ω) ∧
        let M' : ℝ≥0 → Ω → ℝ := girsanovPredictableTransform M Z A
        IsLocalMartingale M' (𝓕₀.nullAugment P') P'c ∧
        (∀ᵐ ω ∂P, ∀ t, C_M t ω =
          predQuadVariation (mΩ := eventuallyMeasurableSpace mΩ (ae P))
            (semimartContinuousPart M (𝓕₀.nullAugment P) Pc) Pc (𝓕₀.nullAugment P) t ω) ∧
        (∀ᵐ ω ∂P', ∀ t, C_M t ω =
          predQuadVariation (mΩ := eventuallyMeasurableSpace mΩ (ae P'))
            (semimartContinuousPart M' (𝓕₀.nullAugment P') P'c) P'c (𝓕₀.nullAugment P') t ω)) ∧
    (IsLocallyEquivalent 𝓕₀ P' P →
      (IsSpecialSemimartingale M (𝓕₀.nullAugment P') P'c ↔
        HasLocallyIntegrableVariation
          (semimartCovariation M Z (𝓕₀.nullAugment P) Pc) (𝓕₀.nullAugment P) Pc)) := by
  sorry

/-- §2.2. **Lenglart optional-bracket Girsanov and local-absolute-continuity invariance of
semimartingales and quadratic covariation** (Jacod–Shiryaev Theorem III.3.13; Dellacherie–Meyer
VII.49b, VII.50a):
(a) under `P' ≪_loc P`, every `𝓕_Q`-adapted `P`-semimartingale `X` stays a `P'`-semimartingale
    with `𝓕_Q`-adapted common versions of `[X^i, X^j]` and `[X, X]`;
(b) under `P' ~_loc P` (or more generally whenever `Z` never jumps to `0` simultaneously with `M`),
    every `𝓕_Q`-adapted `P`-local martingale `M` with `M 0 = 0` has an `𝓕_Q`-adapted càdlàg
    version `Q` of `[M, Z]` such that `girsanovOptionalTransform M Z Q` is a `P'`-local martingale
    without requiring `[M, Z] ∈ 𝒜_loc(P)`. -/
theorem girsanov_localMartingale_optional_and_semimartingale {d : ℕ}
    {𝓕₀ : Filtration ℝ≥0 mΩ} [𝓕₀.IsRightContinuous]
    {P' P : Measure Ω} [IsProbabilityMeasure P'] [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsDensityProcess 𝓕₀ P' P Z) :
    let 𝓕_Q := 𝓕₀.nullAugment (P + P')
    let Pc : @Measure Ω (eventuallyMeasurableSpace mΩ (ae P)) := P.completion
    let P'c : @Measure Ω (eventuallyMeasurableSpace mΩ (ae P')) := P'.completion
    (∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), StronglyAdapted 𝓕_Q X →
      IsSemimartingale X (𝓕₀.nullAugment P) Pc →
      IsSemimartingale X (𝓕₀.nullAugment P') P'c ∧
      (∃ Qnorm : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕_Q Qnorm ∧
        (∀ᵐ ω ∂P, ∀ t, Qnorm t ω = semimartQuadVariation X (𝓕₀.nullAugment P) Pc t ω) ∧
        (∀ᵐ ω ∂P', ∀ t, Qnorm t ω = semimartQuadVariation X (𝓕₀.nullAugment P') P'c t ω)) ∧
      ∀ i j : Fin d, ∃ Qij : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕_Q Qij ∧
        (∀ᵐ ω ∂P, ∀ t, Qij t ω =
          semimartCovariation (fun s ω ↦ X s ω i) (fun s ω ↦ X s ω j)
            (𝓕₀.nullAugment P) Pc t ω) ∧
        (∀ᵐ ω ∂P', ∀ t, Qij t ω =
          semimartCovariation (fun s ω ↦ X s ω i) (fun s ω ↦ X s ω j)
            (𝓕₀.nullAugment P') P'c t ω)) ∧
    (∀ M : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕_Q M →
      IsLocalMartingale M (𝓕₀.nullAugment P) Pc →
      (∀ ω, IsCadlag (M · ω)) → (∀ ω, M 0 ω = 0) →
      (IsLocallyEquivalent 𝓕₀ P' P ∨ ∀ᵐ ω ∂P, ∀ t, Z t ω = 0 → Δ (M · ω) t = 0) →
      ∃ Q : ℝ≥0 → Ω → ℝ, StronglyAdapted 𝓕_Q Q ∧ (∀ ω, IsCadlag (Q · ω)) ∧
        (∀ᵐ ω ∂P, ∀ t, Q t ω = semimartCovariation M Z (𝓕₀.nullAugment P) Pc t ω) ∧
        IsLocalMartingale (girsanovOptionalTransform M Z Q) (𝓕₀.nullAugment P') P'c) := by
  sorry

end GirsanovLocalMartingale

/-! ### §2.3 Girsanov theorems for random measures, semimartingales, and convex combinations -/

section GirsanovRandomMeasureAndSemimartingale

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]

/-- §2.3. The Doléans integral `M_μ^P(W) = E[∫ W dμ]` of a nonnegative function against a random
measure `μ` (Jacod–Shiryaev III.3.15). -/
noncomputable def rmDoleansIntegral (P : Measure Ω) (μ : Ω → Measure (ℝ≥0 × E))
    (W : ℝ≥0 → Ω → E → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ p, W p.1 ω p.2 ∂(μ ω) ∂P

/-- §2.3. Nonnegative **predictable conditional expectation under `M_μ^P`** (`W' = M_μ^P(W | P̃)`,
Jacod–Shiryaev eq. III.3.16): `W'` is `P̃`-measurable and satisfies `M_μ^P(W U) = M_μ^P(W' U)` for
every nonnegative `P̃`-measurable `U`. -/
def IsRMCondExp (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (μ : Ω → Measure (ℝ≥0 × E))
    (W W' : ℝ≥0 → Ω → E → ℝ≥0∞) : Prop :=
  IsPredictableFunction 𝓕 W' ∧
    ∀ U : ℝ≥0 → Ω → E → ℝ≥0∞, IsPredictableFunction 𝓕 U →
      rmDoleansIntegral P μ (fun s ω x ↦ W s ω x * U s ω x) =
        rmDoleansIntegral P μ (fun s ω x ↦ W' s ω x * U s ω x)

/-- §2.3. Real-valued generalized **predictable conditional expectation under `M_μ^P`**
(`W' = M_μ^P(W | P̃)`, Jacod–Shiryaev III.3.16 and §III.4b): `W` is `P̃`-σ-integrable under `M_μ^P`,
`W'` is `P̃`-measurable, and `M_μ^P(W U) = M_μ^P(W' U)` for every `P̃`-measurable `U` with
`M_μ^P(|W U|) < ∞`. -/
def IsRMCondExpReal (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (μ : Ω → Measure (ℝ≥0 × E))
    (W W' : ℝ≥0 → Ω → E → ℝ) : Prop :=
  IsPredictableFunction 𝓕 W' ∧
    (∃ A : ℕ → Set ((ℝ≥0 × Ω) × E),
      (∀ n, MeasurableSet[𝓕.predictable.prod mE] (A n)) ∧ (⋃ n, A n) = Set.univ ∧
      ∀ n, rmDoleansIntegral P μ
        (fun s ω x ↦ (A n).indicator (fun p ↦ ‖W p.1.1 p.1.2 p.2‖ₑ) ((s, ω), x)) < ∞) ∧
    ∀ U : ℝ≥0 → Ω → E → ℝ, IsPredictableFunction 𝓕 U →
      rmDoleansIntegral P μ (fun s ω x ↦ ‖W s ω x * U s ω x‖ₑ) < ∞ →
      rmDoleansIntegral P μ (fun s ω x ↦ ‖W' s ω x * U s ω x‖ₑ) < ∞ ∧
        ∫ ω, (∫ p, W p.1 ω p.2 * U p.1 ω p.2 ∂(μ ω)) ∂P =
          ∫ ω, (∫ p, W' p.1 ω p.2 * U p.1 ω p.2 ∂(μ ω)) ∂P

/-- §2.3. The weighted random measure `(Y · ν)(ω; dt, dx) = Y(t, ω, x) ν(ω; dt, dx)` for a
nonnegative real weight `Y` (Jacod–Shiryaev III.3.17). -/
noncomputable def weightedRandomMeasure (Y : ℝ≥0 → Ω → E → ℝ)
    (ν : Ω → Measure (ℝ≥0 × E)) (ω : Ω) : Measure (ℝ≥0 × E) :=
  (ν ω).withDensity fun p ↦ ENNReal.ofReal (Y p.1 ω p.2)

/-- §2.3. **Girsanov's theorem for random measures** (Jacod–Shiryaev Theorem III.3.17): on a raw
right-continuous filtration `𝓕₀` with joint augmentation `𝓕_Q = 𝓕₀.nullAugment (P + P')`, under
`P' ≪_loc P` with density process `Z`, an `𝓕_Q`-optional `P`-integer-valued random measure `μ` with
`𝓕_Q`-predictable `P`-compensator `ν` stays `P̃`-σ-finite under `P'`; an `𝓕_Q`-predictable
nonnegative real `Y` gives `ν' = Y · ν` `P'`-a.s. iff `1_{Z₋ > 0} · ν' = Y 1_{Z₋ > 0} · ν` `P`-a.s.
iff `Y Z₋ = M_μ^P(Z | P̃)`, and such a `Y` exists preserving `{a = 1} ⊆ {a' = 1}` identically. -/
theorem girsanov_randomMeasure [StandardBorelSpace E] [Nonempty E]
    {𝓕₀ : Filtration ℝ≥0 mΩ} [𝓕₀.IsRightContinuous]
    {P' P : Measure Ω} [IsProbabilityMeasure P'] [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsDensityProcess 𝓕₀ P' P Z)
    {μ ν : Ω → Measure (ℝ≥0 × E)}
    (hμ_opt : IsOptionalRandomMeasure (𝓕₀.nullAugment (P + P')) μ)
    (hν_pred : IsPredictableRandomMeasure (𝓕₀.nullAugment (P + P')) ν)
    (hμ : IsIntegerValuedRandomMeasure (𝓕₀.nullAugment P) P.completion
      (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ μ ω))
    (hν : IsRandomMeasureCompensator (𝓕₀.nullAugment P) P.completion
      (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ μ ω)
      (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ ν ω)) :
    let 𝓕_Q := 𝓕₀.nullAugment (P + P')
    IsPredictablySigmaFinite (𝓕₀.nullAugment P') P'.completion
      (fun (ω : @NullMeasurableSpace Ω mΩ P') ↦ μ ω) ∧
    (∀ (Y : ℝ≥0 → Ω → E → ℝ), IsPredictableFunction 𝓕_Q Y → (∀ t ω x, 0 ≤ Y t ω x) →
      ∀ ν' : Ω → Measure (ℝ≥0 × E), IsPredictableRandomMeasure 𝓕_Q ν' →
        IsRandomMeasureCompensator (𝓕₀.nullAugment P') P'.completion
          (fun (ω : @NullMeasurableSpace Ω mΩ P') ↦ μ ω)
          (fun (ω : @NullMeasurableSpace Ω mΩ P') ↦ ν' ω) →
        List.TFAE
          [∀ᵐ ω ∂P', ν' ω = weightedRandomMeasure Y ν ω,
           ∀ᵐ ω ∂P,
             weightedRandomMeasure (fun s ω _ ↦ if 0 < leftLimProcess Z s ω then 1 else 0) ν' ω =
             weightedRandomMeasure (fun s ω x ↦ if 0 < leftLimProcess Z s ω then Y s ω x else 0)
               ν ω,
           IsRMCondExp (𝓕₀.nullAugment P) P.completion
             (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ μ ω)
             (fun s (ω : @NullMeasurableSpace Ω mΩ P) _ ↦ ENNReal.ofReal (Z s ω))
             (fun s (ω : @NullMeasurableSpace Ω mΩ P) x ↦
               ENNReal.ofReal (Y s ω x * leftLimProcess Z s ω))]) ∧
    (∃ Y : ℝ≥0 → Ω → E → ℝ, IsPredictableFunction 𝓕_Q Y ∧ (∀ t ω x, 0 ≤ Y t ω x) ∧
      IsRandomMeasureCompensator (𝓕₀.nullAugment P') P'.completion
        (fun (ω : @NullMeasurableSpace Ω mΩ P') ↦ μ ω)
        (fun (ω : @NullMeasurableSpace Ω mΩ P') ↦ weightedRandomMeasure Y ν ω) ∧
      ∀ ω t, atomMass ν t ω = 1 → atomMass (weightedRandomMeasure Y ν) t ω = 1) := by
  sorry

/-- §2.3. **Girsanov's theorem for semimartingales** (Jacod–Shiryaev Theorem III.3.24 and Lemma
III.3.31): on a raw right-continuous filtration `𝓕₀` with `𝓕_Q = 𝓕₀.nullAugment (P + P')`, under
`P' ≪_loc P` with density process `Z`, for an `𝓕_Q`-adapted `P`-semimartingale `X` with
`𝓕_Q`-admissible `P`-characteristics `(B, C, ν)` and `C = c ● A`, there exist `𝓕_Q`-predictable
`(β, Y)` (`Y ≥ 0`) and a `P'`-first characteristic `B'` satisfying the finiteness bounds
`‖h(x)(Y − 1)‖ * ν ∈ 𝒜_loc⁺(P')`, `(βᵀ c β) ● A < ∞` `P'`-a.s., and
`B' = B + (c β) ● A + h(x)(Y − 1) * ν` `P'`-a.s., giving `P'`-characteristics `(B', C, Y · ν)`;
moreover `(β, Y)` is a valid Girsanov pair iff `Y Z₋ = M_{μ^X}^P(Z | P̃)` and
`⟨Zᶜ, X^{i, c}⟩ = ((c β)^i Z₋) ● A` `P`-a.s. -/
theorem girsanov_semimartingale {d : ℕ}
    {𝓕₀ : Filtration ℝ≥0 mΩ} [𝓕₀.IsRightContinuous]
    {P' P : Measure Ω} [IsProbabilityMeasure P'] [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsDensityProcess 𝓕₀ P' P Z)
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hX_ad : StronglyAdapted (𝓕₀.nullAugment (P + P')) X)
    (hadm : IsAdmissibleTriplet (𝓕₀.nullAugment (P + P')) h B C ν)
    (hchar : IsCharacteristics (𝓕₀.nullAugment P) P.completion h
      (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ X t ω)
      (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ B t ω)
      (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ C t ω)
      (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ ν ω))
    {A : ℝ≥0 → Ω → ℝ} {c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA_pred : IsStronglyPredictable (𝓕₀.nullAugment (P + P')) A)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA0 : ∀ ω, A 0 ω = 0)
    (hc_pred : IsStronglyPredictable (𝓕₀.nullAugment (P + P')) c)
    (hc_psd : ∀ t ω, (c t ω).PosSemidef)
    (hC_eq : ∀ ω t i j, C t ω i j =
      stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ↦ c s ω i j) (A · ω) t) :
    let 𝓕_Q := 𝓕₀.nullAugment (P + P')
    let Pc : @Measure Ω (eventuallyMeasurableSpace mΩ (ae P)) := P.completion
    let isValidPair (β : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
        (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
      IsStronglyPredictable 𝓕_Q β ∧ IsPredictableFunction 𝓕_Q Y ∧ (∀ t ω x, 0 ≤ Y t ω x) ∧
      IsLocIntegrableIncreasing (𝓕₀.nullAugment P') P'.completion
        (fun t (ω : @NullMeasurableSpace Ω mΩ P') ↦
          lintegralRandomMeasure ν (fun s ω x ↦ ‖(Y s ω x - 1) • h x‖ₑ) t ω) ∧
      (∀ᵐ ω ∂P', ∀ t : ℝ≥0,
        (∫⁻ s in Set.Ioc 0 t, ‖(c s ω).mulVec (β s ω)‖ₑ ∂(stieltjesMeasureOfMono (A · ω)) < ∞) ∧
        (∫⁻ s in Set.Ioc 0 t,
          ENNReal.ofReal (∑ i, ∑ j, β s ω i * c s ω i j * β s ω j)
            ∂(stieltjesMeasureOfMono (A · ω)) < ∞)) ∧
      ∃ B' : ℝ≥0 → @NullMeasurableSpace Ω mΩ P' → EuclideanSpace ℝ (Fin d),
        (∀ᵐ ω ∂P', ∀ t i,
          B' t ω i = B t ω i +
            stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
              (fun s ↦ ∑ j, c s ω i j * β s ω j) (A · ω) t +
            integralRandomMeasure ν (fun s ω x ↦ h x i * (Y s ω x - 1)) t ω) ∧
        IsCharacteristics (𝓕₀.nullAugment P') P'.completion h
          (fun t (ω : @NullMeasurableSpace Ω mΩ P') ↦ X t ω) B'
          (fun t (ω : @NullMeasurableSpace Ω mΩ P') ↦ C t ω)
          (fun (ω : @NullMeasurableSpace Ω mΩ P') ↦ weightedRandomMeasure Y ν ω)
    (∃ β Y, isValidPair β Y ∧
      ∀ ω t, atomMass ν t ω = 1 → atomMass (weightedRandomMeasure Y ν) t ω = 1) ∧
    ∀ β Y, IsStronglyPredictable 𝓕_Q β → IsPredictableFunction 𝓕_Q Y → (∀ t ω x, 0 ≤ Y t ω x) →
      (isValidPair β Y ↔
        IsRMCondExp (𝓕₀.nullAugment P) P.completion
          (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ jumpMeasure X ω)
          (fun s (ω : @NullMeasurableSpace Ω mΩ P) _ ↦ ENNReal.ofReal (Z s ω))
          (fun s (ω : @NullMeasurableSpace Ω mΩ P) x ↦
            ENNReal.ofReal (Y s ω x * leftLimProcess Z s ω)) ∧
        ∀ i : Fin d, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
          predQuadCovariation (mΩ := eventuallyMeasurableSpace mΩ (ae P))
            (semimartContinuousPart Z (𝓕₀.nullAugment P) Pc)
            (fun s ω ↦ semimartContinuousPart X (𝓕₀.nullAugment P) Pc s ω i)
            Pc (𝓕₀.nullAugment P) t ω =
          stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
            (fun s ↦ (∑ j, c s ω i j * β s ω j) * leftLimProcess Z s ω) (A · ω) t) := by
  sorry

/-- §2.3. **Characteristics of a convex combination of probability measures** (Jacod–Shiryaev
Theorem III.3.40 and Lemma III.3.38): for `P = α' • P' + α'' • P''` (`α', α'' > 0`, `α' + α'' = 1`),
`X` is a `P`-semimartingale whose characteristics are the `α' Z'₋` / `α'' Z''₋`-weighted
combinations of `(B', C', ν')` and `(B'', C'', ν'')`. -/
theorem characteristics_convexCombination {d : ℕ}
    {𝓕₀ : Filtration ℝ≥0 mΩ} [𝓕₀.IsRightContinuous]
    {P' P'' : Measure Ω} [IsProbabilityMeasure P'] [IsProbabilityMeasure P'']
    {α' α'' : ℝ≥0} (hα' : 0 < α') (hα'' : 0 < α'') (hsum : α' + α'' = 1)
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {B' B'' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {C' C'' : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν' ν'' : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hadm' : IsAdmissibleTriplet 𝓕₀ h B' C' ν') (hadm'' : IsAdmissibleTriplet 𝓕₀ h B'' C'' ν'')
    (hchar' : IsCharacteristics (𝓕₀.nullAugment P') P'.completion h
      (fun t (ω : @NullMeasurableSpace Ω mΩ P') ↦ X t ω)
      (fun t (ω : @NullMeasurableSpace Ω mΩ P') ↦ B' t ω)
      (fun t (ω : @NullMeasurableSpace Ω mΩ P') ↦ C' t ω)
      (fun (ω : @NullMeasurableSpace Ω mΩ P') ↦ ν' ω))
    (hchar'' : IsCharacteristics (𝓕₀.nullAugment P'') P''.completion h
      (fun t (ω : @NullMeasurableSpace Ω mΩ P'') ↦ X t ω)
      (fun t (ω : @NullMeasurableSpace Ω mΩ P'') ↦ B'' t ω)
      (fun t (ω : @NullMeasurableSpace Ω mΩ P'') ↦ C'' t ω)
      (fun (ω : @NullMeasurableSpace Ω mΩ P'') ↦ ν'' ω)) :
    let P : Measure Ω := α' • P' + α'' • P''
    haveI : IsProbabilityMeasure P := ⟨by simp [P, ← ENNReal.coe_add, hsum]⟩
    ∃ (Z' Z'' : ℝ≥0 → Ω → ℝ)
      (B : ℝ≥0 → @NullMeasurableSpace Ω mΩ P → EuclideanSpace ℝ (Fin d))
      (C : ℝ≥0 → @NullMeasurableSpace Ω mΩ P → Matrix (Fin d) (Fin d) ℝ),
      IsDensityProcess 𝓕₀ P' P Z' ∧
      IsDensityProcess 𝓕₀ P'' P Z'' ∧
      (∀ t ω, (α' : ℝ) * Z' t ω + (α'' : ℝ) * Z'' t ω = 1) ∧
      (∀ᵐ ω ∂P, ∀ t,
        B t ω =
          (α' : ℝ) • stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ)
            (leftLimProcess Z') B' t ω +
          (α'' : ℝ) • stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ)
            (leftLimProcess Z'') B'' t ω) ∧
      (∀ᵐ ω ∂P, ∀ t i j,
        C t ω i j =
          (α' : ℝ) * stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
            (fun s ↦ leftLimProcess Z' s ω) (fun s ↦ C' s ω i j) t +
          (α'' : ℝ) * stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
            (fun s ↦ leftLimProcess Z'' s ω) (fun s ↦ C'' s ω i j) t) ∧
      let ν : @NullMeasurableSpace Ω mΩ P → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)) :=
        fun ω ↦
          α' • weightedRandomMeasure (fun s ω _ ↦ leftLimProcess Z' s ω) ν' ω +
          α'' • weightedRandomMeasure (fun s ω _ ↦ leftLimProcess Z'' s ω) ν'' ω
      IsCharacteristics (𝓕₀.nullAugment P) P.completion h
        (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ X t ω) B C ν := by
  sorry

end GirsanovRandomMeasureAndSemimartingale

/-! ## Layer 3: Uniformly integrable criteria for Doléans-Dade exponentials with jumps -/

/-! ### §3.1 Supermartingale property, Lépingle–Mémin, and Protter–Shimbo criteria -/

section LepingleMeminAndProtterShimbo

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- §3.1. Extended-real exponential `exp : ℝ≥0∞ → ℝ≥0∞` sending `∞ ↦ ∞` (avoiding the
`∞.toReal = 0` artifact of `ENNReal.ofReal ∘ Real.exp ∘ ENNReal.toReal`). -/
noncomputable def ennrealExp (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ∞ then ∞ else ENNReal.ofReal (Real.exp x.toReal)

/-- §3.1. The nonnegative convex entropy jump function `f(x) = (1 + x) log(1 + x) − x` for
`x > −1` (equal to `1` at `x = −1` and `0` below `−1`; Lépingle–Mémin 1978), satisfying
`0 ≤ f(x) ≤ x²` for all `x > −1`. -/
noncomputable def lepingleMeminJumpFun (x : ℝ) : ℝ :=
  if -1 < x then (1 + x) * Real.log (1 + x) - x
  else if x = -1 then 1 else 0

/-- §3.1. The **Lépingle–Mémin predictable entropy process** `B^M` in `ℝ≥0∞`
(Lépingle–Mémin 1978, §III):
`B^M_t = ½ ⟨Mᶜ⟩_t + (lepingleMeminJumpFun * ν^M)_t`. -/
noncomputable def lepingleMeminPredictable (M : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
    (ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin 1))) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 / 2 : ℝ) * predQuadVariation (semimartContinuousPart M 𝓕 P) P 𝓕 t ω) +
    lintegralRandomMeasure ν (fun _ _ x ↦ ENNReal.ofReal (lepingleMeminJumpFun (x 0))) t ω

/-- §3.1. The **Lépingle–Mémin optional entropy process** `A^M` in `ℝ≥0∞`
(Lépingle–Mémin 1978, §II):
`A^M_t = ½ ⟨Mᶜ⟩_t + ∑_{s ≤ t} (log(1 + ΔM_s) − ΔM_s / (1 + ΔM_s))`. -/
noncomputable def lepingleMeminOptional (M : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
    (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 / 2 : ℝ) * predQuadVariation (semimartContinuousPart M 𝓕 P) P 𝓕 t ω) +
    ∑' s : Set.Iic t,
      ENNReal.ofReal (Real.log (1 + Δ (M · ω) s.1) - Δ (M · ω) s.1 / (1 + Δ (M · ω) s.1))

variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- §3.1. **Supermartingale property and class-`(D)` / `E[Z_∞] = 1` equivalence for `ℰ(M)`**:
for a real local martingale `M` with `M 0 = 0` and `ΔM ≥ −1`, `Z = ℰ(M)` is a nonnegative
supermartingale converging a.s. to an integrable `Z_∞` with `E[Z_∞] ≤ 1`; moreover `Z` is a
uniformly integrable martingale iff `Z` is of class `(D)` iff `E[Z_∞] = 1`. -/
theorem doleansDadeExpReal_supermartingale_and_ui_tfae {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hM0 : ∀ ω, M 0 ω = 0)
    (hjump : ∀ ω t, -1 ≤ Δ (M · ω) t) :
    let Z := doleansDadeExpReal M 𝓕 P
    Submartingale (-Z) 𝓕 P ∧ (∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω) ∧
      ∃ Z_inf : Ω → ℝ, Integrable Z_inf P ∧ (∀ ω, 0 ≤ Z_inf ω) ∧
        (∀ᵐ ω ∂P, Tendsto (Z · ω) atTop (𝓝 (Z_inf ω))) ∧
        ∫ ω, Z_inf ω ∂P ≤ 1 ∧
        List.TFAE
          [Martingale Z 𝓕 P ∧ UniformIntegrable Z 1 P,
           TauCeti.IsClassD Z 𝓕 P,
           ∫ ω, Z_inf ω ∂P = 1] := by
  sorry

/-- §3.1. **Lépingle–Mémin predictable criterion** (Lépingle–Mémin 1978, §III):
for a real local martingale `M` with `M 0 = 0`, `ΔM > −1`, and compensator `ν` of its jump
measure, `E[exp(B^M_∞)] < ∞` implies that `ℰ(M)` is a uniformly integrable martingale. -/
theorem lepingleMemin_predictable {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hM0 : ∀ ω, M 0 ω = 0)
    (hjump : ∀ ω t, -1 < Δ (M · ω) t)
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin 1))}
    (hν : IsRandomMeasureCompensator 𝓕 P
      (jumpMeasure (fun t ω ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ M t ω)) ν)
    (hB : ∫⁻ ω, ennrealExp (⨆ t, lepingleMeminPredictable M 𝓕 P ν t ω) ∂P < ∞) :
    Martingale (doleansDadeExpReal M 𝓕 P) 𝓕 P ∧
      UniformIntegrable (doleansDadeExpReal M 𝓕 P) 1 P := by
  sorry

/-- §3.1. **Lépingle–Mémin optional criterion** (Lépingle–Mémin 1978, §II):
for a real local martingale `M` with `M 0 = 0` and `ΔM > −1`, `E[exp(A^M_∞)] < ∞` implies that
`ℰ(M)` is a uniformly integrable martingale. -/
theorem lepingleMemin_optional {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hM0 : ∀ ω, M 0 ω = 0)
    (hjump : ∀ ω t, -1 < Δ (M · ω) t)
    (hA : ∫⁻ ω, ennrealExp (⨆ t, lepingleMeminOptional M 𝓕 P t ω) ∂P < ∞) :
    Martingale (doleansDadeExpReal M 𝓕 P) 𝓕 P ∧
      UniformIntegrable (doleansDadeExpReal M 𝓕 P) 1 P := by
  sorry

/-- §3.1. **Protter–Shimbo criterion** (Protter–Shimbo 2008, Theorem 9):
for a locally square-integrable martingale `M = Mᶜ + Mᵈ` with `M 0 = 0` and `ΔM > −1`,
`E[exp(½ ⟨Mᶜ⟩_∞ + ⟨Mᵈ⟩_∞)] < ∞` implies that `ℰ(M)` is a uniformly integrable martingale. -/
theorem protterShimbo_ui {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocallySquareIntegrable M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hM0 : ∀ ω, M 0 ω = 0)
    (hjump : ∀ ω t, -1 < Δ (M · ω) t)
    (hPS :
      let Mc := semimartContinuousPart M 𝓕 P
      let Md := fun t ω ↦ M t ω - Mc t ω
      ∫⁻ ω, ennrealExp (⨆ t, ENNReal.ofReal
        ((1 / 2 : ℝ) * predQuadVariation Mc P 𝓕 t ω + predQuadVariation Md P 𝓕 t ω)) ∂P < ∞) :
    Martingale (doleansDadeExpReal M 𝓕 P) 𝓕 P ∧
      UniformIntegrable (doleansDadeExpReal M 𝓕 P) 1 P := by
  sorry

end LepingleMeminAndProtterShimbo

/-! ### §3.2 Kazamaki criteria with jumps and constructive Girsanov change of measure -/

section KazamakiAndConstructiveGirsanov

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- §3.2. The nonnegative negative-jump Kazamaki penalty
`ψ(x) = (log(1 + x) − ½ x − x / (2(1 + x))) 1_{−1 < x < 0}` (Lépingle–Mémin 1978, §III). -/
noncomputable def kazamakiJumpPenalty (x : ℝ) : ℝ :=
  if -1 < x ∧ x < 0 then Real.log (1 + x) - (1 / 2 : ℝ) * x - x / (2 * (1 + x)) else 0

/-- §3.2. The **Lépingle–Mémin jump-penalized Kazamaki process**
`K^M_t = ½ M_t + ∑_{s ≤ t, ΔM_s < 0} kazamakiJumpPenalty(ΔM_s)` (Lépingle–Mémin 1978, §III). -/
noncomputable def lepingleMeminKazamakiProcess (M : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) * M t ω + ∑' s : Set.Iic t, kazamakiJumpPenalty (Δ (M · ω) s.1)

variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- §3.2. **Lépingle–Mémin Kazamaki criteria for `ℰ(M)` with general, nonnegative, and
bounded-below jumps** (Lépingle–Mémin 1978, §III):
(a) `sup_{τ bdd} E[exp(K^M_τ)] < ∞` implies `ℰ(M)` is a uniformly integrable martingale;
(b) if `ΔM ≥ 0`, `sup_{τ bdd} E[exp(½ M_τ)] < ∞` suffices;
(c) if `ΔM ≥ −1 + δ` (`δ ∈ (0, 1]`),
    `sup_{τ bdd} E[exp(½ M_τ + ((1 − δ)/(2 δ²)) ∑_{s ≤ τ, ΔM_s < 0} (ΔM_s)²)] < ∞` suffices. -/
theorem doleansDadeExpReal_ui_of_kazamaki_jumps {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hM0 : ∀ ω, M 0 ω = 0)
    (hjump : ∀ ω t, -1 < Δ (M · ω) t) :
    ((⨆ τ : {T : Ω → WithTop ℝ≥0 // IsStoppingTime 𝓕 T ∧ ∃ N : ℝ≥0, ∀ ω, T ω ≤ N},
        ∫⁻ ω, ENNReal.ofReal
          (Real.exp (stoppedValue (lepingleMeminKazamakiProcess M) τ.1 ω)) ∂P < ∞) →
      Martingale (doleansDadeExpReal M 𝓕 P) 𝓕 P ∧
        UniformIntegrable (doleansDadeExpReal M 𝓕 P) 1 P) ∧
    ((∀ ω t, 0 ≤ Δ (M · ω) t) →
      (⨆ τ : {T : Ω → WithTop ℝ≥0 // IsStoppingTime 𝓕 T ∧ ∃ N : ℝ≥0, ∀ ω, T ω ≤ N},
        ∫⁻ ω, ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * stoppedValue M τ.1 ω)) ∂P < ∞) →
      Martingale (doleansDadeExpReal M 𝓕 P) 𝓕 P ∧
        UniformIntegrable (doleansDadeExpReal M 𝓕 P) 1 P) ∧
    (∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → (∀ ω t, -1 + δ ≤ Δ (M · ω) t) →
      (⨆ τ : {T : Ω → WithTop ℝ≥0 // IsStoppingTime 𝓕 T ∧ ∃ N : ℝ≥0, ∀ ω, T ω ≤ N},
        ∫⁻ ω, ENNReal.ofReal (Real.exp (stoppedValue
          (fun t ω' ↦ (1 / 2 : ℝ) * M t ω' +
            ((1 - δ) / (2 * δ ^ 2)) *
              ∑' s : Set.Iic t, if Δ (M · ω') s.1 < 0 then (Δ (M · ω') s.1) ^ 2 else 0)
          τ.1 ω)) ∂P < ∞) →
      Martingale (doleansDadeExpReal M 𝓕 P) 𝓕 P ∧
        UniformIntegrable (doleansDadeExpReal M 𝓕 P) 1 P) := by
  sorry

/-- §3.2. **Sharp Yan–Kazamaki criterion with lower-bounded jumps** (Lépingle–Mémin 1978, §III;
Kazamaki 1979; Yan 1982): if `M` is a real local martingale with `M 0 = 0`, `ΔM ≥ −1 + δ` for some
`δ ∈ (0, 1]`, and `sup_τ E[exp((1 + δ)⁻¹ M_τ)] < ∞` over bounded stopping times `τ`, then `ℰ(M)`
is a uniformly integrable martingale. At `δ = 1` (`ΔM ≥ 0`), the exponent reduces to `1/2`. -/
theorem kazamaki_lowerBounded_jumps {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale M 𝓕 P) (hM_ad : StronglyAdapted 𝓕 M)
    (hM_cadlag : ∀ ω, IsCadlag (M · ω)) (hM0 : ∀ ω, M 0 ω = 0)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hjump : ∀ ω t, -1 + δ ≤ Δ (M · ω) t)
    (hkaz : ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 τ → (∃ K : ℝ≥0, ∀ ω, τ ω ≤ K) →
        ∫⁻ ω, ENNReal.ofReal (Real.exp ((1 / (1 + δ)) * stoppedValue M τ ω)) ∂P ≤ C) :
    Martingale (doleansDadeExpReal M 𝓕 P) 𝓕 P ∧
      UniformIntegrable (doleansDadeExpReal M 𝓕 P) 1 P := by
  sorry

/-- §3.2. **Constructive Girsanov change of measure with jumps**: given `X` with characteristics
`(B, C, ν)` (`C = c ● A`), predictable `(β, Y)` with `0 < Y`, `Ŷ ≤ 1`, and `a = 1 ↔ Ŷ = 1`
(ensuring `ΔN > −1` everywhere, including on `{ΔX = 0, a < 1}`), `W = Y − 1 + (Ŷ − a)/(1 − a) 1_{a < 1}`,
and `Z = ℰ(N)` a uniformly integrable martingale, `P' = Z_∞ · P` is an equivalent probability
measure on the same complete basis `𝓕` with density process `Z` under which `X` has characteristics
`(B', C, Y · ν)` with `B' = B + (c β) ● A + h(Y − 1) * ν` `P'`-a.s. -/
theorem girsanov_measure_change_from_ui_exp {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hchar : IsCharacteristics 𝓕 P h X B C ν) (hadm : IsAdmissibleTriplet 𝓕 h B C ν)
    {A : ℝ≥0 → Ω → ℝ} {c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA_pred : IsStronglyPredictable 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA0 : ∀ ω, A 0 ω = 0)
    (hc_pred : IsStronglyPredictable 𝓕 c) (hc_psd : ∀ t ω, (c t ω).PosSemidef)
    (hC_eq : ∀ ω t i j, C t ω i j =
      stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ↦ c s ω i j) (A · ω) t)
    {β : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hβ_pred : IsStronglyPredictable 𝓕 β)
    (hβ_int : IsSemimartIntegrable (innerSL ℝ) β (semimartContinuousPart X 𝓕 P) 𝓕 P)
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ} (hY_pred : IsPredictableFunction 𝓕 Y)
    (hY_pos : ∀ s ω x, 0 < Y s ω x)
    (hY_atom : ∀ s ω,
      sliceLintegral ν (fun t ω' x ↦ ENNReal.ofReal (Y t ω' x)) s ω ≤ 1 ∧
      (atomMass ν s ω = 1 ↔
        sliceLintegral ν (fun t ω' x ↦ ENNReal.ofReal (Y t ω' x)) s ω = 1))
    (hW_gloc :
      let W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun s ω x ↦
        Y s ω x - 1 +
          if atomMass ν s ω < 1
            then (sliceIntegral ν Y s ω - (atomMass ν s ω).toReal) /
              (1 - (atomMass ν s ω).toReal)
            else 0
      InGloc 𝓕 P (jumpMeasure X) ν W)
    (hUI :
      let W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun s ω x ↦
        Y s ω x - 1 +
          if atomMass ν s ω < 1
            then (sliceIntegral ν Y s ω - (atomMass ν s ω).toReal) /
              (1 - (atomMass ν s ω).toReal)
            else 0
      let N : ℝ≥0 → Ω → ℝ := fun t ω ↦
        semimartIntegral (innerSL ℝ) β (semimartContinuousPart X 𝓕 P) 𝓕 P t ω +
          compensatedRMIntegral 𝓕 P (jumpMeasure X) ν W t ω
      Martingale (doleansDadeExpReal N 𝓕 P) 𝓕 P ∧
        UniformIntegrable (doleansDadeExpReal N 𝓕 P) 1 P) :
    let W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun s ω x ↦
      Y s ω x - 1 +
        if atomMass ν s ω < 1
          then (sliceIntegral ν Y s ω - (atomMass ν s ω).toReal) /
            (1 - (atomMass ν s ω).toReal)
          else 0
    let N : ℝ≥0 → Ω → ℝ := fun t ω ↦
      semimartIntegral (innerSL ℝ) β (semimartContinuousPart X 𝓕 P) 𝓕 P t ω +
        compensatedRMIntegral 𝓕 P (jumpMeasure X) ν W t ω
    let Z : ℝ≥0 → Ω → ℝ := doleansDadeExpReal N 𝓕 P
    ∃ (Z_inf : Ω → ℝ) (hZ_meas : Measurable Z_inf)
      (hZ_pos : ∀ᵐ ω ∂P, 0 < Z_inf ω ∧ Tendsto (Z · ω) atTop (𝓝 (Z_inf ω)))
      (hZ_int : ∫⁻ ω, ENNReal.ofReal (Z_inf ω) ∂P = 1),
      let P' : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal (Z_inf ω)
      haveI : IsProbabilityMeasure P' := ⟨by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hZ_int⟩
      haveI : 𝓕.IsComplete P' :=
        Filtration.IsComplete.of_absolutelyContinuous (μ := P)
          (withDensity_absolutelyContinuous' hZ_meas.ennreal_ofReal.aemeasurable
            (hZ_pos.mono fun _ h ↦ (ENNReal.ofReal_pos.mpr h.1).ne'))
      P' ≪ P ∧ P ≪ P' ∧ IsDensityProcess 𝓕 P' P Z ∧
      ∃ B' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
        (∀ᵐ ω ∂P', ∀ t i,
          B' t ω i = B t ω i +
            stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
              (fun s ↦ ∑ j, c s ω i j * β s ω j) (A · ω) t +
            integralRandomMeasure ν (fun s ω x ↦ h x i * (Y s ω x - 1)) t ω) ∧
        IsCharacteristics 𝓕 P' h X B' C (weightedRandomMeasure Y ν) := by
  sorry

end KazamakiAndConstructiveGirsanov

/-! ## Layer 4: Stable subspaces, martingale representation, and extremal measures -/

/-! ### §4.1 Stable subspaces, multidimensional continuous integrals, and projections -/

section StableSubspacesAndProjections

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E] {d : ℕ}
  {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- §4.1. A **stable subspace of `ℳ²`** (Dellacherie–Meyer VIII.47): a closed submodule of
`SquareIntegrable ℝ P 𝓕` closed under stopping and under multiplication by `1_B` for `B ∈ 𝓕 0`. -/
structure IsStableSubspaceM2 (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    (G : Submodule ℝ (SquareIntegrable ℝ P 𝓕)) : Prop where
  isClosed : IsClosed (G : Set (SquareIntegrable ℝ P 𝓕))
  stopped_mem : ∀ X ∈ G, ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 τ →
    ∀ hXτ : IsAESquareIntegrable (stoppedProcess (SquareIntegrable.out X) τ) 𝓕 P,
      SquareIntegrable.mk (stoppedProcess (SquareIntegrable.out X) τ) hXτ ∈ G
  indicator_zero_mem : ∀ X ∈ G, ∀ B : Set Ω, MeasurableSet[𝓕 0] B →
    ∀ hXB : IsAESquareIntegrable
      (fun t ω ↦ B.indicator (1 : Ω → ℝ) ω * SquareIntegrable.out X t ω) 𝓕 P,
      SquareIntegrable.mk
        (fun t ω ↦ B.indicator (1 : Ω → ℝ) ω * SquareIntegrable.out X t ω) hXB ∈ G

/-- §4.1. A **stable subspace of `ℳ¹`** (represented via terminal random variables `M_∞ ∈ L¹(P)` of
càdlàg uniformly integrable martingales, Dellacherie–Meyer VIII.55–57): a closed submodule of
`Lp ℝ 1 P` closed under `1_B` (`B ∈ 𝓕 0`) and under stopping `M_∞ ↦ M_τ`. -/
structure IsStableSubspaceM1 (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Submodule ℝ (Lp ℝ 1 P)) : Prop where
  isClosed : IsClosed (G : Set (Lp ℝ 1 P))
  indicator_zero_mem : ∀ f ∈ G, ∀ B : Set Ω, MeasurableSet[𝓕 0] B →
    ∀ hfB : MemLp (fun ω ↦ B.indicator (1 : Ω → ℝ) ω * f ω) 1 P,
      hfB.toLp (fun ω ↦ B.indicator (1 : Ω → ℝ) ω * f ω) ∈ G
  stopped_mem : ∀ f ∈ G, ∀ M : ℝ≥0 → Ω → ℝ,
    Martingale M 𝓕 P → (∀ ω, IsCadlag (M · ω)) → (∀ t, M t =ᵐ[P] P[f | 𝓕 t]) →
    ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 τ →
    ∀ hMτ : MemLp (fun ω ↦ if τ ω = ⊤ then f ω else stoppedValue M τ ω) 1 P,
      hMτ.toLp (fun ω ↦ if τ ω = ⊤ then f ω else stoppedValue M τ ω) ∈ G

/-- §4.1. An **extremal point** `P` of a set `S` of measures on `(Ω, mΩ)` (Jacod–Shiryaev Theorem
III.4.29; Dellacherie–Meyer VIII.57). -/
def IsExtremalMeasure (S : Set (@Measure Ω mΩ)) (P : @Measure Ω mΩ) : Prop :=
  P ∈ S ∧ ∀ Q R : @Measure Ω mΩ, Q ∈ S → R ∈ S → ∀ α : ℝ≥0, 0 < α → α < 1 →
    P = α • Q + (1 - α) • R → Q = P ∧ R = P

/-- §4.1. The multidimensional predictable integrability class `L²_loc(X)` for a continuous
`d`-dimensional local martingale `X` with bracket factorization `⟨X^i, X^j⟩ = c^{ij} ● A`
(Jacod–Shiryaev III.4.3). -/
def InL2LocCont (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (A : ℝ≥0 → Ω → ℝ) (c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (H : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsStronglyPredictable 𝓕 H ∧
    IsLocIntegrableIncreasing 𝓕 P (fun t ω ↦
      ∫⁻ s in Set.Ioc 0 t,
        ENNReal.ofReal (∑ i, ∑ j, H s ω i * c s ω i j * H s ω j)
          ∂(stieltjesMeasureOfMono (A · ω)))

/-- §4.1. The multidimensional continuous local-martingale stochastic integral `H ● X`
(Jacod–Shiryaev Theorem III.4.5), realized directly via `semimartIntegral (innerSL ℝ)`. -/
noncomputable def contLocalMartIntegral
    (H X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    ℝ≥0 → Ω → ℝ :=
  semimartIntegral (innerSL ℝ) H X 𝓕 P

/-- §4.1. **Characterization of stable subspaces of `ℳ²` and Kunita–Watanabe projection**
(Dellacherie–Meyer VIII.47, VIII.49–51): a closed subspace `G ⊆ ℳ²` is stable iff it is closed
under bounded predictable martingale transforms `H_0 X_0 + H ● X`; for a stable subspace `G`,
Hilbert orthogonality `⟪X, Y⟫ = 0` to `G` coincides with strong orthogonality plus `X_0 Y_0 = 0`
a.s., and `Gᗮ` is stable. -/
theorem stableSubspaceM2_tfae_and_projection
    (G : Submodule ℝ (SquareIntegrable ℝ P 𝓕))
    (hG_closed : IsClosed (G : Set (SquareIntegrable ℝ P 𝓕))) :
    (IsStableSubspaceM2 𝓕 P G ↔
      ∀ X ∈ G, ∀ H : ℝ≥0 → Ω → ℝ, IsStronglyPredictable 𝓕 H →
        Bornology.IsBounded (Set.range (Function.uncurry H)) →
        ∃ Y ∈ G, ∀ᵐ ω ∂P, ∀ t,
          Y.out t ω = H 0 ω * X.out 0 ω +
            semimartIntegral (ContinuousLinearMap.lsmul ℝ ℝ) H X.out 𝓕 P t ω) ∧
    (IsStableSubspaceM2 𝓕 P G →
      IsStableSubspaceM2 𝓕 P Gᗮ ∧
      ∀ Y : SquareIntegrable ℝ P 𝓕,
        (∀ X ∈ G, ⟪X, Y⟫ = (0 : ℝ)) ↔
          ∀ X ∈ G, IsStronglyOrthogonal X.out Y.out 𝓕 P ∧
            ∀ᵐ ω ∂P, X.out 0 ω * Y.out 0 ω = 0) := by
  sorry

/-- §4.1. **Douglas–Dellacherie extremal representation theorem in `ℳ¹`** (Dellacherie–Meyer
VIII.55–57): when `mΩ = ⨆ t, 𝓕 t`, a stable subspace `G` of `ℳ¹` containing `1` equals `⊤` iff
every bounded càdlàg martingale vanishing at `0` and strongly orthogonal to `G` vanishes a.s.,
iff `P` is an extremal point of the convex set of probability measures `Q ≪ P` agreeing with `P`
on `𝓕 0` under which every martingale represented in `G` remains a `Q`-martingale. -/
theorem stableSubspaceM1_douglasDellacherie_tfae (hmΩ : mΩ = ⨆ t : ℝ≥0, 𝓕 t)
    (G : Submodule ℝ (Lp ℝ 1 P)) (hG : IsStableSubspaceM1 𝓕 P G)
    (h1 : (memLp_const (1 : ℝ)).toLp (fun _ : Ω ↦ (1 : ℝ)) ∈ G) :
    List.TFAE
      [G = ⊤,
       ∀ N : ℝ≥0 → Ω → ℝ, Martingale N 𝓕 P → (∀ ω, IsCadlag (N · ω)) →
         (∀ ω, N 0 ω = 0) → Bornology.IsBounded (Set.range (Function.uncurry N)) →
         (∀ f ∈ G, ∀ M : ℝ≥0 → Ω → ℝ, Martingale M 𝓕 P → (∀ ω, IsCadlag (M · ω)) →
           (∀ t, M t =ᵐ[P] P[f | 𝓕 t]) → IsStronglyOrthogonal M N 𝓕 P) →
         ∀ᵐ ω ∂P, ∀ t, N t ω = 0,
       IsExtremalMeasure
         {Q : Measure Ω | IsProbabilityMeasure Q ∧ Q ≪ P ∧
           (∀ A, MeasurableSet[𝓕 0] A → Q A = P A) ∧
           ∀ f ∈ G, ∀ M : ℝ≥0 → Ω → ℝ, Martingale M 𝓕 P → (∀ ω, IsCadlag (M · ω)) →
             (∀ t, M t =ᵐ[P] P[f | 𝓕 t]) → Martingale M 𝓕 Q} P] := by
  sorry

/-- §4.1. **Multidimensional continuous integral and projection onto `X`** (Jacod–Shiryaev
Theorems III.4.5 and III.4.11): for a continuous `d`-dimensional local martingale `X` with
`⟨X^i, X^j⟩ = c^{ij} ● A` (`A` predictable, increasing, right-continuous, `A 0 = 0`), every
`H ∈ L²_loc(X)` lies in `L(X)` with bracket `⟨H ● X, K ● X⟩ = (Hᵀ c K) ● A` and
`H ● X ∈ ℳ² ↔ (Hᵀ c H) ● A ∈ 𝒜⁺`; moreover every real local martingale `Z` decomposes as
`Z = H ● X + Y` with `H ∈ L²_loc(X)`, `⟨Yᶜ, X^i⟩ = 0`, and `H ● X` unique up to
indistinguishability. -/
theorem contLocalMartIntegral_spec_and_projection
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsLocalMartingale X 𝓕 P) (hX_ad : StronglyAdapted 𝓕 X)
    (hX_cont : ∀ ω, Continuous (X · ω)) (hX0 : ∀ ω, X 0 ω = 0)
    {A : ℝ≥0 → Ω → ℝ} {c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA_pred : IsStronglyPredictable 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA0 : ∀ ω, A 0 ω = 0)
    (hc_pred : IsStronglyPredictable 𝓕 c) (hc_psd : ∀ t ω, (c t ω).PosSemidef)
    (hC_eq : ∀ i j, ∀ᵐ ω ∂P, ∀ t,
      predQuadCovariation (fun s ω ↦ X s ω i) (fun s ω ↦ X s ω j) P 𝓕 t ω =
        stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ↦ c s ω i j) (A · ω) t) :
    (∀ H K : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      InL2LocCont 𝓕 P A c H → InL2LocCont 𝓕 P A c K →
      IsSemimartIntegrable (innerSL ℝ) H X 𝓕 P ∧
      IsLocalMartingale (contLocalMartIntegral H X 𝓕 P) 𝓕 P ∧
      (∀ᵐ ω ∂P, Continuous (contLocalMartIntegral H X 𝓕 P · ω)) ∧
      (∀ᵐ ω ∂P, ∀ t,
        predQuadCovariation (contLocalMartIntegral H X 𝓕 P) (contLocalMartIntegral K X 𝓕 P) P 𝓕 t ω =
          stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
            (fun s ↦ ∑ i, ∑ j, H s ω i * c s ω i j * K s ω j) (A · ω) t) ∧
      (IsSquareIntegrable (contLocalMartIntegral H X 𝓕 P) 𝓕 P ↔
        IsIntegrableIncreasing P fun t ω ↦
          ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (∑ i, ∑ j, H s ω i * c s ω i j * H s ω j)
            ∂(stieltjesMeasureOfMono (A · ω)))) ∧
    (∀ Z : ℝ≥0 → Ω → ℝ, IsLocalMartingale Z 𝓕 P → StronglyAdapted 𝓕 Z →
      (∀ ω, IsCadlag (Z · ω)) →
      ∃ H : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), InL2LocCont 𝓕 P A c H ∧
        (∀ i : Fin d, ∀ᵐ ω ∂P, ∀ t,
          predQuadCovariation
            (semimartContinuousPart (fun s ω ↦ Z s ω - contLocalMartIntegral H X 𝓕 P s ω) 𝓕 P)
            (fun s ω ↦ X s ω i) P 𝓕 t ω = 0) ∧
        ∀ H' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), InL2LocCont 𝓕 P A c H' →
          (∀ i : Fin d, ∀ᵐ ω ∂P, ∀ t,
            predQuadCovariation
              (semimartContinuousPart (fun s ω ↦ Z s ω - contLocalMartIntegral H' X 𝓕 P s ω) 𝓕 P)
              (fun s ω ↦ X s ω i) P 𝓕 t ω = 0) →
          ∀ᵐ ω ∂P, ∀ t, contLocalMartIntegral H' X 𝓕 P t ω = contLocalMartIntegral H X 𝓕 P t ω) := by
  sorry

/-- §4.1. **Projection of a local martingale onto an integer-valued random measure**
(Jacod–Shiryaev Lemma III.4.19 and Theorem III.4.20): for an integer-valued random measure `μ`
with good compensator `ν` and a real local martingale `Z`, there exists a version `U` of
`M_μ^P(ΔZ | P̃)` vanishing on `{a = 1}` in slice integral; setting `W = U + (Û / (1 − a)) 1_{a < 1}`
gives `W ∈ G_loc(μ)` and `Y = Z − W * (μ − ν)` satisfies `M_μ^P(ΔY | P̃) = 0`. -/
theorem localMartingale_projection_on_randomMeasure [StandardBorelSpace E] [Nonempty E]
    {μ ν : Ω → Measure (ℝ≥0 × E)}
    (hμ : IsIntegerValuedRandomMeasure 𝓕 P μ)
    (hν : IsRandomMeasureCompensator 𝓕 P μ ν)
    (hν_atom : ∀ ω t, atomMass ν t ω ≤ 1)
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsLocalMartingale Z 𝓕 P)
    (hZ_ad : StronglyAdapted 𝓕 Z) (hZ_cadlag : ∀ ω, IsCadlag (Z · ω)) :
    ∃ U : ℝ≥0 → Ω → E → ℝ,
      IsRMCondExpReal 𝓕 P μ (fun s ω _ ↦ Δ (Z · ω) s) U ∧
      (∀ ω t, atomMass ν t ω = 1 → sliceIntegral ν U t ω = 0) ∧
      let W : ℝ≥0 → Ω → E → ℝ := fun s ω x ↦
        U s ω x + if atomMass ν s ω < 1
          then sliceIntegral ν U s ω / (1 - (atomMass ν s ω).toReal) else 0
      InGloc 𝓕 P μ ν W ∧
      IsRMCondExpReal 𝓕 P μ
        (fun s ω _ ↦ Δ (fun r ↦ Z r ω - compensatedRMIntegral 𝓕 P μ ν W r ω) s) 0 := by
  sorry

end StableSubspacesAndProjections

/-! ### §4.2 Predictable representation property and the Jacod–Yor theorem -/

section JacodYorRepresentation

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E] {d : ℕ}

/-- §4.2. The **predictable representation property** relative to a semimartingale `X` with
characteristics `(B, C, ν)` and continuous bracket factorization `C^{ij} = c^{ij} ● A`
(Jacod–Shiryaev Definition III.4.22): every real local martingale has the form
`M = M_0 + H ● Xᶜ + W * (μ^X − ν)` with `H ∈ L²_loc(Xᶜ)` and `W ∈ G_loc(μ^X)`. -/
def HasRepresentationProperty (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (A : ℝ≥0 → Ω → ℝ) (c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M 𝓕 P → StronglyAdapted 𝓕 M → (∀ ω, IsCadlag (M · ω)) →
    ∃ (H : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
      (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ),
      InL2LocCont 𝓕 P A c H ∧ InGloc 𝓕 P (jumpMeasure X) ν W ∧
      ∀ᵐ ω ∂P, ∀ t, M t ω = M 0 ω +
        contLocalMartIntegral H (semimartContinuousPart X 𝓕 P) 𝓕 P t ω +
        compensatedRMIntegral 𝓕 P (jumpMeasure X) ν W t ω

/-- §4.2. The **predictable representation property** relative to an integer-valued random measure
`μ` with compensator `ν` (Jacod–Shiryaev III.4.35): every real local martingale has the form
`M = M_0 + W * (μ − ν)` with `W ∈ G_loc(μ)`. -/
def HasRMRepresentationProperty (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
    (μ ν : Ω → Measure (ℝ≥0 × E)) : Prop :=
  ∀ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M 𝓕 P → StronglyAdapted 𝓕 M → (∀ ω, IsCadlag (M · ω)) →
    ∃ W : ℝ≥0 → Ω → E → ℝ, InGloc 𝓕 P μ ν W ∧
      ∀ᵐ ω ∂P, ∀ t, M t ω = M 0 ω + compensatedRMIntegral 𝓕 P μ ν W t ω

/-- §4.2. **Canonical orthogonal decomposition and bounded-martingale criterion** (Jacod–Shiryaev
Lemma III.4.24 and Corollary III.4.27): every real local martingale decomposes uniquely as
`M_0 + H ● Xᶜ + W * (μ^X − ν) + N` with `N` orthogonal to `Xᶜ` and `μ^X` and `N 0 = 0`;
consequently `HasRepresentationProperty` holds iff every orthogonal local martingale vanishes iff
every bounded orthogonal martingale vanishes. -/
theorem localMartingale_canonical_projection_and_bounded_criterion
    {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    [𝓕.IsRightContinuous] [𝓕.IsComplete P]
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hchar : IsCharacteristics 𝓕 P h X B C ν) (hadm : IsAdmissibleTriplet 𝓕 h B C ν)
    {A : ℝ≥0 → Ω → ℝ} {c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA_pred : IsStronglyPredictable 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA0 : ∀ ω, A 0 ω = 0)
    (hc_pred : IsStronglyPredictable 𝓕 c) (hc_psd : ∀ t ω, (c t ω).PosSemidef)
    (hC_eq : ∀ ω t i j, C t ω i j =
      stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ↦ c s ω i j) (A · ω) t) :
    let IsOrth (N : ℝ≥0 → Ω → ℝ) : Prop :=
      IsLocalMartingale N 𝓕 P ∧ StronglyAdapted 𝓕 N ∧ (∀ ω, IsCadlag (N · ω)) ∧
      (∀ ω, N 0 ω = 0) ∧
      (∀ i : Fin d, ∀ᵐ ω ∂P, ∀ t,
        predQuadCovariation (semimartContinuousPart N 𝓕 P)
          (fun s ω ↦ semimartContinuousPart X 𝓕 P s ω i) P 𝓕 t ω = 0) ∧
      IsRMCondExpReal 𝓕 P (jumpMeasure X) (fun s ω _ ↦ Δ (N · ω) s) 0
    (∀ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale M 𝓕 P → StronglyAdapted 𝓕 M → (∀ ω, IsCadlag (M · ω)) →
      ∃ H W N, InL2LocCont 𝓕 P A c H ∧ InGloc 𝓕 P (jumpMeasure X) ν W ∧ IsOrth N ∧
        (∀ᵐ ω ∂P, ∀ t, M t ω = M 0 ω +
          contLocalMartIntegral H (semimartContinuousPart X 𝓕 P) 𝓕 P t ω +
          compensatedRMIntegral 𝓕 P (jumpMeasure X) ν W t ω + N t ω) ∧
        ∀ H' W' N', InL2LocCont 𝓕 P A c H' → InGloc 𝓕 P (jumpMeasure X) ν W' → IsOrth N' →
          (∀ᵐ ω ∂P, ∀ t, M t ω = M 0 ω +
            contLocalMartIntegral H' (semimartContinuousPart X 𝓕 P) 𝓕 P t ω +
            compensatedRMIntegral 𝓕 P (jumpMeasure X) ν W' t ω + N' t ω) →
          ∀ᵐ ω ∂P, ∀ t, N' t ω = N t ω) ∧
    List.TFAE
      [HasRepresentationProperty 𝓕 P X A c ν,
       ∀ N : ℝ≥0 → Ω → ℝ, IsOrth N → ∀ᵐ ω ∂P, ∀ t, N t ω = 0,
       ∀ N : ℝ≥0 → Ω → ℝ, IsOrth N → Martingale N 𝓕 P →
         Bornology.IsBounded (Set.range (Function.uncurry N)) →
         ∀ᵐ ω ∂P, ∀ t, N t ω = 0] := by
  sorry

/-- §4.2. **Jacod–Yor fundamental representation theorem** (Jacod–Shiryaev Theorem III.4.29 and
Corollary III.4.31; Dellacherie–Meyer VIII.57–58): on a raw right-continuous filtration `𝓕₀` with
`mΩ = ⨆ t, 𝓕₀ t` and a solution `P ∈ 𝒮(ℋ, X | P_H; B, C, ν)`, TFAE:
(i) `HasRepresentationProperty` on `(𝓕₀.nullAugment P, P.completion)` and every `𝓕₀ 0`-measurable
    set agrees `P`-a.e. with an `ℋ`-measurable set;
(ii) `P` is an extremal point of `𝒮(ℋ, X | P_H; B, C, ν)`;
(iii) `P` is the only solution `Q ∈ 𝒮(ℋ, X | P_H; B, C, ν)` with `Q ≪_loc P`;
(iv) `P` is the only solution `Q ∈ 𝒮(ℋ, X | P_H; B, C, ν)` with `Q ≪ P`. -/
theorem jacodYor_representation_tfae
    {𝓕₀ : Filtration ℝ≥0 mΩ} [𝓕₀.IsRightContinuous] (hmΩ : mΩ = ⨆ t, 𝓕₀ t)
    {ℋ : MeasurableSpace Ω} (hℋ : ℋ ≤ 𝓕₀ 0) {P_H : @Measure Ω ℋ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : StronglyAdapted 𝓕₀ X)
    (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hadm : IsAdmissibleTriplet 𝓕₀ h B C ν)
    {A : ℝ≥0 → Ω → ℝ} {c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA_pred : IsStronglyPredictable 𝓕₀ A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA0 : ∀ ω, A 0 ω = 0)
    (hc_pred : IsStronglyPredictable 𝓕₀ c) (hc_psd : ∀ t ω, (c t ω).PosSemidef)
    (hC_eq : ∀ ω t i j, C t ω i j =
      stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ↦ c s ω i j) (A · ω) t)
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    (hP : IsSemimartingaleProblemSolution 𝓕₀ ℋ P_H h X B C ν P) :
    List.TFAE
      [HasRepresentationProperty (𝓕₀.nullAugment P) P.completion
          (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ X t ω)
          (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ A t ω)
          (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ c t ω)
          (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ ν ω) ∧
        (∀ E : Set Ω, MeasurableSet[𝓕₀ 0] E → ∃ F : Set Ω, MeasurableSet[ℋ] F ∧ E =ᵐ[P] F),
       IsExtremalMeasure
         {Q : @Measure Ω mΩ | IsSemimartingaleProblemSolution 𝓕₀ ℋ P_H h X B C ν Q} P,
       ∀ Q : @Measure Ω mΩ, IsSemimartingaleProblemSolution 𝓕₀ ℋ P_H h X B C ν Q →
         IsLocallyAbsCont 𝓕₀ Q P → Q = P,
       ∀ Q : @Measure Ω mΩ, IsSemimartingaleProblemSolution 𝓕₀ ℋ P_H h X B C ν Q →
         Q ≪ P → Q = P] := by
  sorry

end JacodYorRepresentation

/-! ### §4.3 Representation theorems for conditionally independent increments, Wiener processes, random measures, and multivariate point processes -/

section RepresentationExamples

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E] {d : ℕ}

/-- §4.3. **Predictable representation for `ℋ`-PIIs, Lévy processes, and Wiener processes**
(Jacod–Shiryaev Theorems III.4.33–III.4.34; Dellacherie–Meyer VIII.62): on `(Ω, mΩ, 𝓕₀)`
generated by `(ℋ, X)` with `X 0` `ℋ`-measurable and `ℋ`-measurable admissible characteristics
`(B, C, ν)` (`C = c ● A`), every local martingale on `(𝓕₀.nullAugment P, P.completion)` has the
predictable representation `M = M_0 + H ● Xᶜ + W * (μ^X − ν)` (giving Brownian representation when
`ν = 0`); moreover if `ℋ` is `P`-trivial then `𝓕₀ 0` is `P`-trivial (Blumenthal `0`–`1` law). -/
theorem representation_conditionalPII_and_wiener
    {𝓕₀ : Filtration ℝ≥0 mΩ} [𝓕₀.IsRightContinuous]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℋ : MeasurableSpace Ω}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    (hX0_meas : Measurable[ℋ] (X 0)) (hgen : IsGeneratedByProcess 𝓕₀ ℋ X)
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hadm : IsAdmissibleTriplet 𝓕₀ h B C ν)
    (hB_meas : ∀ t, Measurable[ℋ] (B t)) (hC_meas : ∀ t, Measurable[ℋ] (C t))
    (hν_meas : ∀ A : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), MeasurableSet A →
      Measurable[ℋ] (fun ω ↦ ν ω A))
    (hsol : IsSemimartingaleProblemSolution 𝓕₀ ℋ
      (P.trim (hgen.le_zero.trans (𝓕₀.le 0))) h X B C ν P)
    {A : ℝ≥0 → Ω → ℝ} {c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA_pred : IsStronglyPredictable 𝓕₀ A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA0 : ∀ ω, A 0 ω = 0)
    (hc_pred : IsStronglyPredictable 𝓕₀ c) (hc_psd : ∀ t ω, (c t ω).PosSemidef)
    (hC_eq : ∀ ω t i j, C t ω i j =
      stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ↦ c s ω i j) (A · ω) t) :
    HasRepresentationProperty (𝓕₀.nullAugment P) P.completion
      (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ X t ω)
      (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ A t ω)
      (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ c t ω)
      (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ ν ω) ∧
    ((∀ A₀ : Set Ω, MeasurableSet[ℋ] A₀ → P A₀ = 0 ∨ P A₀ = 1) →
      ∀ A₀ : Set Ω, MeasurableSet[𝓕₀ 0] A₀ → P A₀ = 0 ∨ P A₀ = 1) := by
  sorry

/-- §4.3. **Random-measure Jacod–Yor theorem and finite-variation Stieltjes representation for
multivariate point processes** (Jacod–Shiryaev III.4.35–III.4.38, Theorem III.4.37):
(a) on `(Ω, mΩ, 𝓕₀)` with `mΩ = ⨆ t, 𝓕₀ t`, an integer-valued random measure `μ` has
    `HasRMRepresentationProperty` together with `𝓕₀ 0 = ℋ` mod `P` iff `P` is extremal in
    `𝒮(ℋ, μ | P_H; ν)`;
(b) for a multivariate point process `μ` on `(Ω, mΩ, 𝓕₀)` generated by `(ℋ, μ)`,
    `HasRMRepresentationProperty` holds and every local martingale has locally integrable finite
    variation of Stieltjes form `M = M_0 + W * μ − W * ν` with `|W| * μ ∈ 𝒜_loc⁺`. -/
theorem representation_randomMeasure_and_multivariatePointProcess
    [StandardBorelSpace E] [Nonempty E]
    {𝓕₀ : Filtration ℝ≥0 mΩ} [𝓕₀.IsRightContinuous]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℋ : MeasurableSpace Ω} (hℋ : ℋ ≤ 𝓕₀ 0)
    {μ ν : Ω → Measure (ℝ≥0 × E)}
    (hν_pred : IsPredictableRandomMeasure 𝓕₀ ν)
    (hν_atom : ∀ ω t, atomMass ν t ω ≤ 1) :
    let P_H : @Measure Ω ℋ := P.trim (hℋ.trans (𝓕₀.le 0))
    (mΩ = (⨆ t : ℝ≥0, 𝓕₀ t) →
      IsIntegerValuedRandomMeasure (𝓕₀.nullAugment P) P.completion
        (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ μ ω) →
      IsRMMartingaleProblemSolution 𝓕₀ ℋ P_H μ ν P →
      ((HasRMRepresentationProperty (𝓕₀.nullAugment P) P.completion
          (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ μ ω)
          (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ ν ω) ∧
        ∀ E₀ : Set Ω, MeasurableSet[𝓕₀ 0] E₀ → ∃ F₀ : Set Ω, MeasurableSet[ℋ] F₀ ∧ E₀ =ᵐ[P] F₀) ↔
        IsExtremalMeasure
          {Q : @Measure Ω mΩ | IsRMMartingaleProblemSolution 𝓕₀ ℋ P_H μ ν Q} P)) ∧
    (IsMultivariatePointProcess 𝓕₀ μ → IsGeneratedByRM 𝓕₀ ℋ μ →
      IsRMMartingaleProblemSolution 𝓕₀ ℋ P_H μ ν P →
      HasRMRepresentationProperty (𝓕₀.nullAugment P) P.completion
        (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ μ ω)
        (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ ν ω) ∧
      ∀ M : ℝ≥0 → @NullMeasurableSpace Ω mΩ P → ℝ,
        IsLocalMartingale M (𝓕₀.nullAugment P) P.completion →
        StronglyAdapted (𝓕₀.nullAugment P) M → (∀ ω, IsCadlag (M · ω)) →
        ∃ W : ℝ≥0 → @NullMeasurableSpace Ω mΩ P → E → ℝ,
          IsPredictableFunction (𝓕₀.nullAugment P) W ∧
          IsLocIntegrableIncreasing (𝓕₀.nullAugment P) P.completion
            (lintegralRandomMeasure (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ μ ω)
              (fun s ω x ↦ ‖W s ω x‖ₑ)) ∧
          ∀ᵐ ω ∂P.completion, ∀ t : ℝ≥0,
            M t ω = M 0 ω +
              integralRandomMeasure (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ μ ω) W t ω -
              integralRandomMeasure (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ ν ω) W t ω) := by
  sorry

end RepresentationExamples

/-! ## Layer 5: Explicit computation of the density process -/

/-! ### §5.1 Hellinger domain and density process under the representation property -/

section ExplicitDensityRep

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}

/-- §5.1. The predictable compatibility stopping time
`σ = inf {t : Ŷ_t > 1 or (a_t = 1 and Ŷ_t < 1)}` (Jacod–Shiryaev eq. III.5.6) beyond which
`Y · ν` ceases to be compatible with an integer-valued random measure. -/
noncomputable def densityCompatibilityTime
    (ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)))
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  sInf {u : WithTop ℝ≥0 | ∃ t : ℝ≥0, (t : WithTop ℝ≥0) = u ∧
    let Yhat := sliceLintegral ν (fun s ω' x ↦ ENNReal.ofReal (Y s ω' x)) t ω
    1 < Yhat ∨ (atomMass ν t ω = 1 ∧ Yhat < 1)}

/-- §5.1. The generalized predictable Hellinger-type increasing process `H` in `ℝ≥0∞`
(Jacod–Shiryaev eq. III.5.7): equal to
`(βᵀ c β) ● A + (1 − √Y)² * ν + ∑_{s ≤ t} (√(1 − a_s) − √(1 − Ŷ_s))²` on `{t < σ}` and `+∞`
for `t ≥ σ`. -/
noncomputable def densityHellingerProcess
    (A : ℝ≥0 → Ω → ℝ) (c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)))
    (β : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  if (t : WithTop ℝ≥0) < densityCompatibilityTime ν Y ω then
    (∫⁻ s in Set.Ioc 0 t,
      ENNReal.ofReal (∑ i, ∑ j, β s ω i * c s ω i j * β s ω j)
      ∂(stieltjesMeasureOfMono (A · ω))) +
    lintegralRandomMeasure ν (fun s ω' x ↦ ‖1 - Real.sqrt (Y s ω' x)‖ₑ ^ 2) t ω +
    ∑' s : Set.Iic t,
      ‖Real.sqrt (1 - (atomMass ν s.1 ω).toReal) -
        Real.sqrt (1 - sliceIntegral ν Y s.1 ω)‖ₑ ^ 2
  else ∞

/-- §5.1. The predictable stochastic domain `Δ = [[0, σ[[ ∩ ⋃_n [[0, T_n]]` where
`T_n = inf {t : H_t ≥ n}` (Jacod–Shiryaev eq. III.5.9). -/
def densityDomain
    (A : ℝ≥0 → Ω → ℝ) (c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)))
    (β : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) : Set (ℝ≥0 × Ω) :=
  {p : ℝ≥0 × Ω |
    (p.1 : WithTop ℝ≥0) < densityCompatibilityTime ν Y p.2 ∧
    ∃ n : ℕ, (p.1 : WithTop ℝ≥0) ≤
      sInf {u : WithTop ℝ≥0 | ∃ s : ℝ≥0, (s : WithTop ℝ≥0) = u ∧
        (n : ℝ≥0∞) ≤ densityHellingerProcess A c ν β Y s p.2}}

/-- §5.1. The jump integrand `V = (Y − 1 + (Ŷ − a)/(1 − a) 1_{a < 1}) 1_{[[0, σ[[}` of the
stochastic logarithm `N` of the density process (Jacod–Shiryaev eq. III.5.12). -/
noncomputable def densityJumpIntegrand
    (ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)))
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if (s : WithTop ℝ≥0) < densityCompatibilityTime ν Y ω then
    Y s ω x - 1 +
      if atomMass ν s ω < 1
        then (sliceIntegral ν Y s ω - (atomMass ν s ω).toReal) /
          (1 - (atomMass ν s ω).toReal)
        else 0
  else 0

/-- §5.1. **Construction of the log-density local martingale `N` on `Δ`** (Jacod–Shiryaev
Proposition III.5.10): there exists a process `N`, unique up to `P`-indistinguishability on `Δ`,
such that `N^S = (β 1_{[[0, S]]}) ● Xᶜ + (V 1_{[[0, S]]}) * (μ^X − ν)` for every stopping time
`S` with `[[0, S]] ⊆ Δ`. -/
theorem exists_densityLogMartingale_on_domain
    {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    [𝓕.IsRightContinuous] [𝓕.IsComplete P]
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hchar : IsCharacteristics 𝓕 P h X B C ν) (hadm : IsAdmissibleTriplet 𝓕 h B C ν)
    {A : ℝ≥0 → Ω → ℝ} {c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA_pred : IsStronglyPredictable 𝓕 A) (hA_mono : ∀ ω, Monotone (A · ω))
    (hA_rc : ∀ ω, IsRightContinuous (A · ω)) (hA0 : ∀ ω, A 0 ω = 0)
    (hc_pred : IsStronglyPredictable 𝓕 c) (hc_psd : ∀ t ω, (c t ω).PosSemidef)
    (hC_eq : ∀ ω t i j, C t ω i j =
      stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ↦ c s ω i j) (A · ω) t)
    {β : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hβ : IsStronglyPredictable 𝓕 β)
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ} (hY : IsPredictableFunction 𝓕 Y)
    (hY_nn : ∀ t ω x, 0 ≤ Y t ω x) :
    let Δset := densityDomain A c ν β Y
    let V := densityJumpIntegrand ν Y
    ∃ N : ℝ≥0 → Ω → ℝ,
      (∀ S : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 S → stochIcc 0 S ⊆ Δset →
        InL2LocCont 𝓕 P A c (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ S ω then β s ω else 0) ∧
        InGloc 𝓕 P (jumpMeasure X) ν (fun s ω x ↦ if (s : WithTop ℝ≥0) ≤ S ω then V s ω x else 0) ∧
        (∀ᵐ ω ∂P, ∀ t, -1 ≤ Δ (stoppedProcess N S · ω) t) ∧
        ∀ᵐ ω ∂P, ∀ t, stoppedProcess N S t ω =
          contLocalMartIntegral (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ S ω then β s ω else 0)
            (semimartContinuousPart X 𝓕 P) 𝓕 P t ω +
          compensatedRMIntegral 𝓕 P (jumpMeasure X) ν
            (fun s ω x ↦ if (s : WithTop ℝ≥0) ≤ S ω then V s ω x else 0) t ω) ∧
      ∀ N' : ℝ≥0 → Ω → ℝ,
        (∀ S : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 S → stochIcc 0 S ⊆ Δset →
          ∀ᵐ ω ∂P, ∀ t, stoppedProcess N' S t ω =
            contLocalMartIntegral (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ S ω then β s ω else 0)
              (semimartContinuousPart X 𝓕 P) 𝓕 P t ω +
            compensatedRMIntegral 𝓕 P (jumpMeasure X) ν
              (fun s ω x ↦ if (s : WithTop ℝ≥0) ≤ S ω then V s ω x else 0) t ω) →
        ∀ᵐ ω ∂P, ∀ t, (t, ω) ∈ Δset → N' t ω = N t ω := by
  sorry

/-- §5.1. **Explicit density process under the representation property** (Jacod–Shiryaev Lemma
III.5.17, Theorem III.5.19, Corollary III.5.22): on a raw right-continuous filtration `𝓕₀` with
`P' ≪_loc P`, density process `Z`, and `HasRepresentationProperty` under `P`, `Z` satisfies
`Z = Z_0 + (Z₋ β) ● Xᶜ + (Z₋ V) * (μ^X − ν)`, equals `Z_0 · ℰ(N^S)` on every `[[0, S]] ⊆ Δ`, and
vanishes outside `Δ`. -/
theorem densityProcess_of_representationProperty
    {𝓕₀ : Filtration ℝ≥0 mΩ} [𝓕₀.IsRightContinuous]
    {P' P : Measure Ω} [IsProbabilityMeasure P'] [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsDensityProcess 𝓕₀ P' P Z)
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hX_ad : StronglyAdapted (𝓕₀.nullAugment (P + P')) X)
    (hadm : IsAdmissibleTriplet (𝓕₀.nullAugment (P + P')) h B C ν)
    (hchar : IsCharacteristics (𝓕₀.nullAugment P) P.completion h
      (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ X t ω)
      (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ B t ω)
      (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ C t ω)
      (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ ν ω))
    {A : ℝ≥0 → Ω → ℝ} {c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA_pred : IsStronglyPredictable (𝓕₀.nullAugment (P + P')) A)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA0 : ∀ ω, A 0 ω = 0)
    (hc_pred : IsStronglyPredictable (𝓕₀.nullAugment (P + P')) c)
    (hc_psd : ∀ t ω, (c t ω).PosSemidef)
    (hC_eq : ∀ ω t i j, C t ω i j =
      stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ↦ c s ω i j) (A · ω) t)
    (hrep : HasRepresentationProperty (𝓕₀.nullAugment P) P.completion
      (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ X t ω)
      (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ A t ω)
      (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ c t ω)
      (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ ν ω))
    {β : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hβ : IsStronglyPredictable (𝓕₀.nullAugment (P + P')) β)
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hY : IsPredictableFunction (𝓕₀.nullAugment (P + P')) Y) (hY_nn : ∀ t ω x, 0 ≤ Y t ω x)
    (hgirY : IsRMCondExp (𝓕₀.nullAugment P) P.completion
      (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ jumpMeasure X ω)
      (fun s (ω : @NullMeasurableSpace Ω mΩ P) _ ↦ ENNReal.ofReal (Z s ω))
      (fun s (ω : @NullMeasurableSpace Ω mΩ P) x ↦
        ENNReal.ofReal (Y s ω x * leftLimProcess Z s ω)))
    (hgirβ :
      let Pc : @Measure Ω (eventuallyMeasurableSpace mΩ (ae P)) := P.completion
      ∀ i : Fin d, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        predQuadCovariation (mΩ := eventuallyMeasurableSpace mΩ (ae P))
          (semimartContinuousPart Z (𝓕₀.nullAugment P) Pc)
          (fun s ω ↦ semimartContinuousPart X (𝓕₀.nullAugment P) Pc s ω i)
          Pc (𝓕₀.nullAugment P) t ω =
        stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
          (fun s ↦ (∑ j, c s ω i j * β s ω j) * leftLimProcess Z s ω) (A · ω) t)
    {N : ℝ≥0 → Ω → ℝ}
    (hN :
      let Pc : @Measure Ω (eventuallyMeasurableSpace mΩ (ae P)) := P.completion
      ∀ S : Ω → WithTop ℝ≥0, IsStoppingTime (𝓕₀.nullAugment P) S →
        stochIcc 0 S ⊆ densityDomain A c ν β Y →
        ∀ᵐ ω ∂P, ∀ t, stoppedProcess N S t ω =
          contLocalMartIntegral (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ S ω then β s ω else 0)
            (semimartContinuousPart X (𝓕₀.nullAugment P) Pc) (𝓕₀.nullAugment P) Pc t ω +
          compensatedRMIntegral (𝓕₀.nullAugment P) Pc (jumpMeasure X) ν
            (fun s ω x ↦ if (s : WithTop ℝ≥0) ≤ S ω then densityJumpIntegrand ν Y s ω x else 0)
            t ω) :
    let Pc : @Measure Ω (eventuallyMeasurableSpace mΩ (ae P)) := P.completion
    let V := densityJumpIntegrand ν Y
    InL2LocCont (𝓕₀.nullAugment P) Pc A c (fun s ω ↦ leftLimProcess Z s ω • β s ω) ∧
    InGloc (𝓕₀.nullAugment P) Pc (jumpMeasure X) ν (fun s ω x ↦ leftLimProcess Z s ω * V s ω x) ∧
    (∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω +
      contLocalMartIntegral (fun s ω ↦ leftLimProcess Z s ω • β s ω)
        (semimartContinuousPart X (𝓕₀.nullAugment P) Pc) (𝓕₀.nullAugment P) Pc t ω +
      compensatedRMIntegral (𝓕₀.nullAugment P) Pc (jumpMeasure X) ν
        (fun s ω x ↦ leftLimProcess Z s ω * V s ω x) t ω) ∧
    (∀ S : Ω → WithTop ℝ≥0, IsStoppingTime (𝓕₀.nullAugment P) S →
      stochIcc 0 S ⊆ densityDomain A c ν β Y →
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ S ω →
        Z t ω = Z 0 ω * doleansDadeExpReal (stoppedProcess N S) (𝓕₀.nullAugment P) Pc t ω) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t, ω) ∉ densityDomain A c ν β Y → Z t ω = 0) := by
  sorry

/-- §5.1. **Stability of the representation property and extremality under `P' ≪_loc P`**
(Jacod–Shiryaev Theorem III.5.24): if `P' ≪_loc P` and `HasRepresentationProperty` holds for `P`,
then `HasRepresentationProperty` transfers to `(𝓕₀.nullAugment P', P'.completion)`, and when
`mΩ = ⨆ t, 𝓕₀ t`, extremality of `P` in `𝒮(ℋ, X | P_H; B, C, ν)` transfers to extremality of
`P'` in `𝒮(ℋ, X | P'_H; B', C, Y · ν)`. -/
theorem hasRepresentationProperty_and_extremality_of_isLocallyAbsCont
    {𝓕₀ : Filtration ℝ≥0 mΩ} [𝓕₀.IsRightContinuous]
    {P' P : Measure Ω} [IsProbabilityMeasure P'] [IsProbabilityMeasure P]
    (hlac : IsLocallyAbsCont 𝓕₀ P' P)
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hX_ad : StronglyAdapted (𝓕₀.nullAugment (P + P')) X)
    (hadm : IsAdmissibleTriplet (𝓕₀.nullAugment (P + P')) h B C ν)
    (hchar : IsCharacteristics (𝓕₀.nullAugment P) P.completion h
      (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ X t ω)
      (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ B t ω)
      (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ C t ω)
      (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ ν ω))
    {A : ℝ≥0 → Ω → ℝ} {c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA_pred : IsStronglyPredictable (𝓕₀.nullAugment (P + P')) A)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hA0 : ∀ ω, A 0 ω = 0)
    (hc_pred : IsStronglyPredictable (𝓕₀.nullAugment (P + P')) c)
    (hc_psd : ∀ t ω, (c t ω).PosSemidef)
    (hC_eq : ∀ ω t i j, C t ω i j =
      stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ↦ c s ω i j) (A · ω) t)
    (hrep : HasRepresentationProperty (𝓕₀.nullAugment P) P.completion
      (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ X t ω)
      (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ A t ω)
      (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ c t ω)
      (fun (ω : @NullMeasurableSpace Ω mΩ P) ↦ ν ω))
    {ν' : @NullMeasurableSpace Ω mΩ P' → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    (hν' : IsRandomMeasureCompensator (𝓕₀.nullAugment P') P'.completion
      (fun (ω : @NullMeasurableSpace Ω mΩ P') ↦ jumpMeasure X ω) ν') :
    HasRepresentationProperty (𝓕₀.nullAugment P') P'.completion
      (fun t (ω : @NullMeasurableSpace Ω mΩ P') ↦ X t ω)
      (fun t (ω : @NullMeasurableSpace Ω mΩ P') ↦ A t ω)
      (fun t (ω : @NullMeasurableSpace Ω mΩ P') ↦ c t ω) ν' ∧
    (mΩ = (⨆ t : ℝ≥0, 𝓕₀ t) →
      ∀ (ℋ : MeasurableSpace Ω) (hℋ : ℋ ≤ 𝓕₀ 0)
        (B' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
        (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ),
        let P_H : @Measure Ω ℋ := P.trim (hℋ.trans (𝓕₀.le 0))
        let P'_H : @Measure Ω ℋ := P'.trim (hℋ.trans (𝓕₀.le 0))
        IsSemimartingaleProblemSolution 𝓕₀ ℋ P_H h X B C ν P →
        IsSemimartingaleProblemSolution 𝓕₀ ℋ P'_H h X B' C (weightedRandomMeasure Y ν) P' →
        IsExtremalMeasure
          {Q : @Measure Ω mΩ | IsSemimartingaleProblemSolution 𝓕₀ ℋ P_H h X B C ν Q} P →
        IsExtremalMeasure
          {Q : @Measure Ω mΩ |
            IsSemimartingaleProblemSolution 𝓕₀ ℋ P'_H h X B' C (weightedRandomMeasure Y ν) Q}
          P') := by
  sorry

end ExplicitDensityRep

/-! ### §5.2 Density process under local uniqueness and canonical examples -/

section ExplicitDensityLocalUniqueness

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E] {d : ℕ}

/-- §5.2. **Strict stopping-time exhaustion of `Δ`** (Jacod–Shiryaev Hypothesis III.5.29):
`densityDomain` coincides up to a `P`-evanescent set with `⋃_n [[0, σ_n]]` for a sequence of
strict stopping times `σ_n` relative to `𝓕_raw`. -/
def HasStrictDomainExhaustion (𝓕_raw : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ)
    (A : ℝ≥0 → Ω → ℝ) (c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)))
    (β : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ σ : ℕ → Ω → WithTop ℝ≥0,
    (∀ n, IsStrictStoppingTime 𝓕_raw (σ n)) ∧
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ((t, ω) ∈ densityDomain A c ν β Y ↔ ∃ n, (t : WithTop ℝ≥0) ≤ σ n ω)

/-- §5.2. **Explicit density and sufficient condition for `P' ≪_loc P` under local uniqueness**
(Jacod–Shiryaev Theorems III.5.32 and III.5.34, Lemmas III.5.27 and III.5.30): when `(B', C, Y · ν)`
is given everywhere by the Girsanov formulas from `(B, C, ν)` and `(β, Y)` (with explicit
finiteness), `HasStrictDomainExhaustion` holds, and `HasLocalUniqueness` holds for
`𝒮(ℋ, X | P'_H; B', C, Y · ν)` with solution `P'`, then `P'_H ≪ P_H` and `P'(H_t < ∞) = 1` for
all `t` (which enforces `σ = ⊤` `P'`-a.s.) imply `P' ≪_loc P`, and the density process `Z` equals
`(dP'_H / dP_H) · ℰ(N^S)` on `[[0, S]] ⊆ Δ` and vanishes outside `Δ`. -/
theorem densityProcess_of_localUniqueness
    {ℋ : MeasurableSpace Ω} (hℋ : ℋ ≤ mΩ)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : ∀ t, StronglyMeasurable[mΩ] (X t))
    (hX_cadlag : ∀ ω, IsCadlag (X · ω))
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {P P' : @Measure Ω mΩ} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {B B' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    {A : ℝ≥0 → Ω → ℝ} {c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {β : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ} :
    let 𝓕_raw : Filtration ℝ≥0 mΩ := rawProcessFiltration ℋ hℋ X hX_meas
    let 𝓕₀ : Filtration ℝ≥0 mΩ := 𝓕_raw.rightCont
    let P_H : @Measure Ω ℋ := P.trim hℋ
    let P'_H : @Measure Ω ℋ := P'.trim hℋ
    let ν' : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)) := weightedRandomMeasure Y ν
    mΩ = ⨆ t, 𝓕₀ t →
    IsAdmissibleTriplet 𝓕₀ h B C ν →
    IsAdmissibleTriplet 𝓕₀ h B' C ν' →
    IsSemimartingaleProblemSolution 𝓕₀ ℋ P_H h X B C ν P →
    IsSemimartingaleProblemSolution 𝓕₀ ℋ P'_H h X B' C ν' P' →
    HasLocalUniqueness 𝓕_raw ℋ P'_H h X B' C ν' →
    IsStronglyPredictable 𝓕₀ A → (∀ ω, Monotone (A · ω)) →
    (∀ ω, IsRightContinuous (A · ω)) → (∀ ω, A 0 ω = 0) →
    IsStronglyPredictable 𝓕₀ c → (∀ t ω, (c t ω).PosSemidef) →
    (∀ ω t i j, C t ω i j =
      stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ↦ c s ω i j) (A · ω) t) →
    IsStronglyPredictable 𝓕₀ β → IsPredictableFunction 𝓕₀ Y → (∀ t ω x, 0 ≤ Y t ω x) →
    (∀ ω t i,
      lintegralRandomMeasure ν (fun s ω' x ↦ ‖(Y s ω' x - 1) • h x‖ₑ) t ω < ∞ ∧
      (∫⁻ s in Set.Ioc 0 t, ‖(c s ω).mulVec (β s ω)‖ₑ ∂(stieltjesMeasureOfMono (A · ω)) < ∞) ∧
      B' t ω i = B t ω i +
        stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
          (fun s ↦ ∑ j, c s ω i j * β s ω j) (A · ω) t +
        integralRandomMeasure ν (fun s ω x ↦ h x i * (Y s ω x - 1)) t ω) →
    HasStrictDomainExhaustion 𝓕_raw P A c ν β Y →
    P'_H ≪ P_H →
    (∀ᵐ ω ∂P', densityCompatibilityTime ν Y ω = ⊤) →
    (∀ t, ∀ᵐ ω ∂P', densityHellingerProcess A c ν β Y t ω < ∞) →
    IsLocallyAbsCont 𝓕₀ P' P ∧
      ∃ (Z N : ℝ≥0 → Ω → ℝ),
        IsDensityProcess 𝓕₀ P' P Z ∧
        (∀ S : Ω → WithTop ℝ≥0,
          IsStoppingTime (𝓕₀.nullAugment P) S →
          stochIcc 0 S ⊆ densityDomain A c ν β Y →
          (∀ᵐ ω ∂P.completion, ∀ t,
            stoppedProcess N S t ω =
            contLocalMartIntegral
              (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ S ω then β s ω else 0)
              (semimartContinuousPart X (𝓕₀.nullAugment P) P.completion)
              (𝓕₀.nullAugment P) P.completion t ω +
            compensatedRMIntegral (𝓕₀.nullAugment P) P.completion
              (jumpMeasure X) ν
              (fun s ω x ↦ if (s : WithTop ℝ≥0) ≤ S ω then densityJumpIntegrand ν Y s ω x else 0)
              t ω) ∧
          (∀ᵐ ω ∂P.completion, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ S ω →
            Z t ω = (P'_H.rnDeriv P_H ω).toReal *
              doleansDadeExpReal (stoppedProcess N S) (𝓕₀.nullAugment P) P.completion t ω)) ∧
        (∀ᵐ ω ∂P.completion, ∀ t : ℝ≥0, (t, (ω : Ω)) ∉ densityDomain A c ν β Y → Z t ω = 0) := by
  sorry

/-- §5.2. **Density process for processes with independent increments** (Jacod–Shiryaev Theorem
III.5.35): for canonical PIIs with deterministic `(B, C, ν)` and `(B', C, Y · ν)` related by
deterministic `(β, Y)`, if `P' ≪_loc P`, then the density process `Z` has log-martingale `N`
whose stopped processes on `Δ` are themselves filtered PIIs under `P`. -/
theorem densityProcess_pii
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {B B' : ℝ≥0 → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ}
    {ν : Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    {A : ℝ≥0 → ℝ} {c : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ}
    {β : ℝ≥0 → EuclideanSpace ℝ (Fin d)} {Y : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ} :
    letI mD : MeasurableSpace (Cadlag (EuclideanSpace ℝ (Fin d))) :=
      ⨆ t : ℝ≥0, MeasurableSpace.comap
        (fun ω : Cadlag (EuclideanSpace ℝ (Fin d)) ↦ ω t) inferInstance
    let X : ℝ≥0 → Cadlag (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
      fun t ω ↦ ω t
    have hX_meas : ∀ t, StronglyMeasurable[mD] (X t) := fun t ↦
      (measurable_iff_comap_le.mpr (le_iSup (fun s : ℝ≥0 ↦
        MeasurableSpace.comap (fun ω : Cadlag (EuclideanSpace ℝ (Fin d)) ↦ ω s) inferInstance)
        t)).stronglyMeasurable
    let 𝓕₀ : Filtration ℝ≥0 mD := (Filtration.natural X hX_meas).rightCont
    ∀ (P P' : @Measure (Cadlag (EuclideanSpace ℝ (Fin d))) mD)
      [IsProbabilityMeasure P] [IsProbabilityMeasure P'],
      IsAdmissibleTriplet 𝓕₀ h (fun t _ ↦ B t) (fun t _ ↦ C t) (fun _ ↦ ν) →
      IsCharacteristics (𝓕₀.nullAugment P) P.completion h
        (fun t (ω : @NullMeasurableSpace (Cadlag (EuclideanSpace ℝ (Fin d))) mD P) ↦ X t ω)
        (fun t _ ↦ B t) (fun t _ ↦ C t) (fun _ ↦ ν) →
      IsCharacteristics (𝓕₀.nullAugment P') P'.completion h
        (fun t (ω : @NullMeasurableSpace (Cadlag (EuclideanSpace ℝ (Fin d))) mD P') ↦ X t ω)
        (fun t _ ↦ B' t) (fun t _ ↦ C t)
        (fun _ ↦ ν.withDensity fun p ↦ ENNReal.ofReal (Y p.1 p.2)) →
      Monotone A → IsRightContinuous A → A 0 = 0 →
      Measurable c → (∀ t, (c t).PosSemidef) →
      (∀ t i j, C t i j = stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ↦ c s i j) A t) →
      Measurable β → Measurable (Function.uncurry Y) → (∀ t x, 0 ≤ Y t x) →
      (∀ t i, B' t i = B t i +
        stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ↦ ∑ j, c s i j * β s j) A t +
        ∫ p in Set.Iic t ×ˢ Set.univ, h p.2 i * (Y p.1 p.2 - 1) ∂ν) →
      IsLocallyAbsCont 𝓕₀ P' P →
      ∃ (Z N : ℝ≥0 → Cadlag (EuclideanSpace ℝ (Fin d)) → ℝ),
        IsDensityProcess 𝓕₀ P' P Z ∧
        ∀ s : ℝ≥0,
          (∀ ω : Cadlag (EuclideanSpace ℝ (Fin d)),
            (s, ω) ∈ densityDomain (fun t _ ↦ A t) (fun t _ ↦ c t) (fun _ ↦ ν)
              (fun t _ ↦ β t) (fun t _ x ↦ Y t x)) →
          IsFilteredPII (𝓕₀.nullAugment P) P.completion
            (fun t ω ↦ WithLp.toLp 2 fun _ : Fin 1 ↦
              stoppedProcess N (fun _ ↦ (s : WithTop ℝ≥0)) t ω) ∧
          ∀ᵐ ω ∂P.completion, ∀ t ≤ s,
            Z t ω = Z 0 ω * doleansDadeExpReal
              (stoppedProcess N (fun _ ↦ (s : WithTop ℝ≥0)))
              (𝓕₀.nullAugment P) P.completion t ω := by
  sorry

/-- §5.2. **Density process and local equivalence for 1D generalized diffusions** (Jacod–Shiryaev
Theorem III.5.38): on canonical 1D càdlàg path space where `X` is standard Brownian motion under
`P` and `dX = b_t dt + dW` under `P'` (`X_0 = 0`, `∫_0^t |b_s(ω)| ds < ∞` everywhere), with
`T = inf {t : ∫_0^t b_s² ds = ∞}`:
(a) `P' ≪_loc P` implies `P'(T = ∞) = 1`, `Z_t = exp(∫_0^t b_s dX_s − ½ ∫_0^t b_s² ds)` on
    `t ≤ S < T`, and `Z_t = 0` for `t ≥ T`;
(b) `P ≪_loc P'` iff `P(T = ∞) = 1`;
(c) `P(T = ∞) = P'(T = ∞) = 1` implies `P ~_loc P'`;
(d) `∀ ω, T ω = ⊤` implies local uniqueness for `P'`. -/
theorem densityProcess_generalizedDiffusion :
    letI mD : MeasurableSpace (Cadlag (EuclideanSpace ℝ (Fin 1))) :=
      ⨆ t : ℝ≥0, MeasurableSpace.comap
        (fun ω : Cadlag (EuclideanSpace ℝ (Fin 1)) ↦ ω t) inferInstance
    let X : ℝ≥0 → Cadlag (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
      fun t ω ↦ ω t
    have hX_meas : ∀ t, StronglyMeasurable[mD] (X t) := fun t ↦
      (measurable_iff_comap_le.mpr (le_iSup (fun s : ℝ≥0 ↦
        MeasurableSpace.comap (fun ω : Cadlag (EuclideanSpace ℝ (Fin 1)) ↦ ω s) inferInstance)
        t)).stronglyMeasurable
    let ℋ : MeasurableSpace (Cadlag (EuclideanSpace ℝ (Fin 1))) :=
      MeasurableSpace.comap (X 0) inferInstance
    have hℋ : ℋ ≤ mD := le_iSup (fun s : ℝ≥0 ↦
      MeasurableSpace.comap (fun ω : Cadlag (EuclideanSpace ℝ (Fin 1)) ↦ ω s) inferInstance) 0
    let 𝓕_raw : Filtration ℝ≥0 mD := rawProcessFiltration ℋ hℋ X hX_meas
    let 𝓕₀ : Filtration ℝ≥0 mD := 𝓕_raw.rightCont
    ∀ (P P' : @Measure (Cadlag (EuclideanSpace ℝ (Fin 1))) mD)
      [IsProbabilityMeasure P] [IsProbabilityMeasure P']
      (b : ℝ≥0 → Cadlag (EuclideanSpace ℝ (Fin 1)) → ℝ),
      IsStronglyPredictable 𝓕₀ b →
      (∀ ω (t : ℝ≥0), ∫⁻ s in Set.Ioc 0 t, ‖b s ω‖ₑ ∂nnvolume < ∞) →
      P {ω | X 0 ω = 0} = 1 → P' {ω | X 0 ω = 0} = 1 →
      IsCharacteristics (𝓕₀.nullAugment P) P.completion (standardTruncation 1)
        (fun t (ω : @NullMeasurableSpace (Cadlag (EuclideanSpace ℝ (Fin 1))) mD P) ↦ X t ω)
        0 (fun t _ ↦ (t : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 →
      let B' : ℝ≥0 → Cadlag (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
        fun t ω ↦ WithLp.toLp 2 fun _ ↦ ∫ s in Set.Ioc 0 t, b s ω ∂nnvolume
      IsCharacteristics (𝓕₀.nullAugment P') P'.completion (standardTruncation 1)
        (fun t (ω : @NullMeasurableSpace (Cadlag (EuclideanSpace ℝ (Fin 1))) mD P') ↦ X t ω)
        (fun t (ω : @NullMeasurableSpace (Cadlag (EuclideanSpace ℝ (Fin 1))) mD P') ↦ B' t ω)
        (fun t _ ↦ (t : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 →
      let T : Cadlag (EuclideanSpace ℝ (Fin 1)) → WithTop ℝ≥0 := fun ω ↦
        sInf {u : WithTop ℝ≥0 | ∃ t : ℝ≥0, (t : WithTop ℝ≥0) = u ∧
          ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (b s ω ^ 2) ∂nnvolume = ∞}
      (IsLocallyAbsCont 𝓕₀ P' P →
        (∀ᵐ ω ∂P', T ω = ⊤) ∧
        ∃ Z : ℝ≥0 → Cadlag (EuclideanSpace ℝ (Fin 1)) → ℝ,
          IsDensityProcess 𝓕₀ P' P Z ∧
          (∀ S : Cadlag (EuclideanSpace ℝ (Fin 1)) → WithTop ℝ≥0,
            IsStoppingTime (𝓕₀.nullAugment P) S →
            (∀ᵐ ω ∂P.completion, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ S ω → (t : WithTop ℝ≥0) < T ω) →
            ∀ᵐ ω ∂P.completion, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ S ω →
              Z t ω = Real.exp
                (semimartIntegral (ContinuousLinearMap.mul ℝ ℝ)
                  (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ S ω then b s ω else 0)
                  (fun (s : ℝ≥0) ω ↦ X s ω 0) (𝓕₀.nullAugment P) P.completion t ω -
                  (1 / 2 : ℝ) * ∫ s in Set.Ioc 0 t, b s ω ^ 2 ∂nnvolume)) ∧
          ∀ᵐ ω ∂P.completion, ∀ t : ℝ≥0, T ω ≤ (t : WithTop ℝ≥0) → Z t ω = 0) ∧
      (IsLocallyAbsCont 𝓕₀ P P' ↔ ∀ᵐ ω ∂P, T ω = ⊤) ∧
      ((∀ᵐ ω ∂P, T ω = ⊤) → (∀ᵐ ω ∂P', T ω = ⊤) → IsLocallyEquivalent 𝓕₀ P' P) ∧
      ((∀ ω, T ω = ⊤) →
        HasLocalUniqueness 𝓕_raw ℋ (P'.trim hℋ)
          (standardTruncation 1) X B' (fun t _ ↦ (t : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0) := by
  sorry

/-- §5.2. **Explicit density process for quasi-left-continuous point processes** (Jacod–Shiryaev
Theorems III.5.43 and III.5.45): for a point process `N` on `(Ω, mΩ, 𝓕₀)` generated by `(ℋ, N)`
with continuous `P`-compensator `A` and `P'`-compensator `A' = y ● A`, if `P' ≪_loc P`, then
`Z_t = Z_0 · exp(−((y − 1) ● A)_t) · ∏_{T_n ≤ t} y_{T_n}` for `t < inf {s : y ● A_s = ∞}` and `0`
thereafter. -/
theorem densityProcess_multivariatePointProcess
    {𝓕₀ : Filtration ℝ≥0 mΩ} [𝓕₀.IsRightContinuous]
    {P' P : Measure Ω} [IsProbabilityMeasure P'] [IsProbabilityMeasure P]
    {ℋ : MeasurableSpace Ω}
    {N : ℝ≥0 → Ω → ℝ} (hN : IsPointProcess 𝓕₀ N)
    (hgen : IsGeneratedByRM 𝓕₀ ℋ (jumpMeasure fun t ω ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ N t ω))
    {A : ℝ≥0 → Ω → ℝ} (hA_pred : IsStronglyPredictable 𝓕₀ A)
    (hA_mono : ∀ ω, Monotone (A · ω)) (hA_cont : ∀ ω, Continuous (A · ω)) (hA0 : ∀ ω, A 0 ω = 0)
    {y : ℝ≥0 → Ω → ℝ} (hy_pred : IsStronglyPredictable 𝓕₀ y) (hy_nonneg : ∀ t ω, 0 ≤ y t ω)
    (hcompP : IsPredictableCompensator
      (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ N t ω)
      (fun t (ω : @NullMeasurableSpace Ω mΩ P) ↦ A t ω) (𝓕₀.nullAugment P) P.completion)
    (hcompP' : IsPredictableCompensator
      (fun t (ω : @NullMeasurableSpace Ω mΩ P') ↦ N t ω)
      (fun t (ω : @NullMeasurableSpace Ω mΩ P') ↦
        stieltjesIntegralProcess (ContinuousLinearMap.mul ℝ ℝ) y A t ω)
      (𝓕₀.nullAugment P') P'.completion)
    (hlac : IsLocallyAbsCont 𝓕₀ P' P) :
    let T : Ω → WithTop ℝ≥0 := fun ω ↦
      sInf {u : WithTop ℝ≥0 | ∃ t : ℝ≥0, (t : WithTop ℝ≥0) = u ∧
        ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (y s ω) ∂(stieltjesMeasureOfMono (A · ω)) = ∞}
    ∃ Z : ℝ≥0 → Ω → ℝ,
      IsDensityProcess 𝓕₀ P' P Z ∧
      ∀ᵐ ω ∂P.completion, ∀ t : ℝ≥0,
        Z t ω =
          if (t : WithTop ℝ≥0) < T ω then
            Z 0 ω *
              Real.exp (-stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
                (fun s ↦ y s ω - 1) (A · ω) t) *
              ∏ᶠ s : ℝ≥0, if s ≤ t ∧ Δ (N · ω) s = 1 then y s ω else 1
          else 0 := by
  sorry

end ExplicitDensityLocalUniqueness

/-! ## Layer 6: Vector integrals via characteristics, σ-martingale criteria, and Esscher change of measure -/

/-! ### §6.1 Predictable characteristic criterion for vector integrals and characteristics of stochastic integrals -/

section VectorIntegralCharacteristics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}

/-- §6.1. A **good differential factorization** `(A, b, c, K)` of an admissible triplet `(B, C, ν)`
relative to `h` (Jacod–Shiryaev Proposition II.2.9, bundled from `SemimartingaleCharacteristics`
§3.1): `A` is predictable, increasing, right-continuous, vanishing at `0`; `b, c` are predictable
with `c` positive semidefinite; `K` is a predictable kernel satisfying `K({0}) = 0`,
`∫ (‖x‖² ∧ 1) dK ≤ 1`, `ΔA > 0 → b = ∫ h dK`, and `ΔA · K(ℝ^d) ≤ 1`; and `B = b ● A`, `C = c ● A`,
`ν = dA ⊗ K`. -/
structure IsGoodFactorization (𝓕 : Filtration ℝ≥0 mΩ)
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d)))
    (A : ℝ≥0 → Ω → ℝ) (b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (K : @Kernel (ℝ≥0 × Ω) (EuclideanSpace ℝ (Fin d)) 𝓕.predictable inferInstance) : Prop where
  isAdmissibleTriplet : IsAdmissibleTriplet 𝓕 h B C ν
  A_pred : IsStronglyPredictable 𝓕 A
  A_mono : ∀ ω, Monotone (A · ω)
  A_rc : ∀ ω, IsRightContinuous (A · ω)
  A_zero : ∀ ω, A 0 ω = 0
  b_pred : IsStronglyPredictable 𝓕 b
  c_pred : IsStronglyPredictable 𝓕 c
  c_psd : ∀ t ω, (c t ω).PosSemidef
  K_zero : ∀ s ω, K (s, ω) {0} = 0
  K_min : ∀ s ω, ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(K (s, ω)) ≤ 1
  K_jump : ∀ s ω, 0 < Δ (A · ω) s → b s ω = ∫ x, h x ∂(K (s, ω))
  K_atom : ∀ s ω, ENNReal.ofReal (Δ (A · ω) s) * K (s, ω) Set.univ ≤ 1
  B_eq : ∀ ω t, B t ω = stieltjesIntegralProcess (ContinuousLinearMap.lsmul ℝ ℝ).flip b A t ω
  C_eq : ∀ ω t i j, C t ω i j =
    stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ↦ c s ω i j) (A · ω) t
  ν_eq : ∀ ω, ∀ W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ≥0∞, IsPredictableFunction 𝓕 W →
    ∫⁻ p, W p.1 ω p.2 ∂(ν ω) =
      ∫⁻ s, (∫⁻ x, W s ω x ∂(K (s, ω))) ∂(stieltjesMeasureOfMono (A · ω))

/-- §6.1. The **predictable characteristic integrability functional** `v(H)` in `ℝ≥0∞`
(Jacod–Shiryaev Theorem III.6.30, p. 212) associated with a good differential factorization
`(A, b, c, K)` relative to `h`:
`v(H)_s = H_sᵀ c_s H_s + (∫ (1 ∧ |⟪H_s, x⟫|²) K_s(dx) − ΔA_s (∫_{D_s} ⟪H_s, x⟫ K_s(dx))²)`
`+ |⟪H_s, b_s⟫ + ∫ (1_{D_s}(x) ⟪H_s, x⟫ − ⟪H_s, h(x)⟫) K_s(dx)|`, where
`D_s = {x | |⟪H_s, x⟫| ≤ 1}` (aligning with `h'_1(u) = u 1_{|u| ≤ 1}`). -/
noncomputable def vectorIntegralCharVar
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (A : ℝ≥0 → Ω → ℝ)
    (b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (K : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (H : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  let quadTerm : ℝ≥0∞ :=
    ENNReal.ofReal (∑ i, ∑ j, H s ω i * c s ω i j * H s ω j)
  let D : Set (EuclideanSpace ℝ (Fin d)) := {x | |⟪H s ω, x⟫| ≤ 1}
  let jumpVarTerm : ℝ≥0∞ :=
    (∫⁻ x, ENNReal.ofReal (min 1 (⟪H s ω, x⟫ ^ 2)) ∂(K s ω)) -
      ENNReal.ofReal (Δ (A · ω) s * (∫ x in D, ⟪H s ω, x⟫ ∂(K s ω)) ^ 2)
  let driftInt : ℝ≥0∞ :=
    ∫⁻ x, ‖D.indicator (fun y ↦ ⟪H s ω, y⟫) x - ⟪H s ω, h x⟫‖ₑ ∂(K s ω)
  let driftTerm : ℝ≥0∞ :=
    if driftInt = ∞ then ∞
    else ‖⟪H s ω, b s ω⟫ + ∫ x, (D.indicator (fun y ↦ ⟪H s ω, y⟫) x - ⟪H s ω, h x⟫) ∂(K s ω)‖ₑ
  quadTerm + jumpVarTerm + driftTerm

variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- §6.1. **Predictable characteristic criterion for `H ∈ L(X)` and continuous-part identity**
(Jacod–Shiryaev Theorem III.6.30 and Proposition III.6.22a): a predictable `ℝ^d`-valued process `H`
belongs to `L(X)` (`IsSemimartIntegrable (innerSL ℝ) H X 𝓕 P`) iff `∫_{(0, t]} v(H)_s dA_s < ∞`
a.s. for every `t : ℝ≥0`; moreover `H ∈ L(X)` implies `H ∈ L²_loc(Xᶜ)` and `(H ● X)ᶜ ≡ H ● Xᶜ`. -/
theorem isSemimartIntegrable_iff_vectorIntegralCharVar
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    {A : ℝ≥0 → Ω → ℝ} {b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {K : @Kernel (ℝ≥0 × Ω) (EuclideanSpace ℝ (Fin d)) 𝓕.predictable inferInstance}
    (hchar : IsCharacteristics 𝓕 P h X B C ν)
    (hgood : IsGoodFactorization 𝓕 h B C ν A b c K)
    {H : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hH : IsStronglyPredictable 𝓕 H) :
    (IsSemimartIntegrable (innerSL ℝ) H X 𝓕 P ↔
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        ∫⁻ s in Set.Ioc 0 t,
          vectorIntegralCharVar h A b c (fun s ω ↦ K (s, ω)) H s ω
            ∂(stieltjesMeasureOfMono (A · ω)) < ∞) ∧
    (IsSemimartIntegrable (innerSL ℝ) H X 𝓕 P →
      InL2LocCont 𝓕 P A c H ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        semimartContinuousPart (semimartIntegral (innerSL ℝ) H X 𝓕 P) 𝓕 P t ω =
          contLocalMartIntegral H (semimartContinuousPart X 𝓕 P) 𝓕 P t ω) := by
  sorry

/-- §6.1. **Characteristics of a vector stochastic integral `H ● X`** (Jacod–Shiryaev §III.7a,
eq. III.7.13): for `H ∈ L(X)` and any 1D truncation function `h'`, the real semimartingale
`Y = H ● X` has characteristics `(B', C', ν')` with `B' = b' ● A` a.s.
(`b'_s = ⟪H_s, b_s⟫ + ∫ (h'(⟪H_s, x⟫) − ⟪H_s, h(x)⟫) K_s(dx)`), `C' = (Hᵀ c H) ● A` a.s., and
`ν' = ((s, x) ↦ (s, ⟪H_s, x⟫))_* ν` restricted off `{0}`. -/
theorem characteristics_vectorSemimartIntegral
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {h' : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} (hh' : IsTruncationFunction h')
    {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    {A : ℝ≥0 → Ω → ℝ} {b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {K : @Kernel (ℝ≥0 × Ω) (EuclideanSpace ℝ (Fin d)) 𝓕.predictable inferInstance}
    (hchar : IsCharacteristics 𝓕 P h X B C ν)
    (hgood : IsGoodFactorization 𝓕 h B C ν A b c K)
    {H : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hH : IsSemimartIntegrable (innerSL ℝ) H X 𝓕 P) :
    let Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) :=
      fun t ω ↦ WithLp.toLp 2 fun _ ↦ semimartIntegral (innerSL ℝ) H X 𝓕 P t ω
    let b' : ℝ≥0 → Ω → ℝ := fun s ω ↦
      ⟪H s ω, b s ω⟫ +
        ∫ x, (h' (WithLp.toLp 2 fun _ ↦ ⟪H s ω, x⟫) 0 - ⟪H s ω, h x⟫) ∂(K (s, ω))
    let ν' : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin 1)) := fun ω ↦
      ((ν ω).map fun p ↦ (p.1, WithLp.toLp 2 fun _ ↦ ⟪H p.1 ω, p.2⟫)).restrict
        (Set.univ ×ˢ ({0}ᶜ))
    ∃ (B' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1))
      (C' : ℝ≥0 → Ω → Matrix (Fin 1) (Fin 1) ℝ),
      IsCharacteristics 𝓕 P h' Y B' C' ν' ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        B' t ω 0 = stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ) (fun s ↦ b' s ω) (A · ω) t ∧
        C' t ω 0 0 = stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
          (fun s ↦ ∑ i, ∑ j, H s ω i * c s ω i j * H s ω j) (A · ω) t) := by
  sorry

end VectorIntegralCharacteristics

/-! ### §6.2 Characteristic criterion for σ-martingales and Σ-localization -/

section SigmaMartingaleCharacteristics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}

/-- §6.2. **Σ-localized martingale** (Jacod–Shiryaev Definition III.6.33): a semimartingale `X`
for which there exists an increasing sequence of predictable sets `E_n ↑ ℝ≥0 × Ω` such that each
`1_{E_n} ● X` is a uniformly integrable martingale. -/
def IsSigmaLocalizedMartingale (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) : Prop :=
  IsSemimartingale X 𝓕 P ∧
    ∃ E : ℕ → Set (ℝ≥0 × Ω),
      (∀ n, MeasurableSet[𝓕.predictable] (E n)) ∧
      Monotone E ∧ (⋃ n, E n) = Set.univ ∧
      ∀ n,
        let Yn := semimartIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
          (fun t ω ↦ (E n).indicator (1 : ℝ≥0 × Ω → ℝ) (t, ω)) X 𝓕 P
        Martingale Yn 𝓕 P ∧ UniformIntegrable Yn 1 P

variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- §6.2. **Equivalence of σ-martingales, Σ-localization, and `ℋ¹`-integrator form, plus
stability under Σ-localization and vector integration** (Jacod–Shiryaev Propositions III.6.34 and
III.6.42, Theorem III.6.41): `IsSigmaMartingale X 𝓕 P`, `IsSigmaLocalizedMartingale X 𝓕 P`, and
representation `X^i − X_0^i ≡ K⁻¹ ● N^i` with `ℋ¹`-martingales `N^i` and `0 < K ≤ 1` predictable
are equivalent; `IsSigmaMartingale` is closed under Σ-localization and preserved by `H ● X` for
every `H ∈ L(X)`. -/
theorem isSigmaMartingale_iff_sigmaLocalized_and_stable
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    List.TFAE
      [IsSigmaMartingale X 𝓕 P,
       IsSigmaLocalizedMartingale X 𝓕 P,
       IsSemimartingale X 𝓕 P ∧
         ∃ (N : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (K : ℝ≥0 → Ω → ℝ),
           IsLocalMartingale N 𝓕 P ∧ StronglyAdapted 𝓕 N ∧ (∀ ω, IsCadlag (N · ω)) ∧
           (∀ i, ∫⁻ ω, (⨆ t : ℝ≥0, ENNReal.ofReal
             (Real.sqrt (semimartQuadVariation (fun s ω' ↦ N s ω' i) 𝓕 P t ω))) ∂P < ∞) ∧
           IsStronglyPredictable 𝓕 K ∧ (∀ t ω, 0 < K t ω ∧ K t ω ≤ 1) ∧
           (∀ i, IsSemimartIntegrable (ContinuousLinearMap.lsmul ℝ ℝ)
             (fun t ω ↦ (K t ω)⁻¹) (fun t ω ↦ N t ω i) 𝓕 P) ∧
           ∀ i, ∀ᵐ ω ∂P, ∀ t, X t ω i - X 0 ω i =
             semimartIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
               (fun s ω' ↦ (K s ω')⁻¹) (fun s ω' ↦ N s ω' i) 𝓕 P t ω] ∧
    (IsSemimartingale X 𝓕 P →
      (∃ E : ℕ → Set (ℝ≥0 × Ω),
        (∀ n, MeasurableSet[𝓕.predictable] (E n)) ∧ Monotone E ∧ (⋃ n, E n) = Set.univ ∧
        ∀ n, IsSigmaMartingale
          (semimartIntegral (ContinuousLinearMap.lsmul ℝ ℝ)
            (fun t ω ↦ (E n).indicator (1 : ℝ≥0 × Ω → ℝ) (t, ω)) X 𝓕 P) 𝓕 P) →
      IsSigmaMartingale X 𝓕 P) ∧
    (IsSigmaMartingale X 𝓕 P →
      ∀ H : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), IsSemimartIntegrable (innerSL ℝ) H X 𝓕 P →
        IsSigmaMartingale (semimartIntegral (innerSL ℝ) H X 𝓕 P) 𝓕 P) := by
  sorry

/-- §6.2. **Characteristic criterion for σ-martingales and local martingales** (Jacod–Shiryaev
Proposition III.6.35, Remark III.6.39, and p. 216): in terms of a good factorization
`(A, b, c, K)`, `X` is a σ-martingale iff `P(dω) dA_t(ω)`-a.e.: (i) `∫ (‖x‖² ∧ ‖x‖) K_t(dx) < ∞`,
(ii) `b_t + ∫ (x − h(x)) K_t(dx) = 0`, and (iii) `ΔA_t > 0 → ∫ x K_t(dx) = 0`. Moreover
`X − X_0 ∈ ℳ_loc` iff `X` is a special σ-martingale, every real σ-martingale bounded from below is
a local martingale (Ansel–Stricker), and every stationary `PIIS` σ-martingale is a true martingale.
-/
theorem isSigmaMartingale_and_isLocalMartingale_iff_characteristics
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    {A : ℝ≥0 → Ω → ℝ} {b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {K : @Kernel (ℝ≥0 × Ω) (EuclideanSpace ℝ (Fin d)) 𝓕.predictable inferInstance}
    (hchar : IsCharacteristics 𝓕 P h X B C ν)
    (hgood : IsGoodFactorization 𝓕 h B C ν A b c K) :
    (IsSigmaMartingale X 𝓕 P ↔
      ∀ᵐ ω ∂P, ∀ᵐ s ∂(stieltjesMeasureOfMono (A · ω)),
        (∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) ‖x‖) ∂(K (s, ω)) < ∞) ∧
        (b s ω + ∫ x, (x - h x) ∂(K (s, ω)) = 0) ∧
        (0 < Δ (A · ω) s → ∫ x, x ∂(K (s, ω)) = 0)) ∧
    (IsLocalMartingale (fun t ω ↦ X t ω - X 0 ω) 𝓕 P ↔
      IsSigmaMartingale X 𝓕 P ∧ IsSpecialSemimartingale X 𝓕 P) ∧
    (∀ Y : ℝ≥0 → Ω → ℝ, IsSigmaMartingale Y 𝓕 P → (∃ m : ℝ, ∀ t ω, m ≤ Y t ω) →
      IsLocalMartingale (fun t ω ↦ Y t ω - Y 0 ω) 𝓕 P) ∧
    (IsFilteredPIIS 𝓕 P X → IsSigmaMartingale X 𝓕 P → Martingale X 𝓕 P) := by
  sorry

end SigmaMartingaleCharacteristics

/-! ### §6.3 Laplace cumulant processes and Esscher change of measure -/

section LaplaceCumulantAndEsscher

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}

/-- §6.3. The differential Laplace cumulant density
`κ(θ)_t = ⟪θ_t, b_t⟫ + ½ θ_tᵀ c_t θ_t + ∫ (e^{⟪θ_t, x⟫} − 1 − ⟪θ_t, h(x)⟫) K_t(dx)`
(Jacod–Shiryaev eq. III.7.6). -/
noncomputable def laplaceCumulantDensity
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    {mΩprod : MeasurableSpace (ℝ≥0 × Ω)}
    (K : @Kernel (ℝ≥0 × Ω) (EuclideanSpace ℝ (Fin d)) mΩprod inferInstance)
    (θ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s : ℝ≥0) (ω : Ω) : ℝ :=
  ⟪θ s ω, b s ω⟫ + (1 / 2 : ℝ) * (∑ i, ∑ j, θ s ω i * c s ω i j * θ s ω j) +
    ∫ x, (Real.exp ⟪θ s ω, x⟫ - 1 - ⟪θ s ω, h x⟫) ∂(K (s, ω))

/-- §6.3. The **Laplace cumulant process** `K̃^X(θ)` of `X` at `θ ∈ L(X)` (Jacod–Shiryaev
Definition III.7.2a): the predictable finite-variation canonical drift of the special
semimartingale `ℒog(exp(θ ● X))`. -/
structure IsLaplaceCumulant (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (X θ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (Ktilde : ℝ≥0 → Ω → ℝ) : Prop where
  isSemimartIntegrable : IsSemimartIntegrable (innerSL ℝ) θ X 𝓕 P
  isExponentiallySpecial : IsExponentiallySpecial (semimartIntegral (innerSL ℝ) θ X 𝓕 P) 𝓕 P
  isStronglyPredictable : IsStronglyPredictable 𝓕 Ktilde
  hasFiniteVariation : HasFiniteVariation Ktilde
  zero : Ktilde 0 = 0
  exists_canonical :
    ∃ M : ℝ≥0 → Ω → ℝ,
      IsSemimartingaleDecomposition
        (stochasticLogReal (fun t ω ↦ Real.exp (semimartIntegral (innerSL ℝ) θ X 𝓕 P t ω)) 𝓕 P)
        M Ktilde 𝓕 P

/-- §6.3. The **modified Laplace cumulant process** `K^X(θ) = log ℰ(K̃^X(θ))` (Jacod–Shiryaev
Definition III.7.2b, eq. III.7.3). -/
noncomputable def modifiedLaplaceCumulant (Ktilde : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) [IsFiniteMeasure P] [𝓕.IsRightContinuous] [𝓕.IsComplete P]
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.log (doleansDadeExpReal Ktilde 𝓕 P t ω)

/-- §6.3. The **Esscher density local martingale** `Z^θ = exp(θ ● X − K^X(θ))` (Jacod–Shiryaev
eq. III.7.17; Kallsen–Shiryaev 2002). -/
noncomputable def esscherDensity (X θ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (Kmod : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (semimartIntegral (innerSL ℝ) θ X 𝓕 P t ω - Kmod t ω)

/-- §6.3. The Esscher compensated-jump integrand
`W^θ(t, ω, x) = (e^{⟪θ_t, x⟫} − 1) / (1 + ΔK̃^X(θ)_t)` (Jacod–Shiryaev eq. III.7.25). -/
noncomputable def esscherJumpIntegrand (θ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (Ktilde : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.exp ⟪θ s ω, x⟫ - 1) / (1 + Δ (Ktilde · ω) s)

variable {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous] [𝓕.IsComplete P]

/-- §6.3. **Characteristic formula for Laplace cumulants and exponential compensator**
(Jacod–Shiryaev Theorem III.7.4 and Proposition III.7.14; Kallsen–Shiryaev 2002, Theorem 2.18):
for `θ ∈ L(X)` with `θ ● X` exponentially special, `K̃^X(θ)` exists uniquely as `κ(θ) ● A` (with
`∫_{(0, t]} |κ(θ)_s| dA_s < ∞` a.s.), has jumps `ΔK̃^X(θ)_t = ∫ (e^{⟪θ_t, x⟫} − 1) ν({t} × dx) > −1`,
and `K^X(θ) = log ℰ(K̃^X(θ)) = K̃^X(θ) + ∑ (log(1 + ΔK̃^X(θ)) − ΔK̃^X(θ))` is the exponential
compensator of `θ ● X` (agreeing with `K̃^X(θ)` continuously when `X` is quasi-left-continuous). -/
theorem laplaceCumulant_characteristics_and_expCompensator
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    {A : ℝ≥0 → Ω → ℝ} {b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {F : @Kernel (ℝ≥0 × Ω) (EuclideanSpace ℝ (Fin d)) 𝓕.predictable inferInstance}
    (hchar : IsCharacteristics 𝓕 P h X B C ν)
    (hgood : IsGoodFactorization 𝓕 h B C ν A b c F)
    {θ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hθ : IsSemimartIntegrable (innerSL ℝ) θ X 𝓕 P)
    (hexp : IsExponentiallySpecial (semimartIntegral (innerSL ℝ) θ X 𝓕 P) 𝓕 P) :
    ∃ Ktilde : ℝ≥0 → Ω → ℝ,
      IsLaplaceCumulant 𝓕 P X θ Ktilde ∧
      (∀ Ktilde', IsLaplaceCumulant 𝓕 P X θ Ktilde' → ∀ᵐ ω ∂P, ∀ t, Ktilde' t ω = Ktilde t ω) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        (∫⁻ s in Set.Ioc 0 t, ‖laplaceCumulantDensity h b c F θ s ω‖ₑ
          ∂(stieltjesMeasureOfMono (A · ω)) < ∞) ∧
        Ktilde t ω = stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
          (fun s ↦ laplaceCumulantDensity h b c F θ s ω) (A · ω) t ∧
        Δ (Ktilde · ω) t = sliceIntegral ν (fun s ω x ↦ Real.exp ⟪θ s ω, x⟫ - 1) t ω ∧
        -1 < Δ (Ktilde · ω) t ∧
        modifiedLaplaceCumulant Ktilde 𝓕 P t ω = Ktilde t ω +
          ∑' s : Set.Iic t, (Real.log (1 + Δ (Ktilde · ω) s.1) - Δ (Ktilde · ω) s.1)) ∧
      IsExponentialCompensator (semimartIntegral (innerSL ℝ) θ X 𝓕 P)
        (modifiedLaplaceCumulant Ktilde 𝓕 P) 𝓕 P ∧
      (IsQuasiLeftContinuous 𝓕 P X →
        ∀ᵐ ω ∂P, ∀ t, modifiedLaplaceCumulant Ktilde 𝓕 P t ω = Ktilde t ω ∧
          Continuous (modifiedLaplaceCumulant Ktilde 𝓕 P · ω)) := by
  sorry

/-- §6.3. **Doléans-Dade representation and Girsanov characteristics of the Esscher density**
(Jacod–Shiryaev Theorem III.7.23; Kallsen–Shiryaev 2002):
(a) `Z^θ = ℰ(θ ● Xᶜ + W^θ * (μ^X − ν))` with `W^θ = esscherJumpIntegrand θ Ktilde ∈ G_loc(μ^X)`;
(b) when `Z^θ` is a uniformly integrable martingale with positive terminal limit `Z^θ_∞`,
    `P^θ = Z^θ_∞ · P` is an equivalent probability measure on the same complete basis `𝓕` under
    which `X` has characteristics `(B^θ, C, Y^θ · ν)` with
    `Y^θ(t, x) = e^{⟪θ_t, x⟫} / (1 + ΔK̃^X(θ)_t)` and
    `B^θ = B + (c θ) ● A + h(Y^θ − 1) * ν` `P^θ`-a.s. -/
theorem esscherDensity_doleansDade_and_characteristics
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    {A : ℝ≥0 → Ω → ℝ} {b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {F : @Kernel (ℝ≥0 × Ω) (EuclideanSpace ℝ (Fin d)) 𝓕.predictable inferInstance}
    (hchar : IsCharacteristics 𝓕 P h X B C ν)
    (hgood : IsGoodFactorization 𝓕 h B C ν A b c F)
    {θ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {Ktilde : ℝ≥0 → Ω → ℝ}
    (hK : IsLaplaceCumulant 𝓕 P X θ Ktilde) :
    let Kmod := modifiedLaplaceCumulant Ktilde 𝓕 P
    let Zθ := esscherDensity X θ Kmod 𝓕 P
    let Wθ := esscherJumpIntegrand θ Ktilde
    let Yθ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun s ω x ↦ Real.exp ⟪θ s ω, x⟫ / (1 + Δ (Ktilde · ω) s)
    (InL2LocCont 𝓕 P A c θ ∧ InGloc 𝓕 P (jumpMeasure X) ν Wθ ∧
      ∀ᵐ ω ∂P, ∀ t, Zθ t ω = doleansDadeExpReal
        (fun s ω ↦ contLocalMartIntegral θ (semimartContinuousPart X 𝓕 P) 𝓕 P s ω +
          compensatedRMIntegral 𝓕 P (jumpMeasure X) ν Wθ s ω) 𝓕 P t ω) ∧
    (∀ (Z_inf : Ω → ℝ) (hZ_meas : Measurable Z_inf),
      Martingale Zθ 𝓕 P → UniformIntegrable Zθ 1 P →
      ∀ (hZ_pos : ∀ᵐ ω ∂P, 0 < Z_inf ω ∧ Tendsto (Zθ · ω) atTop (𝓝 (Z_inf ω)))
        (hZ_int : ∫⁻ ω, ENNReal.ofReal (Z_inf ω) ∂P = 1),
      let Pθ : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal (Z_inf ω)
      haveI : IsProbabilityMeasure Pθ := ⟨by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hZ_int⟩
      haveI : 𝓕.IsComplete Pθ :=
        Filtration.IsComplete.of_absolutelyContinuous (μ := P)
          (withDensity_absolutelyContinuous' hZ_meas.ennreal_ofReal.aemeasurable
            (hZ_pos.mono fun _ h ↦ (ENNReal.ofReal_pos.mpr h.1).ne'))
      Pθ ≪ P ∧ P ≪ Pθ ∧
      ∃ Bθ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
        (∀ᵐ ω ∂Pθ, ∀ t i,
          Bθ t ω i = B t ω i +
            stieltjesIntegral (ContinuousLinearMap.mul ℝ ℝ)
              (fun s ↦ ∑ j, c s ω i j * θ s ω j) (A · ω) t +
            integralRandomMeasure ν (fun s ω x ↦ h x i * (Yθ s ω x - 1)) t ω) ∧
        IsCharacteristics 𝓕 Pθ h X Bθ C (weightedRandomMeasure Yθ ν)) := by
  sorry

/-- §6.3. **Esscher martingale criteria for `e^{X^i − X_0^i}` and `X − X_0`** (Jacod–Shiryaev
Theorems III.7.18 and III.7.28): under an Esscher probability measure `P^θ = Z^θ_∞ · P`,
(a) `e^{X^i − X_0^i}` is a `P^θ`-local martingale iff `(θ + e_i) ● X` is exponentially special and
    `K^X(θ + e_i) ≡ K^X(θ)`;
(b) `X − X_0` is a `P^θ`-local martingale iff `e^{⟪θ, x⟫}(‖x‖² ∧ ‖x‖) * ν ∈ 𝒜_loc⁺` and
    `P(dω) dA_t(ω)`-a.e.,
    `b_t + c_t θ_t + ∫ ((e^{⟪θ_t, x⟫} / (1 + ΔK̃^X(θ)_t)) x − h(x)) F_t(dx) = 0` and
    `ΔA_t > 0 → ∫ e^{⟪θ_t, x⟫} x F_t(dx) = 0`. -/
theorem esscher_martingale_criteria
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : IsTruncationFunction h)
    {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ν : Ω → Measure (ℝ≥0 × EuclideanSpace ℝ (Fin d))}
    {A : ℝ≥0 → Ω → ℝ} {b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {c : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {F : @Kernel (ℝ≥0 × Ω) (EuclideanSpace ℝ (Fin d)) 𝓕.predictable inferInstance}
    (hchar : IsCharacteristics 𝓕 P h X B C ν)
    (hgood : IsGoodFactorization 𝓕 h B C ν A b c F)
    {θ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {Ktilde : ℝ≥0 → Ω → ℝ}
    (hK : IsLaplaceCumulant 𝓕 P X θ Ktilde)
    {Z_inf : Ω → ℝ} (hZ_meas : Measurable Z_inf)
    (hUI :
      let Zθ := esscherDensity X θ (modifiedLaplaceCumulant Ktilde 𝓕 P) 𝓕 P
      Martingale Zθ 𝓕 P ∧ UniformIntegrable Zθ 1 P)
    (hZ_pos :
      let Zθ := esscherDensity X θ (modifiedLaplaceCumulant Ktilde 𝓕 P) 𝓕 P
      ∀ᵐ ω ∂P, 0 < Z_inf ω ∧ Tendsto (Zθ · ω) atTop (𝓝 (Z_inf ω)))
    (hZ_int : ∫⁻ ω, ENNReal.ofReal (Z_inf ω) ∂P = 1) :
    let Kmod := modifiedLaplaceCumulant Ktilde 𝓕 P
    let Pθ : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal (Z_inf ω)
    haveI : IsProbabilityMeasure Pθ := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hZ_int⟩
    haveI : 𝓕.IsComplete Pθ :=
      Filtration.IsComplete.of_absolutelyContinuous (μ := P)
        (withDensity_absolutelyContinuous' hZ_meas.ennreal_ofReal.aemeasurable
          (hZ_pos.mono fun _ h ↦ (ENNReal.ofReal_pos.mpr h.1).ne'))
    (∀ i : Fin d,
      let θi : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
        fun s ω ↦ θ s ω + EuclideanSpace.single i 1
      IsLocalMartingale (fun t ω ↦ Real.exp (X t ω i - X 0 ω i)) 𝓕 Pθ ↔
        IsExponentiallySpecial (semimartIntegral (innerSL ℝ) θi X 𝓕 P) 𝓕 P ∧
        ∃ Ktilde_i, IsLaplaceCumulant 𝓕 P X θi Ktilde_i ∧
          ∀ᵐ ω ∂P, ∀ t, modifiedLaplaceCumulant Ktilde_i 𝓕 P t ω = Kmod t ω) ∧
    (IsLocalMartingale (fun t ω ↦ X t ω - X 0 ω) 𝓕 Pθ ↔
      IsLocIntegrableIncreasing 𝓕 P
        (lintegralRandomMeasure ν
          (fun s ω x ↦ ENNReal.ofReal (Real.exp ⟪θ s ω, x⟫ * min (‖x‖ ^ 2) ‖x‖))) ∧
      ∀ᵐ ω ∂P, ∀ᵐ s ∂(stieltjesMeasureOfMono (A · ω)),
        (b s ω + (c s ω).mulVec (θ s ω) +
          ∫ x, ((Real.exp ⟪θ s ω, x⟫ / (1 + Δ (Ktilde · ω) s)) • x - h x) ∂(F (s, ω)) = 0) ∧
        (0 < Δ (A · ω) s → ∫ x, Real.exp ⟪θ s ω, x⟫ • x ∂(F (s, ω)) = 0)) := by
  sorry

end LaplaceCumulantAndEsscher

end TauCetiRoadmap.SemimartingaleGirsanovAndMartingaleProblems
