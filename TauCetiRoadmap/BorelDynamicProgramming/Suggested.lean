/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib
public import TauCeti.Probability.Kernel.PMF
public import TauCetiRoadmap.PolishProbabilityMeasuresAndSemianalyticSelection.Suggested

/-!
# Borel-space discrete-time stochastic dynamic programming: target signatures

**This file is not the roadmap and is not an exhaustive checklist.** The definitive specification is
`README.md`. These declarations give Lean 4 target signatures against the pinned Mathlib, Tau Ceti,
and `PolishProbabilityMeasuresAndSemianalyticSelection` libraries for the definitions, instances,
and headline theorems of Layers 1–5; discharging the statements here finishes neither a layer nor
the roadmap.

Consumed Mathlib, Tau Ceti, and upstream roadmap declarations are listed in `README.md` under Exact
supplier contracts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Finset Function Topology TopologicalSpace MeasurableSpace MeasureTheory
  ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology
open TauCetiRoadmap.PolishProbabilityMeasuresAndSemianalyticSelection

universe u v

namespace TauCetiRoadmap.BorelDynamicProgramming

/-! ## Layer 1: Borel stochastic control models, universally measurable policies, and trajectory
laws -/

section Layer1

/-! ### §1.1 Borel stochastic control models and one-step DP operators -/

/-- §1.1: extending a domain-restricted one-stage cost `g₀ : Γ → EReal` to `S × C` by `⊤`
outside `Γ` (Bertsekas–Shreve, §8.1). -/
def extendCost {S : Type u} {C : Type v} (Γ : Set (S × C)) (g₀ : Γ → EReal) (p : S × C) : EReal :=
  @dite EReal (p ∈ Γ) (Classical.propDecidable _) (fun hp ↦ g₀ ⟨p, hp⟩) (fun _ ↦ ⊤)

/-- §1.1: `extendCost Γ g₀` is lower semianalytic on `S × C` iff `g₀` is lower semianalytic in the
subspace topology on `Γ`. -/
theorem isLowerSemianalytic_extendCost_iff {S : Type u} {C : Type v}
    [TopologicalSpace S] [TopologicalSpace C] (Γ : Set (S × C)) (g₀ : Γ → EReal) :
    IsLowerSemianalytic (extendCost Γ g₀) ↔ IsLowerSemianalytic g₀ := by
  sorry

/-- §1.1: discrete-time Borel stochastic control model on Polish Borel `S, C` with analytic
constraint `constraint ⊆ S × C` having nonempty sections, Borel Markov kernel `trans`, lower
semianalytic `cost`, and `discount : ℝ≥0` (Bertsekas–Shreve, §8.1 and §9.1). -/
structure BorelControlModel (S : Type u) (C : Type v)
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [TopologicalSpace C] [PolishSpace C] [MeasurableSpace C] [BorelSpace C] where
  /-- Analytic control-constraint set `Γ ⊆ S × C` of admissible state-control pairs. -/
  constraint : Set (S × C)
  /-- Analyticity of the constraint set `Γ`. -/
  analyticSet_constraint : AnalyticSet constraint
  /-- Every state admits at least one feasible control. -/
  nonempty_section : ∀ x : S, ∃ u : C, (x, u) ∈ constraint
  /-- Borel Markov transition kernel `t(dx' | x, u)`. -/
  trans : Kernel (S × C) S
  /-- Every transition distribution is a probability measure. -/
  isMarkovKernel_trans : IsMarkovKernel trans
  /-- Lower semianalytic one-stage cost `g : S × C → EReal`. -/
  cost : S × C → EReal
  /-- Lower semianalyticity of the one-stage cost. -/
  isLowerSemianalytic_cost : IsLowerSemianalytic cost
  /-- Nonnegative discount factor `α : ℝ≥0`. -/
  discount : ℝ≥0

attribute [instance] BorelControlModel.isMarkovKernel_trans

namespace BorelControlModel

variable {S : Type u} {C : Type v}
  [TopologicalSpace S] [PolishSpace S] [mS : MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace C] [PolishSpace C] [mC : MeasurableSpace C] [BorelSpace C]

/-- §1.1: one-step state-action objective
`H(x, u, J) = g(x, u) +^u α · erealIntegral (t(· | x, u)) J` under `erealUpperAdd`. -/
def bellmanArg (M : BorelControlModel S C) (J : S → EReal) (p : S × C) : EReal :=
  erealUpperAdd (M.cost p) (((M.discount : ℝ) : EReal) * erealIntegral (M.trans p) J)

/-- §1.1: one-step Bellman optimality operator `T(J)(x) = inf_{u ∈ Γ_x} H(x, u, J)`, wrapping
`bellmanInf` (Bertsekas–Shreve, §8.2 and §9.4). -/
def bellmanOp (M : BorelControlModel S C) (J : S → EReal) (x : S) : EReal :=
  bellmanInf M.constraint M.trans M.cost M.discount J x

/-- §1.1: one-step policy evaluation operator `T_μ(J)(x) = erealIntegral (μ x) (H(x, ·, J))` for a
universally measurable decision kernel `μ : UMKernel S C` (Bertsekas–Shreve, §8.2 and §9.1). -/
def evalOp (M : BorelControlModel S C) (μ : UMKernel S C) (J : S → EReal) (x : S) : EReal :=
  erealIntegral (UMKernel.eval μ x) fun u ↦ M.bellmanArg J (x, u)

/-- §1.1: one-step deterministic policy evaluation operator `T_f(J)(x) = H(x, f x, J)`. -/
def detEvalOp (M : BorelControlModel S C) (f : S → C) (J : S → EReal) (x : S) : EReal :=
  M.bellmanArg J (x, f x)

/-- §1.1: `M.bellmanOp J` equals `partialInf M.constraint (M.bellmanArg J)`. -/
theorem bellmanOp_eq_partialInf_bellmanArg (M : BorelControlModel S C) (J : S → EReal) :
    M.bellmanOp J = partialInf M.constraint (M.bellmanArg J) :=
  rfl

/-- §1.1: on a deterministic universally measurable kernel `f : S → C`, `M.evalOp` reduces to
`M.detEvalOp`. -/
theorem evalOp_deterministic_eq_detEvalOp (M : BorelControlModel S C)
    (f : S → C) (hf : UniversallyMeasurable f) (J : S → EReal) :
    M.evalOp (@Kernel.deterministic S C (universallyMeasurableSpace mS) mC f hf) J =
      M.detEvalOp f J := by
  sorry

/-- §1.1: `M.bellmanArg J` is lower semianalytic whenever `J` is lower semianalytic
(Bertsekas–Shreve, §8.2). -/
theorem isLowerSemianalytic_bellmanArg (M : BorelControlModel S C)
    {J : S → EReal} (hJ : IsLowerSemianalytic J) :
    IsLowerSemianalytic (M.bellmanArg J) := by
  sorry

/-- §1.1: `M.bellmanOp` preserves lower semianalyticity (Bertsekas–Shreve, §8.2). -/
theorem isLowerSemianalytic_bellmanOp (M : BorelControlModel S C)
    {J : S → EReal} (hJ : IsLowerSemianalytic J) :
    IsLowerSemianalytic (M.bellmanOp J) := by
  sorry

/-- §1.1: monotonicity of `M.bellmanOp`. -/
theorem bellmanOp_mono (M : BorelControlModel S C) {J₁ J₂ : S → EReal} (h : J₁ ≤ J₂) :
    M.bellmanOp J₁ ≤ M.bellmanOp J₂ := by
  sorry

/-- §1.1: monotonicity of `M.evalOp μ`. -/
theorem evalOp_mono (M : BorelControlModel S C) (μ : UMKernel S C)
    {J₁ J₂ : S → EReal} (h : J₁ ≤ J₂) :
    M.evalOp μ J₁ ≤ M.evalOp μ J₂ := by
  sorry

/-- §1.1: `M.evalOp μ` preserves universal measurability for any Markov `μ : UMKernel S C`. -/
theorem universallyMeasurable_evalOp (M : BorelControlModel S C) (μ : UMKernel S C)
    [IsMarkovKernel μ] {J : S → EReal} (hJ : UniversallyMeasurable J) :
    UniversallyMeasurable (M.evalOp μ J) := by
  sorry

/-- §1.1: for any admissible Markov `μ : UMKernel S C`, `M.bellmanOp J ≤ M.evalOp μ J`. -/
theorem bellmanOp_le_evalOp (M : BorelControlModel S C) (μ : UMKernel S C) [IsMarkovKernel μ]
    (hadm : ∀ x : S, ∀ᵐ u ∂(UMKernel.eval μ x), (x, u) ∈ M.constraint) (J : S → EReal) :
    M.bellmanOp J ≤ M.evalOp μ J := by
  sorry

/-- §1.1: constant-shift equivariance of `M.bellmanOp` for real constants `c` and universally
measurable `J`. -/
theorem bellmanOp_add_const (M : BorelControlModel S C) {J : S → EReal}
    (hJ : UniversallyMeasurable J) (c : ℝ) (x : S) :
    M.bellmanOp (fun y ↦ J y + (c : EReal)) x =
      M.bellmanOp J x + (((M.discount : ℝ) * c : ℝ) : EReal) := by
  sorry

end BorelControlModel

/-! ### §1.2 Universally measurable, semi-Markov, Markov, stationary, and Borel policies -/

section Policies

variable {S : Type u} {C : Type v}
  [TopologicalSpace S] [PolishSpace S] [mS : MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace C] [PolishSpace C] [mC : MeasurableSpace C] [BorelSpace C]

/-- §1.2: history-dependent randomized universally measurable admissible policy
(Bertsekas–Shreve, §8.1 and §9.1). -/
structure UMPolicy (M : BorelControlModel S C) where
  /-- Initial control kernel `μ₀(du₀ | x₀)`. -/
  first : UMKernel S C
  /-- Control kernel `μ_{n+1}(du_{n+1} | x₀, u₀, …, xₙ, uₙ, x_{n+1})`. -/
  next (n : ℕ) : UMKernel ((Π _i : Finset.Iic n, S × C) × S) C
  /-- Every initial control distribution is a probability measure. -/
  isMarkovKernel_first : IsMarkovKernel first
  /-- Every subsequent control distribution is a probability measure. -/
  isMarkovKernel_next : ∀ n, IsMarkovKernel (next n)
  /-- Admissibility at stage `0`. -/
  admissible_first : ∀ x : S, ∀ᵐ u ∂(UMKernel.eval first x), (x, u) ∈ M.constraint
  /-- Admissibility at stage `n + 1`. -/
  admissible_next : ∀ (n : ℕ) (hx : (Π _i : Finset.Iic n, S × C) × S),
    ∀ᵐ u ∂(UMKernel.eval (next n) hx), (hx.2, u) ∈ M.constraint

attribute [instance] UMPolicy.isMarkovKernel_first UMPolicy.isMarkovKernel_next

/-- §1.2: randomized universally measurable semi-Markov policy depending at stage `n + 1` only on
`(x₀, x_{n+1})` (Bertsekas–Shreve, §8.1 and §9.1). -/
structure UMSemiMarkovPolicy (M : BorelControlModel S C) where
  /-- Initial control kernel `μ₀(du₀ | x₀)`. -/
  first : UMKernel S C
  /-- Control kernel `μ_{n+1}(du_{n+1} | x₀, x_{n+1})`. -/
  next (n : ℕ) : UMKernel (S × S) C
  /-- Every initial control distribution is a probability measure. -/
  isMarkovKernel_first : IsMarkovKernel first
  /-- Every subsequent control distribution is a probability measure. -/
  isMarkovKernel_next : ∀ n, IsMarkovKernel (next n)
  /-- Admissibility at stage `0`. -/
  admissible_first : ∀ x : S, ∀ᵐ u ∂(UMKernel.eval first x), (x, u) ∈ M.constraint
  /-- Admissibility at stage `n + 1`. -/
  admissible_next : ∀ (n : ℕ) (p : S × S),
    ∀ᵐ u ∂(UMKernel.eval (next n) p), (p.2, u) ∈ M.constraint

attribute [instance] UMSemiMarkovPolicy.isMarkovKernel_first UMSemiMarkovPolicy.isMarkovKernel_next

/-- §1.2: randomized universally measurable Markov policy depending at stage `n` only on `xₙ`
(Bertsekas–Shreve, §8.1 and §9.1). -/
structure UMMarkovPolicy (M : BorelControlModel S C) where
  /-- Control kernel `μₙ(duₙ | xₙ)` at stage `n`. -/
  step (n : ℕ) : UMKernel S C
  /-- Every control distribution is a probability measure. -/
  isMarkovKernel_step : ∀ n, IsMarkovKernel (step n)
  /-- Admissibility at every stage `n`. -/
  admissible_step : ∀ (n : ℕ) (x : S), ∀ᵐ u ∂(UMKernel.eval (step n) x), (x, u) ∈ M.constraint

attribute [instance] UMMarkovPolicy.isMarkovKernel_step

/-- §1.2: randomized universally measurable stationary policy `μ(du | x)` (Bertsekas–Shreve,
§9.1). -/
structure UMStationaryPolicy (M : BorelControlModel S C) where
  /-- Time-invariant control kernel `μ(du | x)`. -/
  rule : UMKernel S C
  /-- Every control distribution is a probability measure. -/
  isMarkovKernel_rule : IsMarkovKernel rule
  /-- Admissibility at every state `x`. -/
  admissible_rule : ∀ x : S, ∀ᵐ u ∂(UMKernel.eval rule x), (x, u) ∈ M.constraint

attribute [instance] UMStationaryPolicy.isMarkovKernel_rule

/-- §1.2: predicate that a universally measurable policy `π` is Borel measurable at every stage. -/
def UMPolicy.IsBorel {M : BorelControlModel S C} (π : UMPolicy M) : Prop :=
  @Measurable S (Measure C) mS _ (UMKernel.eval π.first) ∧
    ∀ n : ℕ, @Measurable ((Π _i : Finset.Iic n, S × C) × S) (Measure C) _ _
      (UMKernel.eval (π.next n))

/-- §1.2: embedding of a semi-Markov policy into `UMPolicy M`. -/
def UMSemiMarkovPolicy.toUMPolicy {M : BorelControlModel S C}
    (π : UMSemiMarkovPolicy M) : UMPolicy M where
  first := π.first
  next n :=
    let proj : ((Π _i : Finset.Iic n, S × C) × S) → S × S :=
      fun hx ↦ ((hx.1 ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩).1, hx.2)
    have hproj : @Measurable ((Π _i : Finset.Iic n, S × C) × S) (S × S)
        (universallyMeasurableSpace inferInstance) (universallyMeasurableSpace inferInstance)
        proj :=
      universallyMeasurable_iff_measurable_universallyMeasurableSpace.mp
        (((measurable_fst.comp ((measurable_pi_apply _).comp measurable_fst)).prodMk
          measurable_snd).mono (le_universallyMeasurableSpace _) le_rfl)
    @Kernel.mk ((Π _i : Finset.Iic n, S × C) × S) C
      (universallyMeasurableSpace inferInstance) mC
      (fun hx ↦ UMKernel.eval (π.next n) (proj hx))
      ((π.next n).measurable.comp hproj)
  isMarkovKernel_first := π.isMarkovKernel_first
  isMarkovKernel_next n :=
    ⟨fun _ ↦ @IsMarkovKernel.isProbabilityMeasure _ _
      (universallyMeasurableSpace inferInstance) mC (π.next n) (π.isMarkovKernel_next n) _⟩
  admissible_first := π.admissible_first
  admissible_next n _ := π.admissible_next n _

/-- §1.2: embedding of a Markov policy into `UMSemiMarkovPolicy M`. -/
def UMMarkovPolicy.toUMSemiMarkovPolicy {M : BorelControlModel S C}
    (π : UMMarkovPolicy M) : UMSemiMarkovPolicy M where
  first := π.step 0
  next n :=
    have hsnd : @Measurable (S × S) S
        (universallyMeasurableSpace inferInstance) (universallyMeasurableSpace mS) Prod.snd :=
      universallyMeasurable_iff_measurable_universallyMeasurableSpace.mp
        (measurable_snd.mono (le_universallyMeasurableSpace _) le_rfl)
    @Kernel.mk (S × S) C (universallyMeasurableSpace inferInstance) mC
      (fun p ↦ UMKernel.eval (π.step (n + 1)) p.2)
      ((π.step (n + 1)).measurable.comp hsnd)
  isMarkovKernel_first := π.isMarkovKernel_step 0
  isMarkovKernel_next n :=
    ⟨fun p ↦ @IsMarkovKernel.isProbabilityMeasure _ _
      (universallyMeasurableSpace mS) mC (π.step (n + 1)) (π.isMarkovKernel_step (n + 1)) p.2⟩
  admissible_first := π.admissible_step 0
  admissible_next n p := π.admissible_step (n + 1) p.2

/-- §1.2: embedding of a Markov policy into `UMPolicy M`. -/
def UMMarkovPolicy.toUMPolicy {M : BorelControlModel S C}
    (π : UMMarkovPolicy M) : UMPolicy M :=
  π.toUMSemiMarkovPolicy.toUMPolicy

/-- §1.2: one-step time shift of a Markov policy. -/
def UMMarkovPolicy.shift {M : BorelControlModel S C}
    (π : UMMarkovPolicy M) : UMMarkovPolicy M where
  step n := π.step (n + 1)
  isMarkovKernel_step n := π.isMarkovKernel_step (n + 1)
  admissible_step n := π.admissible_step (n + 1)

/-- §1.2: embedding of a stationary policy into `UMMarkovPolicy M`. -/
def UMStationaryPolicy.toUMMarkovPolicy {M : BorelControlModel S C}
    (μ : UMStationaryPolicy M) : UMMarkovPolicy M where
  step _ := μ.rule
  isMarkovKernel_step _ := μ.isMarkovKernel_rule
  admissible_step _ := μ.admissible_rule

/-- §1.2: embedding of a stationary policy into `UMPolicy M`. -/
def UMStationaryPolicy.toUMPolicy {M : BorelControlModel S C}
    (μ : UMStationaryPolicy M) : UMPolicy M :=
  μ.toUMMarkovPolicy.toUMPolicy

/-- §1.2: deterministic universally measurable stationary policy induced by a feasible selector
`f : S → C`. -/
def UMStationaryPolicy.ofDet (M : BorelControlModel S C) (f : S → C)
    (hf : UniversallyMeasurable f) (hfeas : ∀ x : S, (x, f x) ∈ M.constraint) :
    UMStationaryPolicy M where
  rule := @Kernel.deterministic S C (universallyMeasurableSpace mS) mC f hf
  isMarkovKernel_rule :=
    @Kernel.isMarkovKernel_deterministic S C (universallyMeasurableSpace mS) mC f hf
  admissible_rule x := by
    change Measure.dirac (f x) {u : C | (x, u) ∉ M.constraint} = 0
    refine measure_mono_null (t := ({f x} : Set C)ᶜ) (fun u hu hEq ↦ hu (hEq ▸ hfeas x)) ?_
    rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]
    simp

/-- §1.2: deterministic universally measurable Markov policy induced by feasible selectors
`f : ℕ → S → C`. -/
def UMMarkovPolicy.ofDet (M : BorelControlModel S C) (f : ℕ → S → C)
    (hf : ∀ n, UniversallyMeasurable (f n)) (hfeas : ∀ n (x : S), (x, f n x) ∈ M.constraint) :
    UMMarkovPolicy M where
  step n := @Kernel.deterministic S C (universallyMeasurableSpace mS) mC (f n) (hf n)
  isMarkovKernel_step n :=
    @Kernel.isMarkovKernel_deterministic S C (universallyMeasurableSpace mS) mC (f n) (hf n)
  admissible_step n x := by
    change Measure.dirac (f n x) {u : C | (x, u) ∉ M.constraint} = 0
    refine measure_mono_null (t := ({f n x} : Set C)ᶜ) (fun u hu hEq ↦ hu (hEq ▸ hfeas n x)) ?_
    rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]
    simp

/-- §1.2: deterministic universally measurable semi-Markov policy induced by feasible selectors
`f₀ : S → C` and `f : ℕ → S × S → C`. -/
def UMSemiMarkovPolicy.ofDet (M : BorelControlModel S C)
    (f₀ : S → C) (hf₀ : UniversallyMeasurable f₀) (hfeas₀ : ∀ x : S, (x, f₀ x) ∈ M.constraint)
    (f : ℕ → S × S → C) (hf : ∀ n, UniversallyMeasurable (f n))
    (hfeas : ∀ n (p : S × S), (p.2, f n p) ∈ M.constraint) :
    UMSemiMarkovPolicy M where
  first := @Kernel.deterministic S C (universallyMeasurableSpace mS) mC f₀ hf₀
  next n := @Kernel.deterministic (S × S) C (universallyMeasurableSpace inferInstance) mC (f n) (hf n)
  isMarkovKernel_first :=
    @Kernel.isMarkovKernel_deterministic S C (universallyMeasurableSpace mS) mC f₀ hf₀
  isMarkovKernel_next n :=
    @Kernel.isMarkovKernel_deterministic (S × S) C (universallyMeasurableSpace inferInstance) mC
      (f n) (hf n)
  admissible_first x := by
    change Measure.dirac (f₀ x) {u : C | (x, u) ∉ M.constraint} = 0
    refine measure_mono_null (t := ({f₀ x} : Set C)ᶜ) (fun u hu hEq ↦ hu (hEq ▸ hfeas₀ x)) ?_
    rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]
    simp
  admissible_next n p := by
    change Measure.dirac (f n p) {u : C | (p.2, u) ∉ M.constraint} = 0
    refine measure_mono_null (t := ({f n p} : Set C)ᶜ) (fun u hu hEq ↦ hu (hEq ▸ hfeas n p)) ?_
    rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]
    simp

/-- §1.2: continuation policy obtained by conditioning `π : UMPolicy M` on initial state-control
pair `(x₀, u₀)`. -/
def UMPolicy.shift {M : BorelControlModel S C} (π : UMPolicy M) (xu : S × C) : UMPolicy M where
  first :=
    let embed₀ : S → (Π _i : Finset.Iic 0, S × C) × S := fun x₁ ↦ (fun _ ↦ xu, x₁)
    have hembed₀ : @Measurable S ((Π _i : Finset.Iic 0, S × C) × S)
        (universallyMeasurableSpace mS) (universallyMeasurableSpace inferInstance) embed₀ :=
      universallyMeasurable_iff_measurable_universallyMeasurableSpace.mp
        ((measurable_const.prodMk measurable_id).mono (le_universallyMeasurableSpace _) le_rfl)
    @Kernel.mk S C (universallyMeasurableSpace mS) mC
      (fun x₁ ↦ UMKernel.eval (π.next 0) (embed₀ x₁))
      ((π.next 0).measurable.comp hembed₀)
  next n :=
    let consHist : ((Π _i : Finset.Iic n, S × C) × S) →
        ((Π _i : Finset.Iic (n + 1), S × C) × S) := fun hx ↦
      (fun i ↦ match h : i.1 with
        | 0 => xu
        | k + 1 => hx.1 ⟨k, Finset.mem_Iic.mpr (Nat.le_of_succ_le_succ (h ▸ Finset.mem_Iic.mp i.2))⟩,
        hx.2)
    have hcons : @Measurable ((Π _i : Finset.Iic n, S × C) × S)
        ((Π _i : Finset.Iic (n + 1), S × C) × S)
        (universallyMeasurableSpace inferInstance) (universallyMeasurableSpace inferInstance)
        consHist := by
      refine universallyMeasurable_iff_measurable_universallyMeasurableSpace.mp ?_
      refine Measurable.mono ?_ (le_universallyMeasurableSpace _) le_rfl
      refine Measurable.prodMk (Measurable.of_eval fun i ↦ ?_) measurable_snd
      rcases i with ⟨i, hi⟩
      cases i with
      | zero => exact measurable_const
      | succ k => exact (measurable_pi_apply _).comp measurable_fst
    @Kernel.mk ((Π _i : Finset.Iic n, S × C) × S) C
      (universallyMeasurableSpace inferInstance) mC
      (fun hx ↦ UMKernel.eval (π.next (n + 1)) (consHist hx))
      ((π.next (n + 1)).measurable.comp hcons)
  isMarkovKernel_first :=
    ⟨fun x₁ ↦ @IsMarkovKernel.isProbabilityMeasure _ _
      (universallyMeasurableSpace inferInstance) mC (π.next 0) (π.isMarkovKernel_next 0)
      (fun _ ↦ xu, x₁)⟩
  isMarkovKernel_next n :=
    ⟨fun hx ↦ @IsMarkovKernel.isProbabilityMeasure _ _
      (universallyMeasurableSpace inferInstance) mC (π.next (n + 1))
      (π.isMarkovKernel_next (n + 1)) _⟩
  admissible_first x₁ := π.admissible_next 0 (fun _ ↦ xu, x₁)
  admissible_next n hx := π.admissible_next (n + 1) _

/-- §1.2: every Borel control model with `[Nonempty C]` admits an `analyticSigmaAlgebra S`-measurable
(hence universally measurable) feasible stationary selector (Bertsekas–Shreve, §8.1). -/
theorem BorelControlModel.exists_det_stationary_policy (M : BorelControlModel S C) [Nonempty C] :
    ∃ f : S → C, @Measurable S C (analyticSigmaAlgebra S) _ f ∧
      ∀ x : S, (x, f x) ∈ M.constraint := by
  sorry

/-- §1.2: a Borel-measurable feasible stationary selector induces a Borel policy. -/
theorem UMStationaryPolicy.isBorel_ofDet (M : BorelControlModel S C) (f : S → C)
    (hf : Measurable f) (hfeas : ∀ x : S, (x, f x) ∈ M.constraint) :
    (UMStationaryPolicy.ofDet M f (hf.mono (le_universallyMeasurableSpace mS) le_rfl) hfeas).toUMPolicy.IsBorel := by
  sorry

/-- §1.2: Borel-measurable feasible Markov selectors induce a Borel policy. -/
theorem UMMarkovPolicy.isBorel_ofDet (M : BorelControlModel S C) (f : ℕ → S → C)
    (hf : ∀ n, Measurable (f n)) (hfeas : ∀ n (x : S), (x, f n x) ∈ M.constraint) :
    (UMMarkovPolicy.ofDet M f
      (fun n ↦ (hf n).mono (le_universallyMeasurableSpace mS) le_rfl) hfeas).toUMPolicy.IsBorel := by
  sorry

end Policies

/-! ### §1.3 Trajectory laws, extended cost functionals, and Borel a.e. realization -/

namespace BorelControlModel

variable {S : Type u} {C : Type v}
  [TopologicalSpace S] [PolishSpace S] [mS : MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace C] [PolishSpace C] [mC : MeasurableSpace C] [BorelSpace C]

/-- §1.3: one-step state-control transition kernel
`UMKernel (Π _i : Finset.Iic n, S × C) (S × C)` formed via `UMKernel.umCompProd`. -/
def stepKernel (M : BorelControlModel S C) (π : UMPolicy M) (n : ℕ) :
    UMKernel (Π _i : Finset.Iic n, S × C) (S × C) :=
  let transHist : Kernel (Π _i : Finset.Iic n, S × C) S :=
    M.trans.comap (fun h ↦ h ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)
  let transUM : UMKernel (Π _i : Finset.Iic n, S × C) S :=
    @Kernel.mk (Π _i : Finset.Iic n, S × C) S (universallyMeasurableSpace inferInstance) mS
      transHist (transHist.measurable.mono (le_universallyMeasurableSpace _) le_rfl)
  haveI : IsMarkovKernel transUM :=
    ⟨fun h ↦ IsMarkovKernel.isProbabilityMeasure (κ := M.trans) (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)⟩
  UMKernel.umCompProd transUM (π.next n)

/-- §1.3: `M.stepKernel π n` is a Markov kernel. -/
instance instIsMarkovKernelStepKernel (M : BorelControlModel S C) (π : UMPolicy M) (n : ℕ) :
    IsMarkovKernel (M.stepKernel π n) := by
  unfold stepKernel
  dsimp only
  let transHist : Kernel (Π _i : Finset.Iic n, S × C) S :=
    M.trans.comap (fun h ↦ h ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)
  let transUM : UMKernel (Π _i : Finset.Iic n, S × C) S :=
    @Kernel.mk (Π _i : Finset.Iic n, S × C) S (universallyMeasurableSpace inferInstance) mS
      transHist (transHist.measurable.mono (le_universallyMeasurableSpace _) le_rfl)
  have : IsMarkovKernel transUM :=
    ⟨fun h ↦ IsMarkovKernel.isProbabilityMeasure (κ := M.trans) (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)⟩
  exact UMKernel.instIsMarkovKernelUmCompProd transUM (π.next n)

/-- §1.3: initial state-control law on `S × C` starting from deterministic state `x₀`. -/
def initPairLaw (M : BorelControlModel S C) (π : UMPolicy M) (x₀ : S) :
    ProbabilityMeasure (S × C) :=
  ⟨(UMKernel.eval π.first x₀).map (Prod.mk x₀),
    ⟨by
      have : IsProbabilityMeasure (UMKernel.eval π.first x₀) :=
        @IsMarkovKernel.isProbabilityMeasure S C (universallyMeasurableSpace mS) mC π.first _ x₀
      rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ]
      exact measure_univ⟩⟩

/-- §1.3: initial state-control law on `S × C` starting from an initial state law `p`. -/
def initPairLawOfDist (M : BorelControlModel S C) (π : UMPolicy M) (p : ProbabilityMeasure S) :
    ProbabilityMeasure (S × C) :=
  let μu : @Measure (S × C) ((universallyMeasurableSpace mS).prod mC) :=
    @Measure.compProd S C (universallyMeasurableSpace mS) mC
      (universalExtension (p : Measure S)) π.first
  have hle : mS.prod mC ≤ (universallyMeasurableSpace mS).prod mC :=
    MeasurableSpace.prod_mono (le_universallyMeasurableSpace mS) le_rfl
  ⟨μu.trim hle, ⟨by
    rw [MeasureTheory.trim_measurableSet_eq hle MeasurableSet.univ]
    exact @measure_univ _ _ μu inferInstance⟩⟩

/-- §1.3: trajectory probability measure on `ℕ → S × C` induced by `π` from `x₀` via
`umTrajMeasure` (Bertsekas–Shreve, §8.1 and §9.1). -/
def trajMeasure (M : BorelControlModel S C) (π : UMPolicy M) (x₀ : S) :
    Measure (ℕ → S × C) :=
  umTrajMeasure (X := fun _ ↦ S × C) (M.initPairLaw π x₀) (M.stepKernel π)

/-- §1.3: `M.trajMeasure π x₀` is a probability measure. -/
instance instIsProbabilityMeasureTrajMeasure (M : BorelControlModel S C) (π : UMPolicy M)
    (x₀ : S) : IsProbabilityMeasure (M.trajMeasure π x₀) :=
  isProbabilityMeasure_umTrajMeasure (X := fun _ ↦ S × C) (M.initPairLaw π x₀) (M.stepKernel π)

/-- §1.3: trajectory probability measure on `ℕ → S × C` induced by `π` from initial law `p`. -/
def trajMeasureInit (M : BorelControlModel S C) (π : UMPolicy M) (p : ProbabilityMeasure S) :
    Measure (ℕ → S × C) :=
  umTrajMeasure (X := fun _ ↦ S × C) (M.initPairLawOfDist π p) (M.stepKernel π)

/-- §1.3: `M.trajMeasureInit π p` is a probability measure. -/
instance instIsProbabilityMeasureTrajMeasureInit (M : BorelControlModel S C) (π : UMPolicy M)
    (p : ProbabilityMeasure S) : IsProbabilityMeasure (M.trajMeasureInit π p) :=
  isProbabilityMeasure_umTrajMeasure (X := fun _ ↦ S × C) (M.initPairLawOfDist π p) (M.stepKernel π)

/-- §1.3: `N`-step discounted path cost with terminal cost `gN` under `erealUpperAdd`. -/
def finitePathCost (M : BorelControlModel S C) : ℕ → (S → EReal) → (ℕ → S × C) → EReal
  | 0, gN, ω => gN (ω 0).1
  | N + 1, gN, ω =>
      erealUpperAdd (M.cost (ω 0))
        (((M.discount : ℝ) : EReal) * M.finitePathCost N gN (fun k ↦ ω (k + 1)))

/-- §1.3: `N`-step expected cost `J_N(π, x₀)` of `π` from `x₀` with terminal cost `gN`
(Bertsekas–Shreve, §8.1). -/
def finiteCost (M : BorelControlModel S C) (N : ℕ) (gN : S → EReal)
    (π : UMPolicy M) (x₀ : S) : EReal :=
  erealIntegral (M.trajMeasure π x₀) (M.finitePathCost N gN)

/-- §1.3: optimal `N`-step cost `J_N^*(x₀) = inf_π J_N(π, x₀)` over all universally measurable
history-dependent policies (Bertsekas–Shreve, §8.1). -/
def optimalFiniteCost (M : BorelControlModel S C) (N : ℕ) (gN : S → EReal) (x₀ : S) : EReal :=
  ⨅ π : UMPolicy M, M.finiteCost N gN π x₀

/-- §1.3: infinite-horizon discounted path cost under `erealUpperAdd` (positive series plus negated
negative series, unifying Models `(P)`, `(N)`, and `(D)`). -/
def infinitePathCost (M : BorelControlModel S C) (ω : ℕ → S × C) : EReal :=
  erealUpperAdd
    ((∑' k : ℕ, ENNReal.ofReal ((M.discount : ℝ) ^ k) * (M.cost (ω k)).toENNReal : ℝ≥0∞) : EReal)
    (-((∑' k : ℕ, ENNReal.ofReal ((M.discount : ℝ) ^ k) * (-M.cost (ω k)).toENNReal : ℝ≥0∞) : EReal))

/-- §1.3: infinite-horizon expected cost `J(π, x₀)` of `π` from `x₀` (Bertsekas–Shreve, §9.1). -/
def infiniteCost (M : BorelControlModel S C) (π : UMPolicy M) (x₀ : S) : EReal :=
  erealIntegral (M.trajMeasure π x₀) M.infinitePathCost

/-- §1.3: optimal infinite-horizon cost `J^*(x₀) = inf_π J(π, x₀)` over all universally measurable
history-dependent policies (Bertsekas–Shreve, §9.1). -/
def optimalInfiniteCost (M : BorelControlModel S C) (x₀ : S) : EReal :=
  ⨅ π : UMPolicy M, M.infiniteCost π x₀

/-- §1.3: Condition `(F⁺)` for horizon `N`: every negative stage and terminal cost part up to
horizon `N` has finite integral under every policy and initial state. -/
def IsFiniteNegPart (M : BorelControlModel S C) (N : ℕ) (gN : S → EReal) : Prop :=
  ∀ k ≤ N, ∀ (π : UMPolicy M) (x₀ : S),
    (∀ j < k, ∫⁻ ω, (-M.cost (ω j)).toENNReal ∂(M.trajMeasure π x₀) < ⊤) ∧
      ∫⁻ ω, (-gN (ω k).1).toENNReal ∂(M.trajMeasure π x₀) < ⊤

/-- §1.3: Condition `(F⁻)` for horizon `N`: every positive stage and terminal cost part up to
horizon `N` has finite integral under every policy and initial state. -/
def IsFinitePosPart (M : BorelControlModel S C) (N : ℕ) (gN : S → EReal) : Prop :=
  ∀ k ≤ N, ∀ (π : UMPolicy M) (x₀ : S),
    (∀ j < k, ∫⁻ ω, (M.cost (ω j)).toENNReal ∂(M.trajMeasure π x₀) < ⊤) ∧
      ∫⁻ ω, (gN (ω k).1).toENNReal ∂(M.trajMeasure π x₀) < ⊤

/-- §1.3: finite-horizon Fubini well-posedness: Condition `(F⁺)` or `(F⁻)`
(Bertsekas–Shreve, §8.1). -/
def IsWellPosedFiniteHorizon (M : BorelControlModel S C) (N : ℕ) (gN : S → EReal) : Prop :=
  M.IsFiniteNegPart N gN ∨ M.IsFinitePosPart N gN

/-- §1.3: universal measurability of `x₀ ↦ M.trajMeasure π x₀` into the Giry σ-algebra on
`ℕ → S × C` (Bertsekas–Shreve, §8.1 and Prop. 7.46). -/
theorem universallyMeasurable_trajMeasure (M : BorelControlModel S C) (π : UMPolicy M) :
    UniversallyMeasurable (M.trajMeasure π) := by
  sorry

/-- §1.3: under `M.trajMeasure π x₀`, almost every path starts at `x₀` and stays inside
`M.constraint` at every time step. -/
theorem ae_state_zero_and_mem_constraint_trajMeasure (M : BorelControlModel S C)
    (π : UMPolicy M) (x₀ : S) :
    ∀ᵐ ω ∂(M.trajMeasure π x₀), (ω 0).1 = x₀ ∧ ∀ k : ℕ, ω k ∈ M.constraint := by
  sorry

/-- §1.3: for any Borel policy `π` (`π.IsBorel`), `M.trajMeasure π x₀` coincides with Mathlib's
Borel `Kernel.trajMeasure`. -/
theorem trajMeasure_eq_kernelTrajMeasure_of_isBorel (M : BorelControlModel S C)
    (π : UMPolicy M) (hπ : π.IsBorel) (x₀ : S) :
    let firstB : Kernel S C := Kernel.mk (UMKernel.eval π.first) hπ.1
    let nextB : (n : ℕ) → Kernel ((Π _i : Finset.Iic n, S × C) × S) C :=
      fun n ↦ Kernel.mk (UMKernel.eval (π.next n)) (hπ.2 n)
    haveI : IsMarkovKernel firstB :=
      ⟨fun x ↦ @IsMarkovKernel.isProbabilityMeasure S C (universallyMeasurableSpace mS) mC
        π.first π.isMarkovKernel_first x⟩
    haveI : ∀ n, IsMarkovKernel (nextB n) :=
      fun n ↦ ⟨fun hx ↦ @IsMarkovKernel.isProbabilityMeasure _ C
        (universallyMeasurableSpace inferInstance) mC (π.next n) (π.isMarkovKernel_next n) hx⟩
    M.trajMeasure π x₀ =
      Kernel.trajMeasure (X := fun _ : ℕ ↦ S × C) ((firstB x₀).map (Prod.mk x₀))
        (fun n ↦ (M.trans.comap (fun h : Π _i : Finset.Iic n, S × C ↦
          h ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)) ⊗ₖ nextB n) := by
  sorry

/-- §1.3: zero-horizon evaluation identity `M.finiteCost 0 gN π x₀ = gN x₀` for universally
measurable `gN`. -/
theorem finiteCost_zero (M : BorelControlModel S C) {gN : S → EReal}
    (hgN : UniversallyMeasurable gN) (π : UMPolicy M) (x₀ : S) :
    M.finiteCost 0 gN π x₀ = gN x₀ := by
  sorry

/-- §1.3: `M.finiteCost N gN π` (for lower semianalytic `gN`) and `M.infiniteCost π` are
universally measurable. -/
theorem universallyMeasurable_finiteCost_and_infiniteCost (M : BorelControlModel S C)
    (N : ℕ) {gN : S → EReal} (hgN : IsLowerSemianalytic gN) (π : UMPolicy M) :
    UniversallyMeasurable (M.finiteCost N gN π) ∧ UniversallyMeasurable (M.infiniteCost π) := by
  sorry

/-- §1.3: one-step shift decomposition of `M.finiteCost (N + 1) gN π x₀` via `π.shift` under
`IsWellPosedFiniteHorizon` (Bertsekas–Shreve, §8.1). -/
theorem finiteCost_succ_eq_shift (M : BorelControlModel S C) (N : ℕ) {gN : S → EReal}
    (hgN : IsLowerSemianalytic gN) (hwp : M.IsWellPosedFiniteHorizon (N + 1) gN)
    (π : UMPolicy M) (x₀ : S) :
    M.finiteCost (N + 1) gN π x₀ =
      erealIntegral (UMKernel.eval π.first x₀) fun u₀ ↦
        erealUpperAdd (M.cost (x₀, u₀))
          (((M.discount : ℝ) : EReal) * erealIntegral (M.trans (x₀, u₀)) fun x₁ ↦
            M.finiteCost N gN (π.shift (x₀, u₀)) x₁) := by
  sorry

/-- §1.3: one-step evaluation recursion for a Markov policy under `IsWellPosedFiniteHorizon`. -/
theorem finiteCost_markov_succ_eq_evalOp (M : BorelControlModel S C) (N : ℕ) {gN : S → EReal}
    (hgN : IsLowerSemianalytic gN) (hwp : M.IsWellPosedFiniteHorizon (N + 1) gN)
    (μ : UMMarkovPolicy M) (x₀ : S) :
    M.finiteCost (N + 1) gN μ.toUMPolicy x₀ =
      M.evalOp (μ.step 0) (M.finiteCost N gN μ.shift.toUMPolicy) x₀ := by
  sorry

/-- §1.3: `N`-step evaluation of a stationary policy equals `(M.evalOp μ.rule)^[N] gN`. -/
theorem finiteCost_stationary_eq_iterate_evalOp (M : BorelControlModel S C) (N : ℕ)
    {gN : S → EReal} (hgN : IsLowerSemianalytic gN) (hwp : M.IsWellPosedFiniteHorizon N gN)
    (μ : UMStationaryPolicy M) :
    M.finiteCost N gN μ.toUMPolicy = (M.evalOp μ.rule)^[N] gN := by
  sorry

/-- §1.3: Borel a.e. policy realization for any initial law `p` and policy `π`, upgrading to a
globally admissible Borel policy whenever `∃ π₀ : UMPolicy M, π₀.IsBorel`
(Bertsekas–Shreve, Prop. 8.1 and §9.1). -/
theorem exists_borel_policy_eq_trajMeasureInit (M : BorelControlModel S C)
    (p : ProbabilityMeasure S) (π : UMPolicy M) :
    (∃ (first' : Kernel S C) (next' : (n : ℕ) → Kernel ((Π _i : Finset.Iic n, S × C) × S) C),
      IsMarkovKernel first' ∧ (∀ n, IsMarkovKernel (next' n)) ∧
      ∀ (h₀ : IsMarkovKernel first') (hn : ∀ n, IsMarkovKernel (next' n)),
        letI := h₀
        letI := hn
        M.trajMeasureInit π p =
          Kernel.trajMeasure (X := fun _ ↦ S × C) ((p : Measure S) ⊗ₘ first')
            (fun n ↦ (M.trans.comap (fun h : Π _i : Finset.Iic n, S × C ↦
                h ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)) ⊗ₖ next' n)) ∧
      ((∃ π₀ : UMPolicy M, π₀.IsBorel) →
        ∃ π' : UMPolicy M, π'.IsBorel ∧ M.trajMeasureInit π' p = M.trajMeasureInit π p) := by
  sorry

end BorelControlModel

end Layer1

/-! ## Layer 2: Finite-horizon Borel dynamic programming and the discrete MDP bridge -/

section Layer2

namespace BorelControlModel

variable {S : Type u} {C : Type v}
  [TopologicalSpace S] [PolishSpace S] [mS : MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace C] [PolishSpace C] [mC : MeasurableSpace C] [BorelSpace C]

/-! ### §2.1 Finite-horizon Bellman recursion and universally measurable policies -/

/-- §2.1: all iterates `(M.bellmanOp)^[k] gN` remain lower semianalytic when `gN` is lower
semianalytic (Bertsekas–Shreve, Prop. 8.2). -/
theorem isLowerSemianalytic_iterate_bellmanOp (M : BorelControlModel S C)
    {gN : S → EReal} (hgN : IsLowerSemianalytic gN) (k : ℕ) :
    IsLowerSemianalytic ((M.bellmanOp)^[k] gN) := by
  sorry

/-- §2.1: finite-horizon DP algorithm: under `IsWellPosedFiniteHorizon`, `J_N^* = T^N gN` is lower
semianalytic and equals the infimum over deterministic Markov policies (Bertsekas–Shreve,
Prop. 8.2). -/
theorem optimalFiniteCost_eq_iterate_bellmanOp (M : BorelControlModel S C) [Nonempty C]
    (N : ℕ) {gN : S → EReal} (hgN : IsLowerSemianalytic gN)
    (hwp : M.IsWellPosedFiniteHorizon N gN) :
    M.optimalFiniteCost N gN = (M.bellmanOp)^[N] gN ∧
      IsLowerSemianalytic (M.optimalFiniteCost N gN) ∧
      ∀ x₀ : S,
        (⨅ (f : ℕ → S → C) (hf : ∀ n, UniversallyMeasurable (f n))
            (hfeas : ∀ n (x : S), (x, f n x) ∈ M.constraint),
          M.finiteCost N gN (UMMarkovPolicy.ofDet M f hf hfeas).toUMPolicy x₀) =
        M.optimalFiniteCost N gN x₀ := by
  sorry

/-- §2.1: existence of a randomized universally measurable Markov `ε`-optimal policy everywhere
under `IsWellPosedFiniteHorizon`, attaining `⊥` wherever `J_N^* = ⊥`
(Bertsekas–Shreve, Prop. 8.3). -/
theorem exists_eps_optimal_markov_finiteHorizon (M : BorelControlModel S C) [Nonempty C]
    (N : ℕ) {gN : S → EReal} (hgN : IsLowerSemianalytic gN)
    (hwp : M.IsWellPosedFiniteHorizon N gN) {ε : ℝ} (hε : 0 < ε) :
    ∃ π : UMMarkovPolicy M, ∀ x : S,
      M.finiteCost N gN π.toUMPolicy x ≤ M.optimalFiniteCost N gN x + (ε : EReal) := by
  sorry

/-- §2.1: existence of an `analyticSigmaAlgebra S`-measurable deterministic Markov `ε`-optimal
policy everywhere when every finite-horizon value avoids `⊥` (Bertsekas–Shreve, Prop. 8.3). -/
theorem exists_eps_optimal_det_markov_finiteHorizon (M : BorelControlModel S C) [Nonempty C]
    (N : ℕ) {gN : S → EReal} (hgN : IsLowerSemianalytic gN)
    (hwp : M.IsWellPosedFiniteHorizon N gN)
    (hbot : ∀ k ≤ N, ∀ x : S, (M.bellmanOp)^[k] gN x ≠ ⊥) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : ℕ → S → C) (hf : ∀ n, @Measurable S C (analyticSigmaAlgebra S) _ (f n))
      (hfeas : ∀ n (x : S), (x, f n x) ∈ M.constraint),
      ∀ x : S, M.finiteCost N gN
        (UMMarkovPolicy.ofDet M f
          (fun n ↦ (hf n).mono (analyticSigmaAlgebra_le_universallyMeasurableSpace S) le_rfl)
          hfeas).toUMPolicy x ≤
        M.optimalFiniteCost N gN x + (ε : EReal) := by
  sorry

/-- §2.1: existence of a deterministic universally measurable Markov `p`-`ε`-optimal policy for any
initial state law `p` (Bertsekas–Shreve, Prop. 8.3). -/
theorem exists_p_eps_optimal_det_markov_finiteHorizon (M : BorelControlModel S C) [Nonempty C]
    (N : ℕ) {gN : S → EReal} (hgN : IsLowerSemianalytic gN)
    (hwp : M.IsWellPosedFiniteHorizon N gN)
    (p : ProbabilityMeasure S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : ℕ → S → C) (hf : ∀ n, UniversallyMeasurable (f n))
      (hfeas : ∀ n (x : S), (x, f n x) ∈ M.constraint),
      let Jp := erealIntegral (p : Measure S) (M.optimalFiniteCost N gN)
      let Jπp := erealIntegral (p : Measure S)
        (M.finiteCost N gN (UMMarkovPolicy.ofDet M f hf hfeas).toUMPolicy)
      (Jp ≠ ⊥ → Jπp ≤ Jp + (ε : EReal)) ∧ (Jp = ⊥ → Jπp ≤ (-(1 / ε) : EReal)) := by
  sorry

/-- §2.1: uniform existence of a deterministic universally measurable semi-Markov `ε`-optimal
policy with Borel fallback `b` on `{J_N^* = ⊥}` (Bertsekas–Shreve, Prop. 8.4). -/
theorem exists_eps_optimal_det_semiMarkov_finiteHorizon (M : BorelControlModel S C) [Nonempty C]
    (N : ℕ) {gN : S → EReal} (hgN : IsLowerSemianalytic gN)
    (hwp : M.IsWellPosedFiniteHorizon N gN)
    {ε : ℝ} (hε : 0 < ε) {b : S → ℝ} (hb : Measurable b) :
    ∃ (f₀ : S → C) (hf₀ : UniversallyMeasurable f₀) (hfeas₀ : ∀ x : S, (x, f₀ x) ∈ M.constraint)
      (f : ℕ → S × S → C) (hf : ∀ n, UniversallyMeasurable (f n))
      (hfeas : ∀ n (p : S × S), (p.2, f n p) ∈ M.constraint),
      ∀ x : S,
        let Jπ := M.finiteCost N gN (UMSemiMarkovPolicy.ofDet M f₀ hf₀ hfeas₀ f hf hfeas).toUMPolicy x
        (M.optimalFiniteCost N gN x ≠ ⊥ → Jπ ≤ M.optimalFiniteCost N gN x + (ε : EReal)) ∧
          (M.optimalFiniteCost N gN x = ⊥ → Jπ ≤ (b x : EReal)) := by
  sorry

/-- §2.1: exact deterministic universally measurable Markov optimal policy under everywhere
attainment of every stage Bellman infimum (Bertsekas–Shreve, Prop. 8.3 and Cor. 8.3.1). -/
theorem exists_optimal_det_markov_finiteHorizon_of_attainment (M : BorelControlModel S C)
    [Nonempty C] (N : ℕ) {gN : S → EReal} (hgN : IsLowerSemianalytic gN)
    (hwp : M.IsWellPosedFiniteHorizon N gN)
    (hatt : ∀ k < N, ∀ x : S, x ∈ attainmentSet M.constraint (M.bellmanArg ((M.bellmanOp)^[k] gN))) :
    ∃ (f : ℕ → S → C) (hf : ∀ n, UniversallyMeasurable (f n))
      (hfeas : ∀ n (x : S), (x, f n x) ∈ M.constraint),
      ∀ x : S, M.finiteCost N gN (UMMarkovPolicy.ofDet M f hf hfeas).toUMPolicy x =
        M.optimalFiniteCost N gN x := by
  sorry

/-- §2.1: equivalence across horizons `k ≤ N` between existence of optimal policies and attainment
of the Bellman infimum when `⊥` is avoided (Bertsekas–Shreve, Prop. 8.5). -/
theorem exists_optimal_forall_le_iff_attainment_finiteHorizon (M : BorelControlModel S C)
    [Nonempty C] (N : ℕ) {gN : S → EReal} (hgN : IsLowerSemianalytic gN)
    (hwp : M.IsWellPosedFiniteHorizon N gN)
    (hbot : ∀ k ≤ N, ∀ x : S, (M.bellmanOp)^[k] gN x ≠ ⊥) :
    (∀ k ≤ N, ∃ π : UMPolicy M, ∀ x : S, M.finiteCost k gN π x = M.optimalFiniteCost k gN x) ↔
      ∀ k < N, ∀ x : S, x ∈ attainmentSet M.constraint (M.bellmanArg ((M.bellmanOp)^[k] gN)) := by
  sorry

/-! ### §2.2 Semicontinuous finite-horizon models and exact Borel Markov policies -/

/-- §2.2: weak continuity of the Borel transition kernel `M.trans : S × C → ProbabilityMeasure S`. -/
def IsWeaklyContinuousTrans (M : BorelControlModel S C) : Prop :=
  Continuous (fun p : S × C ↦ M.trans.probabilityMeasure p)

/-- §2.2: inf-compact LSC finite-horizon model: lower semicontinuity of `T^k gN` and exact Borel
deterministic Markov optimal policy (Bertsekas–Shreve, Prop. 8.6;
Feinberg–Kasyanov–Zadoianchuk, Thm. 2.1). -/
theorem exists_borel_optimal_markov_of_infCompact (M : BorelControlModel S C)
    (hcont : M.IsWeaklyContinuousTrans)
    (hlsc_c : LowerSemicontinuous M.cost) (N : ℕ) {gN : S → EReal}
    (hlsc_gN : LowerSemicontinuous gN)
    {c : ℝ} (hc_cost : ∀ p ∈ M.constraint, (c : EReal) ≤ M.cost p)
    (hc_gN : ∀ x : S, (c : EReal) ≤ gN x)
    (hinf : IsInfCompact M.constraint M.cost)
    (hfin : ∀ x : S, ∃ u : C, (x, u) ∈ M.constraint ∧ M.cost (x, u) < ⊤) :
    (∀ k ≤ N, LowerSemicontinuous ((M.bellmanOp)^[k] gN)) ∧
      ∃ (f : ℕ → S → C) (hf : ∀ n, Measurable (f n))
        (hfeas : ∀ n (x : S), (x, f n x) ∈ M.constraint),
        ∀ x : S, M.finiteCost N gN
          (UMMarkovPolicy.ofDet M f (fun n ↦ (hf n).mono (le_universallyMeasurableSpace mS) le_rfl)
            hfeas).toUMPolicy x = M.optimalFiniteCost N gN x := by
  sorry

/-- §2.2: compact control space lower semicontinuous finite-horizon model: lower semicontinuity of
every `T^k gN` and existence of an exact Borel deterministic Markov optimal policy
(Bertsekas–Shreve, Prop. 8.6). -/
theorem exists_borel_optimal_markov_of_compactSpace (M : BorelControlModel S C) [CompactSpace C]
    (hcont : M.IsWeaklyContinuousTrans) (hclosed : IsClosed M.constraint)
    (hlsc_c : LowerSemicontinuous M.cost) (N : ℕ) {gN : S → EReal}
    (hlsc_gN : LowerSemicontinuous gN)
    {c : ℝ} (hc_cost : ∀ p ∈ M.constraint, (c : EReal) ≤ M.cost p)
    (hc_gN : ∀ x : S, (c : EReal) ≤ gN x) :
    (∀ k ≤ N, LowerSemicontinuous ((M.bellmanOp)^[k] gN)) ∧
      ∃ (f : ℕ → S → C) (hf : ∀ n, Measurable (f n))
        (hfeas : ∀ n (x : S), (x, f n x) ∈ M.constraint),
        ∀ x : S, M.finiteCost N gN
          (UMMarkovPolicy.ofDet M f (fun n ↦ (hf n).mono (le_universallyMeasurableSpace mS) le_rfl)
            hfeas).toUMPolicy x = M.optimalFiniteCost N gN x := by
  sorry

/-- §2.2: upper semicontinuous open-domain finite-horizon model: upper semicontinuity of every
`T^k gN` and existence of a Borel randomized Markov `ε`-optimal policy (and deterministic Borel
Markov when `⊥` is avoided; Bertsekas–Shreve, Prop. 8.7). -/
theorem exists_borel_eps_optimal_markov_of_isOpen (M : BorelControlModel S C) [Nonempty C]
    (hcont : M.IsWeaklyContinuousTrans) (hopen : IsOpen M.constraint)
    (husc_c : UpperSemicontinuous M.cost) (N : ℕ) {gN : S → EReal}
    (husc_gN : UpperSemicontinuous gN)
    {c : ℝ} (hc_cost : ∀ p ∈ M.constraint, M.cost p ≤ (c : EReal))
    (hc_gN : ∀ x : S, gN x ≤ (c : EReal)) {ε : ℝ} (hε : 0 < ε) :
    (∀ k ≤ N, UpperSemicontinuous ((M.bellmanOp)^[k] gN)) ∧
      (∃ π : UMMarkovPolicy M, π.toUMPolicy.IsBorel ∧ ∀ x : S,
        M.finiteCost N gN π.toUMPolicy x ≤ M.optimalFiniteCost N gN x + (ε : EReal)) ∧
      ((∀ k ≤ N, ∀ x : S, (M.bellmanOp)^[k] gN x ≠ ⊥) →
        ∃ (f : ℕ → S → C) (hf : ∀ n, Measurable (f n))
          (hfeas : ∀ n (x : S), (x, f n x) ∈ M.constraint),
          ∀ x : S, M.finiteCost N gN
            (UMMarkovPolicy.ofDet M f
              (fun n ↦ (hf n).mono (le_universallyMeasurableSpace mS) le_rfl) hfeas).toUMPolicy x ≤
            M.optimalFiniteCost N gN x + (ε : EReal)) := by
  sorry

end BorelControlModel

/-! ### §2.3 Verification bridge to countable-state finite-action MDPs -/

section MDPBridge

variable {S A : Type u}
  [TopologicalSpace S] [DiscreteTopology S] [Countable S] [Nonempty S]
  [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace A] [DiscreteTopology A] [Fintype A] [Nonempty A]
  [MeasurableSpace A] [BorelSpace A]

/-- §2.3: embedding a countable-state finite-action MDP `(trans, reward, γ)` (negating rewards to
costs) into `BorelControlModel S A`. -/
def BorelControlModel.ofDiscreteMDP (trans : S → A → PMF S) (reward : S → A → ℝ) (γ : ℝ≥0) :
    BorelControlModel S A where
  constraint := Set.univ
  analyticSet_constraint := MeasurableSet.univ.analyticSet
  nonempty_section _ := ⟨Classical.arbitrary A, trivial⟩
  trans := Kernel.ofPMF fun sa : S × A ↦ trans sa.1 sa.2
  isMarkovKernel_trans := inferInstance
  cost p := (-reward p.1 p.2 : EReal)
  isLowerSemianalytic_cost := Measurable.isLowerSemianalytic (measurable_of_countable _)
  discount := γ

/-- §2.3: lifting Borel history-dependent kernels `(first, next)` (`TauCeti.HistoryPolicy`) to a
`UMPolicy` for `BorelControlModel.ofDiscreteMDP trans reward γ`. -/
def UMPolicy.ofBorelHistory (trans : S → A → PMF S) (reward : S → A → ℝ) (γ : ℝ≥0)
    (first : Kernel S A) [IsMarkovKernel first]
    (next : (n : ℕ) → Kernel ((Π _i : Finset.Iic n, S × A) × S) A) [∀ n, IsMarkovKernel (next n)] :
    UMPolicy (BorelControlModel.ofDiscreteMDP trans reward γ) where
  first := @Kernel.mk S A (universallyMeasurableSpace inferInstance) inferInstance
    first (first.measurable.mono (le_universallyMeasurableSpace _) le_rfl)
  next n := @Kernel.mk ((Π _i : Finset.Iic n, S × A) × S) A
    (universallyMeasurableSpace inferInstance) inferInstance
    (next n) ((next n).measurable.mono (le_universallyMeasurableSpace _) le_rfl)
  isMarkovKernel_first := ⟨fun s ↦ IsMarkovKernel.isProbabilityMeasure (κ := first) s⟩
  isMarkovKernel_next n := ⟨fun hx ↦ IsMarkovKernel.isProbabilityMeasure (κ := next n) hx⟩
  admissible_first _ := ae_of_all _ fun _ ↦ trivial
  admissible_next _ _ := ae_of_all _ fun _ ↦ trivial

/-- §2.3: trajectory-law agreement between `BorelControlModel.ofDiscreteMDP` and
`TauCeti.HistoryPolicy.trajLaw`. -/
theorem BorelControlModel.trajMeasure_ofDiscreteMDP_eq_trajLaw
    (trans : S → A → PMF S) (reward : S → A → ℝ) (γ : ℝ≥0)
    (first : Kernel S A) [IsMarkovKernel first]
    (next : (n : ℕ) → Kernel ((Π _i : Finset.Iic n, S × A) × S) A) [∀ n, IsMarkovKernel (next n)]
    (s : S) :
    (BorelControlModel.ofDiscreteMDP trans reward γ).trajMeasure
        (UMPolicy.ofBorelHistory trans reward γ first next) s =
      Kernel.trajMeasure (X := fun _ ↦ S × A) (Measure.dirac s ⊗ₘ first)
        (fun n ↦ ((Kernel.ofPMF fun sa : S × A ↦ trans sa.1 sa.2).comap
          (fun h : Π _i : Finset.Iic n, S × A ↦ h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
          (measurable_pi_apply _)) ⊗ₖ next n) := by
  sorry

/-- §2.3: finite-horizon cost agreement between `BorelControlModel.ofDiscreteMDP` and negated
`TauCeti.MDP.finiteReturn` under bounded rewards and terminal values. -/
theorem BorelControlModel.finiteCost_ofDiscreteMDP_eq_neg_finiteReturn
    (trans : S → A → PMF S) (reward : S → A → ℝ) {R : ℝ} (hR : ∀ s a, |reward s a| ≤ R)
    (γ : ℝ≥0) (N : ℕ) {g : S → ℝ} {C : ℝ} (hg : ∀ s, |g s| ≤ C)
    (first : Kernel S A) [IsMarkovKernel first]
    (next : (n : ℕ) → Kernel ((Π _i : Finset.Iic n, S × A) × S) A) [∀ n, IsMarkovKernel (next n)]
    (s : S) :
    let μ := Kernel.trajMeasure (X := fun _ ↦ S × A) (Measure.dirac s ⊗ₘ first)
      (fun n ↦ ((Kernel.ofPMF fun sa : S × A ↦ trans sa.1 sa.2).comap
        (fun h : Π _i : Finset.Iic n, S × A ↦ h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
        (measurable_pi_apply _)) ⊗ₖ next n)
    (BorelControlModel.ofDiscreteMDP trans reward γ).finiteCost N (fun x ↦ (-g x : EReal))
        (UMPolicy.ofBorelHistory trans reward γ first next) s =
      (-(∫ ω, (∑ n ∈ range N, (γ : ℝ) ^ n * reward (ω n).1 (ω n).2 + (γ : ℝ) ^ N * g (ω N).1)
        ∂μ) : EReal) := by
  sorry

/-- §2.3: finite-horizon optimal value agreement between `BorelControlModel.ofDiscreteMDP` and
negated iterates of the finite-action maximizing Bellman operator (`TauCeti.MDP.bellman`). -/
theorem BorelControlModel.optimalFiniteCost_ofDiscreteMDP_eq_neg_iterate_maxBellman
    (trans : S → A → PMF S) (reward : S → A → ℝ) {R : ℝ} (hR : ∀ s a, |reward s a| ≤ R)
    (γ : ℝ≥0) (N : ℕ) (g : lp (fun _ : S ↦ ℝ) ∞) (s : S) :
    let Tmax : (S → ℝ) → (S → ℝ) := fun v s' ↦
      ⨆ a : A, reward s' a + (γ : ℝ) * ∫ t, v t ∂(trans s' a).toMeasure
    (BorelControlModel.ofDiscreteMDP trans reward γ).optimalFiniteCost N
        (fun x ↦ (-(g x : ℝ) : EReal)) s =
      (-(Tmax^[N] (fun x ↦ g x) s) : EReal) := by
  sorry

end MDPBridge

end Layer2

/-! ## Layer 3: Infinite-horizon Borel models — Positive `(P)`, Negative `(N)`, and Discounted
`(D)` -/

section Layer3

namespace BorelControlModel

variable {S : Type u} {C : Type v}
  [TopologicalSpace S] [PolishSpace S] [mS : MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace C] [PolishSpace C] [mC : MeasurableSpace C] [BorelSpace C]

/-! ### §3.1 Strategic measures, the positive model `(P)`, and the Bellman optimality equation -/

/-- §3.1: Assumption `(P)` (positive cost model): `g(x, u) ≥ 0` on `Γ`, arbitrary `α ≥ 0`
(Bertsekas–Shreve, §9.1). -/
def IsPositiveModel (M : BorelControlModel S C) : Prop :=
  ∀ p ∈ M.constraint, 0 ≤ M.cost p

/-- §3.1: strategic trajectory-law locus `{(x₀, P) | ∃ π, P = M.trajMeasure π x₀}` in
`S × ProbabilityMeasure (ℕ → S × C)` (Bertsekas–Shreve, §§9.2–9.3). -/
def strategicMeasures (M : BorelControlModel S C) :
    Set (S × ProbabilityMeasure (ℕ → S × C)) :=
  {p | ∃ π : UMPolicy M, (p.2 : Measure (ℕ → S × C)) = M.trajMeasure π p.1}

/-- §3.1: analyticity of `M.strategicMeasures` in `S × ProbabilityMeasure (ℕ → S × C)`
(Bertsekas–Shreve, §§9.2–9.3). -/
theorem analyticSet_strategicMeasures (M : BorelControlModel S C) [Nonempty C] :
    AnalyticSet M.strategicMeasures := by
  sorry

/-- §3.1: in Model `(P)`, `M.infiniteCost π x₀` equals `⨆ N, M.finiteCost N 0 π x₀`
(Bertsekas–Shreve, §9.1). -/
theorem infiniteCost_eq_iSup_finiteCost_of_pos (M : BorelControlModel S C)
    (hP : M.IsPositiveModel) (π : UMPolicy M) (x₀ : S) :
    M.infiniteCost π x₀ = ⨆ N : ℕ, M.finiteCost N 0 π x₀ := by
  sorry

/-- §3.1: stationary policy evaluation equation and least nonnegative fixed-point property in
Model `(P)` (Bertsekas–Shreve, §9.4). -/
theorem infiniteCost_stationary_eq_evalOp_of_pos (M : BorelControlModel S C)
    (hP : M.IsPositiveModel) (μ : UMStationaryPolicy M) :
    M.infiniteCost μ.toUMPolicy = M.evalOp μ.rule (M.infiniteCost μ.toUMPolicy) ∧
      M.infiniteCost μ.toUMPolicy = (fun x ↦ ⨆ k : ℕ, (M.evalOp μ.rule)^[k] 0 x) ∧
      ∀ J : S → EReal, UniversallyMeasurable J → (∀ x, 0 ≤ J x) →
        M.evalOp μ.rule J ≤ J → M.infiniteCost μ.toUMPolicy ≤ J := by
  sorry

/-- §3.1: lower semianalyticity of `M.optimalInfiniteCost`, Bellman optimality equation
`T(J^*) = J^*`, and deterministic Markov sufficiency in Model `(P)`
(Bertsekas–Shreve, Props. 9.1 and 9.8). -/
theorem isLowerSemianalytic_and_bellmanOp_optimalInfiniteCost_of_pos (M : BorelControlModel S C)
    [Nonempty C] (hP : M.IsPositiveModel) :
    IsLowerSemianalytic M.optimalInfiniteCost ∧
      M.bellmanOp M.optimalInfiniteCost = M.optimalInfiniteCost ∧
      ∀ x₀ : S,
        (⨅ (f : ℕ → S → C) (hf : ∀ n, UniversallyMeasurable (f n))
            (hfeas : ∀ n (x : S), (x, f n x) ∈ M.constraint),
          M.infiniteCost (UMMarkovPolicy.ofDet M f hf hfeas).toUMPolicy x₀) =
        M.optimalInfiniteCost x₀ := by
  sorry

/-- §3.1: least-fixed-point characterization in Model `(P)`: `J^*` lies below every nonnegative
lower semianalytic supersolution `T(J) ≤ J` (Bertsekas–Shreve, Prop. 9.10). -/
theorem optimalInfiniteCost_le_of_bellmanOp_le_of_pos (M : BorelControlModel S C) [Nonempty C]
    (hP : M.IsPositiveModel) {J : S → EReal} (hJ : IsLowerSemianalytic J)
    (hnonneg : ∀ x : S, 0 ≤ J x) (hsub : M.bellmanOp J ≤ J) :
    M.optimalInfiniteCost ≤ J := by
  sorry

/-- §3.1: stationary optimality characterization in Model `(P)`: `μ` is optimal iff
`T_μ(J^*) = J^*` (Bertsekas–Shreve, Prop. 9.12). -/
theorem isOptimal_stationary_iff_evalOp_eq_of_pos (M : BorelControlModel S C) [Nonempty C]
    (hP : M.IsPositiveModel) (μ : UMStationaryPolicy M) :
    M.infiniteCost μ.toUMPolicy = M.optimalInfiniteCost ↔
      M.evalOp μ.rule M.optimalInfiniteCost = M.optimalInfiniteCost := by
  sorry

/-- §3.1: in Model `(P)`, existence of any optimal policy is equivalent to existence of a
deterministic universally measurable stationary optimal policy (Bertsekas–Shreve, Cor. 9.12.1). -/
theorem exists_optimal_iff_exists_det_stationary_optimal_of_pos (M : BorelControlModel S C)
    [Nonempty C] (hP : M.IsPositiveModel) :
    (∃ π : UMPolicy M, M.infiniteCost π = M.optimalInfiniteCost) ↔
      ∃ (f : S → C) (hf : UniversallyMeasurable f) (hfeas : ∀ x : S, (x, f x) ∈ M.constraint),
        M.infiniteCost (UMStationaryPolicy.ofDet M f hf hfeas).toUMPolicy =
          M.optimalInfiniteCost := by
  sorry

/-! ### §3.2 The negative model `(N)`, unconditional value iteration, and stationary optimality -/

/-- §3.2: Assumption `(N)` (negative cost model): `g(x, u) ≤ 0` on `Γ`, arbitrary `α ≥ 0`
(Bertsekas–Shreve, §9.1). -/
def IsNegativeModel (M : BorelControlModel S C) : Prop :=
  ∀ p ∈ M.constraint, M.cost p ≤ 0

/-- §3.2: in Model `(N)`, `M.infiniteCost π x₀` equals `⨅ N, M.finiteCost N 0 π x₀`
(Bertsekas–Shreve, §9.1). -/
theorem infiniteCost_eq_iInf_finiteCost_of_neg (M : BorelControlModel S C)
    (hN : M.IsNegativeModel) (π : UMPolicy M) (x₀ : S) :
    M.infiniteCost π x₀ = ⨅ N : ℕ, M.finiteCost N 0 π x₀ := by
  sorry

/-- §3.2: stationary policy evaluation equation and greatest nonpositive fixed-point property in
Model `(N)` (Bertsekas–Shreve, §9.4). -/
theorem infiniteCost_stationary_eq_evalOp_of_neg (M : BorelControlModel S C)
    (hN : M.IsNegativeModel) (μ : UMStationaryPolicy M) :
    M.infiniteCost μ.toUMPolicy = M.evalOp μ.rule (M.infiniteCost μ.toUMPolicy) ∧
      M.infiniteCost μ.toUMPolicy = (fun x ↦ ⨅ k : ℕ, (M.evalOp μ.rule)^[k] 0 x) ∧
      ∀ J : S → EReal, UniversallyMeasurable J → (∀ x, J x ≤ 0) →
        J ≤ M.evalOp μ.rule J → J ≤ M.infiniteCost μ.toUMPolicy := by
  sorry

/-- §3.2: unconditional convergence of value iteration `T^k(0) ↓ J^*` in Model `(N)`
(Bertsekas–Shreve, Prop. 9.14). -/
theorem iInf_iterate_bellmanOp_eq_optimalInfiniteCost_of_neg (M : BorelControlModel S C)
    [Nonempty C] (hN : M.IsNegativeModel) :
    (fun x : S ↦ ⨅ k : ℕ, (M.bellmanOp)^[k] 0 x) = M.optimalInfiniteCost := by
  sorry

/-- §3.2: lower semianalyticity of `M.optimalInfiniteCost`, Bellman optimality equation
`T(J^*) = J^*`, and deterministic Markov sufficiency in Model `(N)`
(Bertsekas–Shreve, Props. 9.1 and 9.8). -/
theorem isLowerSemianalytic_and_bellmanOp_optimalInfiniteCost_of_neg (M : BorelControlModel S C)
    [Nonempty C] (hN : M.IsNegativeModel) :
    IsLowerSemianalytic M.optimalInfiniteCost ∧
      M.bellmanOp M.optimalInfiniteCost = M.optimalInfiniteCost ∧
      ∀ x₀ : S,
        (⨅ (f : ℕ → S → C) (hf : ∀ n, UniversallyMeasurable (f n))
            (hfeas : ∀ n (x : S), (x, f n x) ∈ M.constraint),
          M.infiniteCost (UMMarkovPolicy.ofDet M f hf hfeas).toUMPolicy x₀) =
        M.optimalInfiniteCost x₀ := by
  sorry

/-- §3.2: greatest-fixed-point characterization in Model `(N)`: `J^*` lies above every nonpositive
universally measurable subsolution `J ≤ T(J)` (Bertsekas–Shreve, Prop. 9.11). -/
theorem le_optimalInfiniteCost_of_le_bellmanOp_of_neg (M : BorelControlModel S C) [Nonempty C]
    (hN : M.IsNegativeModel) {J : S → EReal} (hJ : UniversallyMeasurable J)
    (hnonpos : ∀ x : S, J x ≤ 0) (hsup : J ≤ M.bellmanOp J) :
    J ≤ M.optimalInfiniteCost := by
  sorry

/-- §3.2: stationary optimality characterization in Model `(N)`: `μ` is optimal iff
`T(J_μ) = J_μ`, and optimality implies `T_μ(J^*) = J^*` (Bertsekas–Shreve, Prop. 9.13). -/
theorem isOptimal_stationary_iff_bellmanOp_eq_of_neg (M : BorelControlModel S C) [Nonempty C]
    (hN : M.IsNegativeModel) (μ : UMStationaryPolicy M) :
    (M.infiniteCost μ.toUMPolicy = M.optimalInfiniteCost ↔
        M.bellmanOp (M.infiniteCost μ.toUMPolicy) = M.infiniteCost μ.toUMPolicy) ∧
      (M.infiniteCost μ.toUMPolicy = M.optimalInfiniteCost →
        M.evalOp μ.rule M.optimalInfiniteCost = M.optimalInfiniteCost) := by
  sorry

end BorelControlModel

/-! ### §3.3 Discounted Borel models `(D)` — bounded and weighted-norm Banach contractions -/

/-- §3.3: pointwise limits of sequences of lower semianalytic functions on a Polish space remain
lower semianalytic (Bertsekas–Shreve, Lem. 7.30(2)). -/
theorem isLowerSemianalytic_of_tendsto {S : Type u} [TopologicalSpace S] [PolishSpace S]
    {f : ℕ → S → EReal} (hf : ∀ n, IsLowerSemianalytic (f n)) {g : S → EReal}
    (hlim : ∀ x : S, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    IsLowerSemianalytic g := by
  sorry

namespace BorelControlModel

variable {S : Type u} {C : Type v}
  [TopologicalSpace S] [PolishSpace S] [mS : MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace C] [PolishSpace C] [mC : MeasurableSpace C] [BorelSpace C]

/-- §3.3: bounded discounted Borel model `(D)`: `α < 1` and `|g(x, u)| ≤ B` on `Γ`. -/
def IsDiscountedBoundedModel (M : BorelControlModel S C) (B : ℝ) : Prop :=
  M.discount < 1 ∧ 0 ≤ B ∧
    ∀ p ∈ M.constraint, ((-B : ℝ) : EReal) ≤ M.cost p ∧ M.cost p ≤ (B : EReal)

/-- §3.3: weighted-norm discounted Borel model `(D)`: Borel weight `w ≥ 1`, `|g(x, u)| ≤ B · w(x)`
and `∫ w dt ≤ β · w(x)` on `Γ` with `α · β < 1` (Wessels, 1977;
Hernández-Lerma–Lasserre, §8.3). -/
def IsWeightedDiscountedModel (M : BorelControlModel S C) (w : S → ℝ) (β : ℝ≥0) (B : ℝ) : Prop :=
  Measurable w ∧ (∀ x : S, 1 ≤ w x) ∧ 0 ≤ B ∧ M.discount * β < 1 ∧
    (∀ p ∈ M.constraint, ((-(B * w p.1) : ℝ) : EReal) ≤ M.cost p ∧
      M.cost p ≤ ((B * w p.1 : ℝ) : EReal)) ∧
    ∀ p ∈ M.constraint,
      ∫⁻ x', ENNReal.ofReal (w x') ∂(M.trans p) ≤ ENNReal.ofReal ((β : ℝ) * w p.1)

/-- §3.3: every bounded discounted model is a weighted discounted model with `w ≡ 1` and `β = 1`. -/
theorem isWeightedDiscountedModel_of_discountedBounded (M : BorelControlModel S C)
    {B : ℝ} (hD : M.IsDiscountedBoundedModel B) :
    M.IsWeightedDiscountedModel (fun _ ↦ 1) 1 B := by
  sorry

/-- §3.3: Banach subspace of `w`-bounded lower semianalytic functions, represented by their
rescaled quotients `f = J / w ∈ lp (fun _ : S ↦ ℝ) ∞`. -/
abbrev WeightedLowerSemianalytic (S : Type u) [TopologicalSpace S] (w : S → ℝ) : Type u :=
  {f : lp (fun _ : S ↦ ℝ) ∞ // IsLowerSemianalytic (fun x ↦ ((f x * w x : ℝ) : EReal))}

/-- §3.3: for Borel `w ≥ 1`, `WeightedLowerSemianalytic S w` is closed in `lp (fun _ : S ↦ ℝ) ∞`. -/
theorem isClosed_weightedLowerSemianalytic {w : S → ℝ} (hw_meas : Measurable w)
    (hw_ge : ∀ x : S, 1 ≤ w x) :
    IsClosed {f : lp (fun _ : S ↦ ℝ) ∞ | IsLowerSemianalytic (fun x ↦ ((f x * w x : ℝ) : EReal))} := by
  sorry

/-- §3.3: completeness of `WeightedLowerSemianalytic S w` for Borel `w ≥ 1`. -/
theorem completeSpace_weightedLowerSemianalytic {w : S → ℝ} (hw_meas : Measurable w)
    (hw_ge : ∀ x : S, 1 ≤ w x) :
    CompleteSpace (WeightedLowerSemianalytic S w) :=
  (isClosed_weightedLowerSemianalytic hw_meas hw_ge).completeSpace_coe

/-- §3.3: under `IsWeightedDiscountedModel M w β B`, the rescaled Bellman image of any
`f : WeightedLowerSemianalytic S w` lies in `lp (fun _ : S ↦ ℝ) ∞`. -/
theorem memℓp_infty_weightedBellmanOp (M : BorelControlModel S C) {w : S → ℝ} {β : ℝ≥0} {B : ℝ}
    (hD : M.IsWeightedDiscountedModel w β B) (f : WeightedLowerSemianalytic S w) :
    Memℓp (fun x ↦ (M.bellmanOp (fun y ↦ ((f.1 y * w y : ℝ) : EReal)) x).toReal / w x) ∞ := by
  sorry

/-- §3.3: under `IsWeightedDiscountedModel M w β B`, the rescaled Bellman image preserves
`IsLowerSemianalytic`. -/
theorem isLowerSemianalytic_weightedBellmanOp (M : BorelControlModel S C) {w : S → ℝ} {β : ℝ≥0}
    {B : ℝ} (hD : M.IsWeightedDiscountedModel w β B) (f : WeightedLowerSemianalytic S w) :
    IsLowerSemianalytic (fun x ↦
      ((((M.bellmanOp (fun y ↦ ((f.1 y * w y : ℝ) : EReal)) x).toReal / w x) * w x : ℝ) : EReal)) := by
  sorry

/-- §3.3: weighted-norm Bellman operator acting on `WeightedLowerSemianalytic S w`. -/
def weightedBellmanOp (M : BorelControlModel S C) {w : S → ℝ} {β : ℝ≥0} {B : ℝ}
    (hD : M.IsWeightedDiscountedModel w β B) :
    WeightedLowerSemianalytic S w → WeightedLowerSemianalytic S w :=
  fun f ↦
    ⟨⟨fun x ↦ (M.bellmanOp (fun y ↦ ((f.1 y * w y : ℝ) : EReal)) x).toReal / w x,
        M.memℓp_infty_weightedBellmanOp hD f⟩,
      M.isLowerSemianalytic_weightedBellmanOp hD f⟩

/-- §3.3: `M.weightedBellmanOp hD` is an `(M.discount * β)`-contraction on
`WeightedLowerSemianalytic S w` (Wessels, 1977; Hernández-Lerma–Lasserre, §8.3). -/
theorem contractingWith_weightedBellmanOp (M : BorelControlModel S C) {w : S → ℝ} {β : ℝ≥0}
    {B : ℝ} (hD : M.IsWeightedDiscountedModel w β B) :
    ContractingWith (M.discount * β) (M.weightedBellmanOp hD) := by
  sorry

/-- §3.3: unique fixed point, lower semianalyticity, deterministic Markov sufficiency, and
geometric value iteration convergence in weighted-norm Model `(D)`. -/
theorem optimalInfiniteCost_unique_fixedPoint_of_weightedDiscounted (M : BorelControlModel S C)
    [Nonempty C] {w : S → ℝ} {β : ℝ≥0} {B : ℝ} (hD : M.IsWeightedDiscountedModel w β B) :
    IsLowerSemianalytic M.optimalInfiniteCost ∧
      M.bellmanOp M.optimalInfiniteCost = M.optimalInfiniteCost ∧
      (∀ x₀ : S,
        (⨅ (f : ℕ → S → C) (hf : ∀ n, UniversallyMeasurable (f n))
            (hfeas : ∀ n (x : S), (x, f n x) ∈ M.constraint),
          M.infiniteCost (UMMarkovPolicy.ofDet M f hf hfeas).toUMPolicy x₀) =
        M.optimalInfiniteCost x₀) ∧
      (∀ x : S, ((-(B / (1 - (M.discount * β : ℝ)) * w x) : ℝ) : EReal) ≤ M.optimalInfiniteCost x ∧
        M.optimalInfiniteCost x ≤ ((B / (1 - (M.discount * β : ℝ)) * w x : ℝ) : EReal)) ∧
      (∀ J : S → EReal, UniversallyMeasurable J →
        (∃ K : ℝ, ∀ x : S, ((-(K * w x) : ℝ) : EReal) ≤ J x ∧ J x ≤ ((K * w x : ℝ) : EReal)) →
        M.bellmanOp J = J → J = M.optimalInfiniteCost) ∧
      ∀ (f₀ : WeightedLowerSemianalytic S w) (k : ℕ) (x : S),
        |((M.bellmanOp)^[k] (fun y ↦ ((f₀.1 y * w y : ℝ) : EReal)) x).toReal -
          (M.optimalInfiniteCost x).toReal| ≤
          ((M.discount * β : ℝ≥0) : ℝ) ^ k *
            (⨆ y : S, |f₀.1 y * w y - (M.optimalInfiniteCost y).toReal| / w y) * w x := by
  sorry

/-- §3.3: bounded discounted specialization (`w ≡ 1`, `β = 1`): unique bounded fixed point,
lower semianalyticity, and geometric value iteration convergence (Bertsekas–Shreve, Ch. 9). -/
theorem optimalInfiniteCost_unique_fixedPoint_of_discountedBounded (M : BorelControlModel S C)
    [Nonempty C] {B : ℝ} (hD : M.IsDiscountedBoundedModel B) :
    IsLowerSemianalytic M.optimalInfiniteCost ∧
      M.bellmanOp M.optimalInfiniteCost = M.optimalInfiniteCost ∧
      (∀ J : S → EReal, UniversallyMeasurable J →
        (∃ K : ℝ, ∀ x : S, ((-K : ℝ) : EReal) ≤ J x ∧ J x ≤ (K : EReal)) →
        M.bellmanOp J = J → J = M.optimalInfiniteCost) ∧
      ∀ (k : ℕ) (x : S),
        |((M.bellmanOp)^[k] 0 x).toReal - (M.optimalInfiniteCost x).toReal| ≤
          ((M.discount : ℝ) ^ k * (B / (1 - (M.discount : ℝ)))) := by
  sorry

/-- §3.3: three-way stationary optimality equivalence in weighted-norm Model `(D)`:
`J_μ = J^* ↔ T_μ(J^*) = J^* ↔ T(J_μ) = J_μ`. -/
theorem isOptimal_stationary_iff_of_weightedDiscounted (M : BorelControlModel S C) [Nonempty C]
    {w : S → ℝ} {β : ℝ≥0} {B : ℝ} (hD : M.IsWeightedDiscountedModel w β B)
    (μ : UMStationaryPolicy M) :
    (M.infiniteCost μ.toUMPolicy = M.optimalInfiniteCost ↔
        M.evalOp μ.rule M.optimalInfiniteCost = M.optimalInfiniteCost) ∧
      (M.infiniteCost μ.toUMPolicy = M.optimalInfiniteCost ↔
        M.bellmanOp (M.infiniteCost μ.toUMPolicy) = M.infiniteCost μ.toUMPolicy) := by
  sorry

end BorelControlModel

section MDPBridgeInfinite

variable {S A : Type u}
  [TopologicalSpace S] [DiscreteTopology S] [Countable S] [Nonempty S]
  [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace A] [DiscreteTopology A] [Fintype A] [Nonempty A]
  [MeasurableSpace A] [BorelSpace A]

/-- §3.3: infinite-horizon discounted cost agreement between `BorelControlModel.ofDiscreteMDP` and
negated `TauCeti.MDP.expectedReturn` for `γ < 1`. -/
theorem BorelControlModel.infiniteCost_ofDiscreteMDP_eq_neg_expectedReturn
    (trans : S → A → PMF S) (reward : S → A → ℝ) {R : ℝ} (hR : ∀ s a, |reward s a| ≤ R)
    {γ : ℝ≥0} (hγ : γ < 1)
    (first : Kernel S A) [IsMarkovKernel first]
    (next : (n : ℕ) → Kernel ((Π _i : Finset.Iic n, S × A) × S) A) [∀ n, IsMarkovKernel (next n)]
    (s : S) :
    let μ := Kernel.trajMeasure (X := fun _ ↦ S × A) (Measure.dirac s ⊗ₘ first)
      (fun n ↦ ((Kernel.ofPMF fun sa : S × A ↦ trans sa.1 sa.2).comap
        (fun h : Π _i : Finset.Iic n, S × A ↦ h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
        (measurable_pi_apply _)) ⊗ₖ next n)
    (BorelControlModel.ofDiscreteMDP trans reward γ).infiniteCost
        (UMPolicy.ofBorelHistory trans reward γ first next) s =
      (-(∫ ω, ∑' n : ℕ, (γ : ℝ) ^ n * reward (ω n).1 (ω n).2 ∂μ) : EReal) := by
  sorry

/-- §3.3: infinite-horizon optimal value agreement between `BorelControlModel.ofDiscreteMDP` and
negated `TauCeti.MDP.optimalValue` for `γ < 1`. -/
theorem BorelControlModel.optimalInfiniteCost_ofDiscreteMDP_eq_neg_optimalValue
    (trans : S → A → PMF S) (reward : S → A → ℝ) {R : ℝ} (hR : ∀ s a, |reward s a| ≤ R)
    {γ : ℝ≥0} (hγ : γ < 1) (vStar : lp (fun _ : S ↦ ℝ) ∞)
    (hvStar : ∀ s', vStar s' = ⨆ a : A, reward s' a + (γ : ℝ) * ∫ t, vStar t ∂(trans s' a).toMeasure)
    (s : S) :
    (BorelControlModel.ofDiscreteMDP trans reward γ).optimalInfiniteCost s =
      (-(vStar s) : EReal) := by
  sorry

end MDPBridgeInfinite

end Layer3

/-! ## Layer 4: Value iteration convergence in `(P)` and existence of universally measurable and
Borel policies -/

section Layer4

namespace BorelControlModel

variable {S : Type u} {C : Type v}
  [TopologicalSpace S] [PolishSpace S] [mS : MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace C] [PolishSpace C] [mC : MeasurableSpace C] [BorelSpace C]

/-! ### §4.1 Universally measurable `ε`-optimal policies in `(P)`, `(N)`, and `(D)` -/

/-- §4.1: in Model `(P)` (arbitrary `α ≥ 0`), existence of an `analyticSigmaAlgebra S`-measurable
deterministic nonstationary Markov `ε`-optimal policy (Bertsekas–Shreve, Prop. 9.19). -/
theorem exists_eps_optimal_det_markov_of_pos (M : BorelControlModel S C) [Nonempty C]
    (hP : M.IsPositiveModel) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : ℕ → S → C) (hf : ∀ n, @Measurable S C (analyticSigmaAlgebra S) _ (f n))
      (hfeas : ∀ n (x : S), (x, f n x) ∈ M.constraint),
      ∀ x : S, M.infiniteCost
        (UMMarkovPolicy.ofDet M f
          (fun n ↦ (hf n).mono (analyticSigmaAlgebra_le_universallyMeasurableSpace S) le_rfl)
          hfeas).toUMPolicy x ≤
        M.optimalInfiniteCost x + (ε : EReal) := by
  sorry

/-- §4.1: in discounted Model `(P)` (`α < 1`, unbounded nonnegative cost), existence of an
`analyticSigmaAlgebra S`-measurable deterministic stationary `ε`-optimal policy
(Bertsekas–Shreve, Prop. 9.19). -/
theorem exists_eps_optimal_det_stationary_of_pos_lt_one (M : BorelControlModel S C) [Nonempty C]
    (hP : M.IsPositiveModel) (hα : M.discount < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : S → C) (hf : @Measurable S C (analyticSigmaAlgebra S) _ f)
      (hfeas : ∀ x : S, (x, f x) ∈ M.constraint),
      ∀ x : S, M.infiniteCost
        (UMStationaryPolicy.ofDet M f
          (hf.mono (analyticSigmaAlgebra_le_universallyMeasurableSpace S) le_rfl) hfeas).toUMPolicy x ≤
        M.optimalInfiniteCost x + (ε : EReal) := by
  sorry

/-- §4.1: in Model `(N)` (arbitrary `α ≥ 0`), existence of a randomized universally measurable
semi-Markov `ε`-optimal policy everywhere, attaining `⊥` wherever `J^* = ⊥`
(Bertsekas–Shreve, Prop. 9.20). -/
theorem exists_eps_optimal_semiMarkov_of_neg (M : BorelControlModel S C) [Nonempty C]
    (hN : M.IsNegativeModel) {ε : ℝ} (hε : 0 < ε) :
    ∃ π : UMSemiMarkovPolicy M, ∀ x : S,
      M.infiniteCost π.toUMPolicy x ≤ M.optimalInfiniteCost x + (ε : EReal) := by
  sorry

/-- §4.1: in Model `(N)` (arbitrary `α ≥ 0`), uniform existence of a deterministic universally
measurable semi-Markov `ε`-optimal policy with Borel fallback `b` on `{J^* = ⊥}`
(Bertsekas–Shreve, Prop. 9.20). -/
theorem exists_eps_optimal_det_semiMarkov_of_neg (M : BorelControlModel S C) [Nonempty C]
    (hN : M.IsNegativeModel) {ε : ℝ} (hε : 0 < ε) {b : S → ℝ} (hb : Measurable b) :
    ∃ (f₀ : S → C) (hf₀ : UniversallyMeasurable f₀) (hfeas₀ : ∀ x : S, (x, f₀ x) ∈ M.constraint)
      (f : ℕ → S × S → C) (hf : ∀ n, UniversallyMeasurable (f n))
      (hfeas : ∀ n (p : S × S), (p.2, f n p) ∈ M.constraint),
      ∀ x : S,
        let Jπ := M.infiniteCost (UMSemiMarkovPolicy.ofDet M f₀ hf₀ hfeas₀ f hf hfeas).toUMPolicy x
        (M.optimalInfiniteCost x ≠ ⊥ → Jπ ≤ M.optimalInfiniteCost x + (ε : EReal)) ∧
          (M.optimalInfiniteCost x = ⊥ → Jπ ≤ (b x : EReal)) := by
  sorry

/-- §4.1: in Model `(N)`, for any initial state law `p` and `ε > 0`, existence of a deterministic
universally measurable Markov `p`-`ε`-optimal policy (Bertsekas–Shreve, Prop. 9.20). -/
theorem exists_p_eps_optimal_det_markov_of_neg (M : BorelControlModel S C) [Nonempty C]
    (hN : M.IsNegativeModel) (p : ProbabilityMeasure S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : ℕ → S → C) (hf : ∀ n, UniversallyMeasurable (f n))
      (hfeas : ∀ n (x : S), (x, f n x) ∈ M.constraint),
      let Jp := erealIntegral (p : Measure S) M.optimalInfiniteCost
      let Jπp := erealIntegral (p : Measure S)
        (M.infiniteCost (UMMarkovPolicy.ofDet M f hf hfeas).toUMPolicy)
      (Jp ≠ ⊥ → Jπp ≤ Jp + (ε : EReal)) ∧ (Jp = ⊥ → Jπp ≤ (-(1 / ε) : EReal)) := by
  sorry

/-- §4.1: in weighted-norm Model `(D)`, existence of an `analyticSigmaAlgebra S`-measurable
deterministic stationary policy achieving weighted `ε · w(x)`-optimality (and unweighted
`ε`-optimality when `M.discount < 1`). -/
theorem exists_eps_optimal_det_stationary_of_weightedDiscounted (M : BorelControlModel S C)
    [Nonempty C] {w : S → ℝ} {β : ℝ≥0} {B : ℝ} (hD : M.IsWeightedDiscountedModel w β B)
    {ε : ℝ} (hε : 0 < ε) :
    (∃ (f : S → C) (hf : @Measurable S C (analyticSigmaAlgebra S) _ f)
        (hfeas : ∀ x : S, (x, f x) ∈ M.constraint),
        ∀ x : S, M.infiniteCost
          (UMStationaryPolicy.ofDet M f
            (hf.mono (analyticSigmaAlgebra_le_universallyMeasurableSpace S) le_rfl) hfeas).toUMPolicy x ≤
          M.optimalInfiniteCost x + ((ε * w x : ℝ) : EReal)) ∧
      (M.discount < 1 →
        ∃ (f : S → C) (hf : @Measurable S C (analyticSigmaAlgebra S) _ f)
          (hfeas : ∀ x : S, (x, f x) ∈ M.constraint),
          ∀ x : S, M.infiniteCost
            (UMStationaryPolicy.ofDet M f
              (hf.mono (analyticSigmaAlgebra_le_universallyMeasurableSpace S) le_rfl) hfeas).toUMPolicy x ≤
            M.optimalInfiniteCost x + (ε : EReal)) := by
  sorry

/-! ### §4.2 Inf-compact value iteration convergence in `(P)` and exact Borel stationary policies -/

/-- §4.2: finite-horizon sublevel compactness condition in Model `(P)`: eventually all sets
`{u ∈ Γ_x | H(x, u, T^k 0) ≤ c}` are compact (Bertsekas–Shreve, Prop. 9.17). -/
def HasCompactSublevelsPos (M : BorelControlModel S C) : Prop :=
  ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (x : S) (c : ℝ),
    IsCompact {u : C | (x, u) ∈ M.constraint ∧ M.bellmanArg ((M.bellmanOp)^[k] 0) (x, u) ≤ (c : EReal)}

/-- §4.2: under `IsPositiveModel M` and `HasCompactSublevelsPos M`, value iteration converges
`T^k(0) ↑ J^*` and an exact deterministic universally measurable stationary optimal policy exists
(Bertsekas–Shreve, Prop. 9.17). -/
theorem iSup_iterate_bellmanOp_eq_and_exists_stationary_optimal_of_compactSublevels
    (M : BorelControlModel S C) [Nonempty C]
    (hP : M.IsPositiveModel) (hcomp : M.HasCompactSublevelsPos) :
    (fun x : S ↦ ⨆ k : ℕ, (M.bellmanOp)^[k] 0 x) = M.optimalInfiniteCost ∧
      ∃ (f : S → C) (hf : UniversallyMeasurable f) (hfeas : ∀ x : S, (x, f x) ∈ M.constraint),
        M.infiniteCost (UMStationaryPolicy.ofDet M f hf hfeas).toUMPolicy =
          M.optimalInfiniteCost := by
  sorry

/-- §4.2: LSC inf-compact Model `(P)`: `T^k(0) ↑ J^*`, `LowerSemicontinuous J^*`, and an exact
Borel stationary optimal policy under one-stage finite feasibility (Bertsekas–Shreve, Prop. 9.17
and §8.3). -/
theorem exists_borel_stationary_optimal_of_pos_infCompact (M : BorelControlModel S C)
    (hP : M.IsPositiveModel) (hcont : M.IsWeaklyContinuousTrans)
    (hlsc : LowerSemicontinuous M.cost) (hinf : IsInfCompact M.constraint M.cost)
    (hfin : ∀ x : S, ∃ u : C, (x, u) ∈ M.constraint ∧ M.cost (x, u) < ⊤) :
    (fun x : S ↦ ⨆ k : ℕ, (M.bellmanOp)^[k] 0 x) = M.optimalInfiniteCost ∧
      LowerSemicontinuous M.optimalInfiniteCost ∧
      ∃ (f : S → C) (hf : Measurable f) (hfeas : ∀ x : S, (x, f x) ∈ M.constraint),
        M.infiniteCost (UMStationaryPolicy.ofDet M f
          (hf.mono (le_universallyMeasurableSpace mS) le_rfl) hfeas).toUMPolicy =
          M.optimalInfiniteCost := by
  sorry

/-- §4.2: compact control space lower semicontinuous Model `(P)`: value iteration converges
`T^k(0) ↑ J^*`, `J^*` is lower semicontinuous, and an exact Borel deterministic stationary optimal
policy exists (Bertsekas–Shreve, Prop. 9.17). -/
theorem exists_borel_stationary_optimal_of_pos_compactSpace (M : BorelControlModel S C)
    [CompactSpace C] (hP : M.IsPositiveModel) (hcont : M.IsWeaklyContinuousTrans)
    (hclosed : IsClosed M.constraint) (hlsc : LowerSemicontinuous M.cost) :
    (fun x : S ↦ ⨆ k : ℕ, (M.bellmanOp)^[k] 0 x) = M.optimalInfiniteCost ∧
      LowerSemicontinuous M.optimalInfiniteCost ∧
      ∃ (f : S → C) (hf : Measurable f) (hfeas : ∀ x : S, (x, f x) ∈ M.constraint),
        M.infiniteCost (UMStationaryPolicy.ofDet M f
          (hf.mono (le_universallyMeasurableSpace mS) le_rfl) hfeas).toUMPolicy =
          M.optimalInfiniteCost := by
  sorry

/-- §4.2: lower semicontinuous inf-compact bounded Model `(D)`: `J^*` is lower semicontinuous and
an exact Borel deterministic stationary optimal policy exists. -/
theorem exists_borel_stationary_optimal_of_discountedBounded_infCompact (M : BorelControlModel S C)
    {B : ℝ} (hD : M.IsDiscountedBoundedModel B) (hcont : M.IsWeaklyContinuousTrans)
    (hlsc : LowerSemicontinuous M.cost) (hinf : IsInfCompact M.constraint M.cost) :
    LowerSemicontinuous M.optimalInfiniteCost ∧
      ∃ (f : S → C) (hf : Measurable f) (hfeas : ∀ x : S, (x, f x) ∈ M.constraint),
        M.infiniteCost (UMStationaryPolicy.ofDet M f
          (hf.mono (le_universallyMeasurableSpace mS) le_rfl) hfeas).toUMPolicy =
          M.optimalInfiniteCost := by
  sorry

/-- §4.2: upper semicontinuous open-domain bounded Model `(D)`: `J^*` is upper semicontinuous and
for every `ε > 0` a Borel deterministic stationary `ε`-optimal policy exists. -/
theorem exists_borel_eps_optimal_stationary_of_discountedBounded_isOpen (M : BorelControlModel S C)
    [Nonempty C] {B : ℝ} (hD : M.IsDiscountedBoundedModel B) (hcont : M.IsWeaklyContinuousTrans)
    (hopen : IsOpen M.constraint) (husc : UpperSemicontinuous M.cost)
    {ε : ℝ} (hε : 0 < ε) :
    UpperSemicontinuous M.optimalInfiniteCost ∧
      ∃ (f : S → C) (hf : Measurable f) (hfeas : ∀ x : S, (x, f x) ∈ M.constraint),
        ∀ x : S, M.infiniteCost (UMStationaryPolicy.ofDet M f
          (hf.mono (le_universallyMeasurableSpace mS) le_rfl) hfeas).toUMPolicy x ≤
          M.optimalInfiniteCost x + (ε : EReal) := by
  sorry

/-- §4.2: failure of value iteration in Model `(P)` without compactness: there exists a Model `(P)`
on `S = ℕ`, `C = ℕ` with `α = 1` where `⨆ k, T^k(0)(x₀) = 0 < 1 = J^*(x₀)`
(Strauch, 1966; Bertsekas–Shreve, §9.5). -/
theorem exists_positiveModel_valueIterLimit_lt_optimalInfiniteCost :
    ∃ (M : BorelControlModel ℕ ℕ) (x₀ : ℕ),
      M.IsPositiveModel ∧ M.discount = 1 ∧
      (⨆ k : ℕ, (M.bellmanOp)^[k] 0 x₀) = 0 ∧
      M.optimalInfiniteCost x₀ = 1 := by
  sorry

end BorelControlModel

end Layer4

/-! ## Layer 5: Measurability pathologies — Blackwell's counterexample -/

section Layer5

/-! ### §5.1 Non-Borel analytic projections and Blackwell's counterexample -/

/-- §5.1: basic clopen prefix cylinder `{x : ℕ → ℕ | ∀ i < s.length, x i = s[i]}` in Baire space. -/
def baireCylinder (s : List ℕ) : Set (ℕ → ℕ) :=
  {x : ℕ → ℕ | ∀ i : Fin s.length, x i.1 = s.get i}

/-- §5.1: Suslin's diagonal closed subset of `(ℕ → ℕ) × (ℕ → ℕ)` whose first projection is analytic
and not Borel measurable (Suslin, 1917; Kechris, Thm. 14.2; Bertsekas–Shreve, Prop. 7.37). -/
def suslinClosedSet : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
  {p : (ℕ → ℕ) × (ℕ → ℕ) |
    ∀ n : ℕ, p.1 n = 1 →
      ¬ (p.1 ∈ baireCylinder (Denumerable.ofNat (List ℕ × List ℕ) n).1 ∧
         p.2 ∈ baireCylinder (Denumerable.ofNat (List ℕ × List ℕ) n).2)}

/-- §5.1: first projection `Prod.fst '' suslinClosedSet`, an explicit analytic non-Borel subset of
Baire space `ℕ → ℕ`. -/
def suslinAnalyticSet : Set (ℕ → ℕ) :=
  Prod.fst '' suslinClosedSet

/-- §5.1: `suslinClosedSet` is closed in `(ℕ → ℕ) × (ℕ → ℕ)`. -/
theorem isClosed_suslinClosedSet : IsClosed suslinClosedSet := by
  have hcyl : ∀ s : List ℕ, IsOpen (baireCylinder s) := fun s ↦ by
    have heq : baireCylinder s =
        ⋂ i : Fin s.length, ((fun x : ℕ → ℕ ↦ x i.1) ⁻¹' {s.get i}) := by
      ext x; simp [baireCylinder]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      IsOpen.preimage (continuous_apply i.1) (isOpen_discrete _)
  rw [← isOpen_compl_iff]
  have hcompl : suslinClosedSetᶜ = ⋃ n : ℕ,
      (((fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ p.1 n) ⁻¹' {1}) ∩
        (Prod.fst ⁻¹' baireCylinder (Denumerable.ofNat (List ℕ × List ℕ) n).1)) ∩
        (Prod.snd ⁻¹' baireCylinder (Denumerable.ofNat (List ℕ × List ℕ) n).2) := by
    ext ⟨x, y⟩
    simp only [suslinClosedSet, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff]
    change (¬ ∀ n : ℕ, x n = 1 →
        ¬ (x ∈ baireCylinder (Denumerable.ofNat (List ℕ × List ℕ) n).1 ∧
           y ∈ baireCylinder (Denumerable.ofNat (List ℕ × List ℕ) n).2)) ↔ _
    exact ⟨fun h ↦ by
        by_contra hc
        exact h fun n h1 ⟨h2, h3⟩ ↦ hc ⟨n, ⟨h1, h2⟩, h3⟩,
      fun ⟨n, ⟨h1, h2⟩, h3⟩ h ↦ h n h1 ⟨h2, h3⟩⟩
  rw [hcompl]
  refine isOpen_iUnion fun n ↦
    ((IsOpen.preimage ((continuous_apply n).comp continuous_fst) (isOpen_discrete _)).inter
      ((hcyl _).preimage continuous_fst)).inter ((hcyl _).preimage continuous_snd)

/-- §5.1: `suslinAnalyticSet` is analytic and not Borel measurable in `ℕ → ℕ`
(Suslin, 1917; Kechris, Thm. 14.2; Bertsekas–Shreve, Prop. 7.37). -/
theorem analyticSet_and_not_measurableSet_suslinAnalyticSet :
    AnalyticSet suslinAnalyticSet ∧ ¬ MeasurableSet suslinAnalyticSet := by
  sorry

/-- §5.1: Borel control model on `S, C` with `constraint = univ`, deterministic identity transition
`(x, u) ↦ δ_x`, discount `α : ℝ≥0`, and `{0, 1}` Borel indicator cost `1_{Bᶜ}`
(Blackwell, 1965, Example 2; Bertsekas–Shreve, §7.6 and §9.1). -/
def indicatorIdentityModel {S : Type u} {C : Type v}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [TopologicalSpace C] [PolishSpace C] [MeasurableSpace C] [BorelSpace C] [Nonempty C]
    (B : Set (S × C)) (hB : MeasurableSet B) (α : ℝ≥0) :
    BorelControlModel S C where
  constraint := Set.univ
  analyticSet_constraint := MeasurableSet.univ.analyticSet
  nonempty_section _ := ⟨Classical.arbitrary C, trivial⟩
  trans := Kernel.deterministic Prod.fst measurable_fst
  isMarkovKernel_trans := inferInstance
  cost p := @ite EReal (p ∈ B) (Classical.propDecidable _) 0 1
  isLowerSemianalytic_cost :=
    (Measurable.ite hB measurable_const measurable_const).isLowerSemianalytic
  discount := α

/-- §5.1: Blackwell's counterexample model on Baire space `ℕ → ℕ` with closed zero-cost set
`suslinClosedSet`, deterministic identity transitions, and discount `α : ℝ≥0`
(Blackwell, 1965, Example 2; Bertsekas–Shreve, §7.6 and §9.1). -/
def blackwellModel (α : ℝ≥0) : BorelControlModel (ℕ → ℕ) (ℕ → ℕ) :=
  indicatorIdentityModel suslinClosedSet isClosed_suslinClosedSet.measurableSet α

/-- §5.1: parametric Blackwell pathology for Borel `B ⊆ S × C` with non-Borel projection and
`α < 1`: non-Borel `J_1^*` and `J^*`, `analyticSigmaAlgebra`-measurable optimal stationary policy,
no Borel `ε`-optimal policy for `ε < (1 - α)⁻¹` (Blackwell, 1965). -/
theorem indicatorIdentityModel_pathology {S : Type u} {C : Type v}
    [TopologicalSpace S] [PolishSpace S] [mS : MeasurableSpace S] [BorelSpace S]
    [TopologicalSpace C] [PolishSpace C] [MeasurableSpace C] [BorelSpace C] [Nonempty C]
    {B : Set (S × C)} (hB : MeasurableSet B) (hnot : ¬ MeasurableSet (Prod.fst '' B))
    {α : ℝ≥0} (hα : α < 1) :
    let M := indicatorIdentityModel B hB α
    M.IsPositiveModel ∧ M.IsDiscountedBoundedModel 1 ∧
      M.IsWeaklyContinuousTrans ∧ Measurable M.cost ∧
      (IsClosed B → LowerSemicontinuous M.cost) ∧
      IsLowerSemianalytic M.optimalInfiniteCost ∧
      ¬ Measurable (M.optimalFiniteCost 1 0) ∧
      ¬ Measurable M.optimalInfiniteCost ∧
      (∀ {ε : ℝ}, 0 < ε → ε < (1 - (α : ℝ))⁻¹ →
        ¬ ∃ π : UMPolicy M, π.IsBorel ∧
          ∀ x : S, M.infiniteCost π x ≤ M.optimalInfiniteCost x + (ε : EReal)) ∧
      ∃ (f : S → C) (hf : @Measurable S C (analyticSigmaAlgebra S) _ f)
        (hfeas : ∀ x : S, (x, f x) ∈ M.constraint),
        M.infiniteCost
          (UMStationaryPolicy.ofDet M f
            (hf.mono (analyticSigmaAlgebra_le_universallyMeasurableSpace S) le_rfl) hfeas).toUMPolicy =
          M.optimalInfiniteCost := by
  sorry

/-- §5.1: unconditional Blackwell pathology on Baire space `ℕ → ℕ` for every `0 ≤ α < 1`
(Blackwell, 1965, Example 2; Bertsekas–Shreve, §§7.6 and 9.1). -/
theorem blackwellModel_pathology {α : ℝ≥0} (hα : α < 1) :
    let M := blackwellModel α
    M.IsPositiveModel ∧ M.IsDiscountedBoundedModel 1 ∧
      LowerSemicontinuous M.cost ∧ M.IsWeaklyContinuousTrans ∧
      IsLowerSemianalytic M.optimalInfiniteCost ∧
      ¬ Measurable (M.optimalFiniteCost 1 0) ∧
      ¬ Measurable M.optimalInfiniteCost ∧
      (∀ {ε : ℝ}, 0 < ε → ε < (1 - (α : ℝ))⁻¹ →
        ¬ ∃ π : UMPolicy M, π.IsBorel ∧
          ∀ x : ℕ → ℕ, M.infiniteCost π x ≤ M.optimalInfiniteCost x + (ε : EReal)) ∧
      ∃ (f : (ℕ → ℕ) → (ℕ → ℕ)) (hf : @Measurable (ℕ → ℕ) (ℕ → ℕ) (analyticSigmaAlgebra (ℕ → ℕ)) _ f)
        (hfeas : ∀ x : ℕ → ℕ, (x, f x) ∈ M.constraint),
        M.infiniteCost
          (UMStationaryPolicy.ofDet M f
            (hf.mono (analyticSigmaAlgebra_le_universallyMeasurableSpace (ℕ → ℕ)) le_rfl) hfeas).toUMPolicy =
          M.optimalInfiniteCost := by
  sorry

/-- §5.1: constant-value uniformization equivalence (Blackwell, 1965, Example 2): when
`Prod.fst '' B = univ`, `α < 1`, and `0 < ε < 1`, deterministic Borel `ε`-optimal Markov policies
exist iff `B` has a Borel uniformizer. -/
theorem indicatorIdentityModel_exists_borelMarkovPolicy_iff_uniformization
    {S : Type u} {C : Type v}
    [TopologicalSpace S] [PolishSpace S] [mS : MeasurableSpace S] [BorelSpace S]
    [TopologicalSpace C] [PolishSpace C] [MeasurableSpace C] [BorelSpace C] [Nonempty C]
    {B : Set (S × C)} (hB : MeasurableSet B) (hproj : Prod.fst '' B = Set.univ)
    {α : ℝ≥0} (hα : α < 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let M := indicatorIdentityModel B hB α
    M.optimalInfiniteCost = 0 ∧
      (∃ (f : S → C) (hf : @Measurable S C (analyticSigmaAlgebra S) _ f)
          (hfeas : ∀ x : S, (x, f x) ∈ M.constraint),
        M.infiniteCost
          (UMStationaryPolicy.ofDet M f
            (hf.mono (analyticSigmaAlgebra_le_universallyMeasurableSpace S) le_rfl) hfeas).toUMPolicy = 0) ∧
      ((∃ (f : ℕ → S → C) (hf : ∀ n, Measurable (f n))
            (hfeas : ∀ n (x : S), (x, f n x) ∈ M.constraint),
          ∀ x : S, M.infiniteCost
            (UMMarkovPolicy.ofDet M f
              (fun n ↦ (hf n).mono (le_universallyMeasurableSpace mS) le_rfl) hfeas).toUMPolicy x ≤
            (ε : EReal)) ↔
        ∃ f : S → C, Measurable f ∧ ∀ x : S, (x, f x) ∈ B) := by
  sorry

end Layer5

end TauCetiRoadmap.BorelDynamicProgramming
