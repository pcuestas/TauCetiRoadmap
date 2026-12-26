/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib
public import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
public import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
public import TauCeti.MeasureTheory.Constructions.Polish.Analytic
public import TauCeti.MeasureTheory.Constructions.Polish.Capacitability
public import TauCeti.MeasureTheory.Constructions.Polish.Graph
public import TauCeti.MeasureTheory.MeasurableSpace.Analytic
public import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
public import TauCeti.MeasureTheory.MeasurableSpace.Projection
public import TauCeti.MeasureTheory.MeasurableSpace.Selection
public import TauCeti.MeasureTheory.MeasurableSpace.Uniformization
public import TauCeti.Probability.Kernel.Disintegration.SigmaFinite
public import TauCeti.Probability.Kernel.IonescuTulcea.Traj
public import TauCeti.Probability.Kernel.ProbabilityMeasure

/-!
# Polish probability measures, universal measurability, and semianalytic selection: target signatures

**This file is not the roadmap and is not an exhaustive checklist.** The definitive specification is
`README.md`. These declarations give Lean 4 target signatures against the pinned Mathlib and
Tau Ceti libraries for the definitions, instances, and headline theorems of Layers 1–5; discharging
the statements here finishes neither a layer nor the roadmap.

Consumed Mathlib and Tau Ceti declarations are listed in `README.md` under Exact supplier contracts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Finset Function Preorder Topology TopologicalSpace MeasurableSpace MeasureTheory
  ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal MeasureTheory ProbabilityTheory Topology
  unitInterval

universe u v w

namespace TauCetiRoadmap.PolishProbabilityMeasuresAndSemianalyticSelection

/-! ## Layer 1: Polish and standard Borel spaces of probability measures, measure-valued
disintegration, and integration functionals -/

section Layer1

/-! ### §1.1 Completeness of the Lévy–Prokhorov metric and Polish and standard Borel structure of
`ProbabilityMeasure` -/

/-- §1.1: pushing forward probability measures along a topological embedding between separable
metrizable Borel spaces is a weak topological embedding (Bertsekas–Shreve, Lem. 7.21, p. 129;
Kechris, Thm. 17.20, p. 110). -/
theorem isEmbedding_probabilityMeasure_map {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hf : IsEmbedding f) :
    IsEmbedding (fun P : ProbabilityMeasure X ↦ P.map f) := by
  sorry

/-- §1.1: for a `Gδ` subset `s` of a metrizable Borel space `Y`, the set of probability measures
concentrated on `s` is `Gδ` in `ProbabilityMeasure Y` (Bertsekas–Shreve, Prop. 7.23, p. 131;
Kechris, Thm. 17.23, p. 111). -/
theorem isGδ_setOf_probabilityMeasure_apply_eq_one_of_isGδ {Y : Type u}
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {s : Set Y} (hs : IsGδ s) :
    IsGδ {P : ProbabilityMeasure Y | (P : Measure Y) s = 1} := by
  sorry

/-- §1.1: a topological embedding `e : X → Y` between Polish Borel spaces induces a weak embedding
`ProbabilityMeasure X → ProbabilityMeasure Y` whose range is the `Gδ` set of laws concentrated on
`Set.range e` (Bertsekas–Shreve, Props. 7.20 and 7.23, pp. 127–131; Kechris, Thm. 17.23, p. 111). -/
theorem isEmbedding_and_isGδ_range_map_probabilityMeasure {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {e : X → Y} (he : IsEmbedding e) :
    IsEmbedding (fun P : ProbabilityMeasure X ↦ P.map e) ∧
      Set.range (fun P : ProbabilityMeasure X ↦ P.map e) =
        {Q : ProbabilityMeasure Y | (Q : Measure Y) (Set.range e) = 1} ∧
      IsGδ (Set.range (fun P : ProbabilityMeasure X ↦ P.map e)) := by
  sorry

/-- §1.1: on a complete separable metric Borel space `X`, the Lévy–Prokhorov metric on
`ProbabilityMeasure X` is complete (Bertsekas–Shreve, Prop. 7.20, p. 127; Billingsley, Thm. 6.8,
p. 73). -/
theorem completeSpace_levyProkhorov_probabilityMeasure (X : Type u)
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] :
    CompleteSpace (LevyProkhorov (ProbabilityMeasure X)) := by
  sorry

/-- §1.1: `CompleteSpace` instance for `LevyProkhorov (ProbabilityMeasure X)`. -/
instance instCompleteSpaceLevyProkhorovProbabilityMeasure {X : Type u}
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] :
    CompleteSpace (LevyProkhorov (ProbabilityMeasure X)) :=
  completeSpace_levyProkhorov_probabilityMeasure X

/-- §1.1: on a complete separable metric Borel space `X`, the Lévy–Prokhorov metric on
`FiniteMeasure X` is complete. -/
theorem completeSpace_levyProkhorov_finiteMeasure (X : Type u)
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] :
    CompleteSpace (LevyProkhorov (FiniteMeasure X)) := by
  sorry

/-- §1.1: `CompleteSpace` instance for `LevyProkhorov (FiniteMeasure X)`. -/
instance instCompleteSpaceLevyProkhorovFiniteMeasure {X : Type u}
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] :
    CompleteSpace (LevyProkhorov (FiniteMeasure X)) :=
  completeSpace_levyProkhorov_finiteMeasure X

/-- §1.1: for any Polish Borel space `X`, the weak topology on `ProbabilityMeasure X` is completely
metrizable (Bertsekas–Shreve, Prop. 7.23, p. 131). -/
theorem isCompletelyMetrizableSpace_probabilityMeasure (X : Type u)
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] :
    IsCompletelyMetrizableSpace (ProbabilityMeasure X) := by
  sorry

/-- §1.1: for any Polish Borel space `X`, `ProbabilityMeasure X` with the weak topology is Polish
(Bertsekas–Shreve, Prop. 7.23, p. 131; Kechris, Thm. 17.23, p. 111). -/
theorem polishSpace_probabilityMeasure (X : Type u)
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] :
    PolishSpace (ProbabilityMeasure X) := by
  sorry

/-- §1.1: `PolishSpace` instance for `ProbabilityMeasure X`. -/
instance instPolishSpaceProbabilityMeasure {X : Type u}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] :
    PolishSpace (ProbabilityMeasure X) :=
  polishSpace_probabilityMeasure X

/-- §1.1: for any standard Borel space `X`, `ProbabilityMeasure X` with its Giry σ-algebra is a
standard Borel space (Cohn, §8.4). -/
theorem standardBorelSpace_probabilityMeasure (X : Type u)
    [MeasurableSpace X] [StandardBorelSpace X] :
    StandardBorelSpace (ProbabilityMeasure X) := by
  sorry

/-- §1.1: `StandardBorelSpace` instance for `ProbabilityMeasure X`. -/
instance instStandardBorelSpaceProbabilityMeasure {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] :
    StandardBorelSpace (ProbabilityMeasure X) :=
  standardBorelSpace_probabilityMeasure X

/-- §1.1: `ProbabilityMeasure.convexComb` is jointly continuous in the weight `t ∈ [0, 1]` and the
two probability measures for the weak topology. -/
theorem continuous_convexComb (X : Type u)
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] :
    Continuous (fun p : I × ProbabilityMeasure X × ProbabilityMeasure X ↦
      ProbabilityMeasure.convexComb
        (a := ENNReal.ofReal (p.1 : ℝ)) (b := ENNReal.ofReal (1 - (p.1 : ℝ)))
        (by
          rw [← ENNReal.ofReal_add p.1.2.1 (sub_nonneg.mpr p.1.2.2), add_sub_cancel,
            ENNReal.ofReal_one])
        p.2.1 p.2.2) := by
  sorry

/-- §1.1: the barycenter (Giry monad multiplication) sending a law on `ProbabilityMeasure X` to its
mixture probability measure on `X`. -/
def barycenter {X : Type u} [MeasurableSpace X]
    (M : ProbabilityMeasure (ProbabilityMeasure X)) : ProbabilityMeasure X :=
  ⟨(M : Measure (ProbabilityMeasure X)).bind (fun P : ProbabilityMeasure X ↦ (P : Measure X)),
    isProbabilityMeasure_bind measurable_subtypeVal.aemeasurable (ae_of_all _ fun P ↦ P.prop)⟩

/-- §1.1: on a Polish Borel space `X`, `barycenter` is weakly continuous. -/
theorem continuous_barycenter (X : Type u)
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] :
    Continuous (barycenter (X := X)) := by
  sorry

/-! ### §1.2 Measure-valued Markov kernels and regular conditional probability distributions -/

/-- §1.2: unbundling a measurable `ProbabilityMeasure Ω`-valued map into a Markov kernel. -/
def ofProbabilityMeasure {α : Type u} {Ω : Type v} [MeasurableSpace α] [MeasurableSpace Ω]
    (p : α → ProbabilityMeasure Ω) (hp : Measurable p) : Kernel α Ω where
  toFun a := (p a : Measure Ω)
  measurable' := measurable_subtypeVal.comp hp

/-- §1.2: `ofProbabilityMeasure p hp` is a Markov kernel. -/
instance isMarkovKernel_ofProbabilityMeasure {α : Type u} {Ω : Type v}
    [MeasurableSpace α] [MeasurableSpace Ω]
    (p : α → ProbabilityMeasure Ω) (hp : Measurable p) :
    IsMarkovKernel (ofProbabilityMeasure p hp) :=
  ⟨fun a ↦ (p a).prop⟩

/-- §1.2: pointwise evaluation of `ofProbabilityMeasure`. -/
@[simp]
theorem ofProbabilityMeasure_apply {α : Type u} {Ω : Type v}
    [MeasurableSpace α] [MeasurableSpace Ω]
    (p : α → ProbabilityMeasure Ω) (hp : Measurable p) (a : α) :
    ofProbabilityMeasure p hp a = (p a : Measure Ω) :=
  rfl

/-- §1.2: canonical equivalence between Markov kernels `Kernel α Ω` and measurable maps
`α → ProbabilityMeasure Ω`. -/
def markovKernelEquivMeasurableProbabilityMeasure (α : Type u) (Ω : Type v)
    [MeasurableSpace α] [MeasurableSpace Ω] :
    {κ : Kernel α Ω // IsMarkovKernel κ} ≃ {p : α → ProbabilityMeasure Ω // Measurable p} where
  toFun κ := ⟨@Kernel.probabilityMeasure α Ω _ _ κ.1 κ.2,
    @Kernel.measurable_probabilityMeasure α Ω _ _ κ.1 κ.2⟩
  invFun p := ⟨ofProbabilityMeasure p.1 p.2, isMarkovKernel_ofProbabilityMeasure p.1 p.2⟩
  left_inv κ := by
    apply Subtype.ext
    ext a : 1
    exact @Kernel.probabilityMeasure_toMeasure α Ω _ _ κ.1 κ.2 a
  right_inv p := by
    apply Subtype.ext
    funext a
    apply ProbabilityMeasure.toMeasure_injective
    exact @Kernel.probabilityMeasure_toMeasure α Ω _ _
      (ofProbabilityMeasure p.1 p.2) (isMarkovKernel_ofProbabilityMeasure p.1 p.2) a

/-- §1.2: bundled regular conditional probability measure of a finite joint measure `ρ` on `β × Ω`
with nonempty standard Borel fiber `Ω`. -/
def condProbabilityMeasure {β : Type u} {Ω : Type v}
    [MeasurableSpace β] [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (ρ : Measure (β × Ω)) [IsFiniteMeasure ρ] : β → ProbabilityMeasure Ω :=
  ρ.condKernel.probabilityMeasure

/-- §1.2: bundled regular conditional probability distribution of `Y : α → Ω` given `X : α → β`
under a finite measure `μ`. -/
def condDistribProbabilityMeasure {α : Type u} {β : Type v} {Ω : Type w}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (Y : α → Ω) (X : α → β) (μ : Measure α) [IsFiniteMeasure μ] :
    β → ProbabilityMeasure Ω :=
  (condDistrib Y X μ).probabilityMeasure

/-- §1.2: Giry measurability of `condProbabilityMeasure ρ`. -/
theorem measurable_condProbabilityMeasure {β : Type u} {Ω : Type v}
    [MeasurableSpace β] [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (ρ : Measure (β × Ω)) [IsFiniteMeasure ρ] :
    Measurable (condProbabilityMeasure ρ) :=
  ρ.condKernel.measurable_probabilityMeasure

/-- §1.2: Giry measurability of `condDistribProbabilityMeasure Y X μ`. -/
theorem measurable_condDistribProbabilityMeasure {α : Type u} {β : Type v} {Ω : Type w}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (Y : α → Ω) (X : α → β) (μ : Measure α) [IsFiniteMeasure μ] :
    Measurable (condDistribProbabilityMeasure Y X μ) :=
  (condDistrib Y X μ).measurable_probabilityMeasure

/-- §1.2: characterization and `ρ.fst`-almost-everywhere uniqueness of `condProbabilityMeasure ρ`
(Bertsekas–Shreve, Cor. 7.27.2, p. 142; Cohn, §10.4). -/
theorem condProbabilityMeasure_spec {β : Type u} {Ω : Type v}
    [MeasurableSpace β] [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (ρ : Measure (β × Ω)) [IsFiniteMeasure ρ] :
    Measurable (condProbabilityMeasure ρ) ∧
      (∀ s : Set (β × Ω), MeasurableSet s →
        ∫⁻ b, (condProbabilityMeasure ρ b : Measure Ω) (Prod.mk b ⁻¹' s) ∂ρ.fst = ρ s) ∧
      ∀ (Q : β → ProbabilityMeasure Ω), Measurable Q →
        (∀ s : Set (β × Ω), MeasurableSet s →
          ∫⁻ b, (Q b : Measure Ω) (Prod.mk b ⁻¹' s) ∂ρ.fst = ρ s) →
        Q =ᵐ[ρ.fst] condProbabilityMeasure ρ := by
  sorry

/-- §1.2: almost-everywhere uniqueness of a `ProbabilityMeasure Ω`-valued disintegration of a finite
measure `ρ` via `Measure.compProd` (Bertsekas–Shreve, Prop. 7.27, p. 139; Cohn, §10.4). -/
theorem ae_eq_condProbabilityMeasure_of_compProd {β : Type u} {Ω : Type v}
    [MeasurableSpace β] [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (ρ : Measure (β × Ω)) [IsFiniteMeasure ρ]
    {p : β → ProbabilityMeasure Ω} (hp : Measurable p)
    (hρ : ρ.fst ⊗ₘ ofProbabilityMeasure p hp = ρ) :
    p =ᵐ[ρ.fst] condProbabilityMeasure ρ := by
  sorry

/-- §1.2: σ-finite regular conditional probability as a `ProbabilityMeasure`-valued random variable
(Cohn, §10.4). -/
theorem exists_condProbabilityMeasure_of_sigmaFinite {β : Type u} {Ω : Type v}
    [MeasurableSpace β] [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (ρ : Measure (β × Ω)) [SigmaFinite ρ.fst] :
    ∃ Q : β → ProbabilityMeasure Ω,
      Measurable Q ∧
      (∀ s : Set (β × Ω), MeasurableSet s →
        ∫⁻ b, (Q b : Measure Ω) (Prod.mk b ⁻¹' s) ∂ρ.fst = ρ s) ∧
      ∀ (Q' : β → ProbabilityMeasure Ω), Measurable Q' →
        (∀ s : Set (β × Ω), MeasurableSet s →
          ∫⁻ b, (Q' b : Measure Ω) (Prod.mk b ⁻¹' s) ∂ρ.fst = ρ s) →
        Q' =ᵐ[ρ.fst] Q := by
  sorry

/-- §1.2: regular conditional probability given a sub-σ-algebra `m ≤ m₀` on a standard Borel
probability space, representing `P[f | m]` for integrable `f` (Cohn, §10.4; Kallenberg, Thm. 8.5). -/
theorem exists_regularCondProb_subSigmaAlgebra {Ω : Type u}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (m : MeasurableSpace Ω) (hm : m ≤ m₀) (P : Measure Ω) [IsProbabilityMeasure P] :
    ∃ Q : Ω → ProbabilityMeasure Ω,
      @Measurable Ω (ProbabilityMeasure Ω) m inferInstance Q ∧
      (∀ A B : Set Ω, MeasurableSet[m] A → MeasurableSet[m₀] B →
        ∫⁻ ω in A, (Q ω : Measure Ω) B ∂P = P (A ∩ B)) ∧
      (∀ f : Ω → ℝ, Integrable f P →
        P[f | m] =ᵐ[P] fun ω ↦ ∫ y, f y ∂(Q ω : Measure Ω)) ∧
      ∀ Q' : Ω → ProbabilityMeasure Ω,
        @Measurable Ω (ProbabilityMeasure Ω) m inferInstance Q' →
        (∀ A B : Set Ω, MeasurableSet[m] A → MeasurableSet[m₀] B →
          ∫⁻ ω in A, (Q' ω : Measure Ω) B ∂P = P (A ∩ B)) →
        Q' =ᵐ[P] Q := by
  sorry

/-- §1.2: iterated σ-finite disintegration of a measure on `β × ProbabilityMeasure Ω` into a
measurable map `β → ProbabilityMeasure (ProbabilityMeasure Ω)`. -/
theorem exists_disintegration_probabilityMeasure {β : Type u} {Ω : Type v}
    [MeasurableSpace β] [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (ρ : Measure (β × ProbabilityMeasure Ω)) [SigmaFinite ρ.fst] :
    ∃ Q : β → ProbabilityMeasure (ProbabilityMeasure Ω),
      Measurable Q ∧
      ∀ s : Set (β × ProbabilityMeasure Ω), MeasurableSet s →
        ∫⁻ b, (Q b : Measure (ProbabilityMeasure Ω)) (Prod.mk b ⁻¹' s) ∂ρ.fst = ρ s := by
  sorry

/-- §1.2: finite measure-valued disintegration identity for `condProbabilityMeasure` on
`β × ProbabilityMeasure Ω`. -/
theorem compProd_fst_condProbabilityMeasure_probabilityMeasure {β : Type u} {Ω : Type v}
    [MeasurableSpace β] [MeasurableSpace Ω] [StandardBorelSpace Ω] [hΩ : Nonempty Ω]
    (Ξ : Measure (β × ProbabilityMeasure Ω)) [IsFiniteMeasure Ξ] :
    haveI : Nonempty (ProbabilityMeasure Ω) :=
      hΩ.map fun ω ↦ ⟨Measure.dirac ω, Measure.dirac.isProbabilityMeasure⟩
    Ξ.fst ⊗ₘ ofProbabilityMeasure (condProbabilityMeasure Ξ)
      (measurable_condProbabilityMeasure Ξ) = Ξ := by
  sorry

/-! ### §1.3 Extended `EReal` integration and parametric measurability and semicontinuity -/

/-- §1.3: upper addition on `EReal`, agreeing with `+` except `erealUpperAdd ⊤ ⊥ = ⊤` and
`erealUpperAdd ⊥ ⊤ = ⊤` (Bertsekas–Shreve, §7.4.4 and §7.7, pp. 146–147, 169–170). -/
def erealUpperAdd (a b : EReal) : EReal :=
  -((-a) + (-b))

/-- §1.3: extended `EReal`-valued integral against `μ`, with `∞ − ∞ = +∞` whenever
`∫⁻ y, (f y).toENNReal ∂μ = ∞` (Bertsekas–Shreve, §7.4.4, pp. 146–147). -/
def erealIntegral {Y : Type u} [MeasurableSpace Y] (μ : Measure Y) (f : Y → EReal) : EReal :=
  if ∫⁻ y, (f y).toENNReal ∂μ = ∞ then ⊤
  else ((∫⁻ y, (f y).toENNReal ∂μ : ℝ≥0∞) : EReal) -
    ((∫⁻ y, (-f y).toENNReal ∂μ : ℝ≥0∞) : EReal)

/-- §1.3: `erealIntegral μ f` equals `erealUpperAdd` of its positive-part integral and negated
negative-part integral. -/
theorem erealIntegral_eq_erealUpperAdd {Y : Type u} [MeasurableSpace Y]
    (μ : Measure Y) (f : Y → EReal) :
    erealIntegral μ f =
      erealUpperAdd ((∫⁻ y, (f y).toENNReal ∂μ : ℝ≥0∞) : EReal)
        (-((∫⁻ y, (-f y).toENNReal ∂μ : ℝ≥0∞) : EReal)) := by
  sorry

/-- §1.3: for Bochner-integrable `f : Y → ℝ`, `erealIntegral μ (f ·)` agrees with `∫ y, f y ∂μ`. -/
theorem erealIntegral_coe_eq_integral {Y : Type u} [MeasurableSpace Y]
    (μ : Measure Y) {f : Y → ℝ} (hf : Integrable f μ) :
    erealIntegral μ (fun y ↦ (f y : EReal)) = ((∫ y, f y ∂μ : ℝ) : EReal) := by
  sorry

/-- §1.3: additivity of `erealIntegral` under `erealUpperAdd` for `AEMeasurable` functions when
either both negative parts or both positive parts have finite integral. -/
theorem erealIntegral_upperAdd {Y : Type u} [MeasurableSpace Y] {μ : Measure Y}
    {f g : Y → EReal} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hfin : (∫⁻ y, (-f y).toENNReal ∂μ < ⊤ ∧ ∫⁻ y, (-g y).toENNReal ∂μ < ⊤) ∨
      (∫⁻ y, (f y).toENNReal ∂μ < ⊤ ∧ ∫⁻ y, (g y).toENNReal ∂μ < ⊤)) :
    erealIntegral μ (fun y ↦ erealUpperAdd (f y) (g y)) =
      erealUpperAdd (erealIntegral μ f) (erealIntegral μ g) := by
  sorry

/-- §1.3: joint Giry measurability of parametric nonnegative Lebesgue integration
`(x, P) ↦ ∫⁻ y, f (x, y) ∂P` (Bertsekas–Shreve, Prop. 7.29, p. 144). -/
theorem measurable_lintegral_probabilityMeasure_prod {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun p : X × ProbabilityMeasure Y ↦ ∫⁻ y, f (p.1, y) ∂(p.2 : Measure Y)) := by
  sorry

/-- §1.3: joint Giry measurability of parametric extended integration
`(x, P) ↦ erealIntegral P (f (x, ·))` (Bertsekas–Shreve, Props. 7.29 and 7.31, pp. 144–148). -/
theorem measurable_erealIntegral_probabilityMeasure_prod {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    {f : X × Y → EReal} (hf : Measurable f) :
    Measurable (fun p : X × ProbabilityMeasure Y ↦
      erealIntegral (p.2 : Measure Y) (fun y ↦ f (p.1, y))) := by
  sorry

/-- §1.3: measurability of Borel Markov-kernel extended integration
`x ↦ erealIntegral (κ x) (f (x, ·))` (Bertsekas–Shreve, Prop. 7.31, p. 148). -/
theorem measurable_kernel_erealIntegral {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ] {f : X × Y → EReal} (hf : Measurable f) :
    Measurable (fun x ↦ erealIntegral (κ x) (fun y ↦ f (x, y))) := by
  sorry

/-- §1.3: joint lower semicontinuity of `(x, P) ↦ ∫⁻ y, f (x, y) ∂P` for jointly lower
semicontinuous `f : X × Y → ℝ≥0∞` (Bertsekas–Shreve, Prop. 7.31(a), p. 148). -/
theorem lowerSemicontinuous_lintegral_probabilityMeasure_prod {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {f : X × Y → ℝ≥0∞} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous
      (fun p : X × ProbabilityMeasure Y ↦ ∫⁻ y, f (p.1, y) ∂(p.2 : Measure Y)) := by
  sorry

/-- §1.3: joint lower semicontinuity of `(x, P) ↦ erealIntegral P (f (x, ·))` for lower
semicontinuous `f : X × Y → EReal` bounded below by a real constant (Bertsekas–Shreve,
Prop. 7.31(a), p. 148). -/
theorem lowerSemicontinuous_erealIntegral_probabilityMeasure_prod_of_bddBelow
    {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {f : X × Y → EReal} (hf : LowerSemicontinuous f)
    {c : ℝ} (hc : ∀ z, (c : EReal) ≤ f z) :
    LowerSemicontinuous (fun p : X × ProbabilityMeasure Y ↦
      erealIntegral (p.2 : Measure Y) (fun y ↦ f (p.1, y))) := by
  sorry

/-- §1.3: joint upper semicontinuity of `(x, P) ↦ erealIntegral P (f (x, ·))` for upper
semicontinuous `f : X × Y → EReal` bounded above by a real constant (Bertsekas–Shreve,
Prop. 7.31(a), p. 148). -/
theorem upperSemicontinuous_erealIntegral_probabilityMeasure_prod_of_bddAbove
    {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {f : X × Y → EReal} (hf : UpperSemicontinuous f)
    {c : ℝ} (hc : ∀ z, f z ≤ (c : EReal)) :
    UpperSemicontinuous (fun p : X × ProbabilityMeasure Y ↦
      erealIntegral (p.2 : Measure Y) (fun y ↦ f (p.1, y))) := by
  sorry

/-- §1.3: joint continuity of `(x, P) ↦ ∫ y, f (x, y) ∂P` for jointly continuous bounded
`f : X × Y → ℝ` (Bertsekas–Shreve, Props. 7.30(b) and 7.31(b), pp. 145–148). -/
theorem continuous_integral_probabilityMeasure_prod_of_bdd {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {f : X × Y → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ z, |f z| ≤ M) :
    Continuous (fun p : X × ProbabilityMeasure Y ↦ ∫ y, f (p.1, y) ∂(p.2 : Measure Y)) := by
  sorry

end Layer1

/-! ## Layer 2: The universal σ-algebra and universally measurable stochastic kernels -/

section Layer2

/-! ### §2.1 The universal σ-algebra, composition stability, and canonical measure extension -/

/-- §2.1: the universal σ-algebra `𝒰(X)` of `(X, m)`, defined as the infimum of the
`P`-null-measurable σ-algebras over all probability measures `P` on `(X, m)` (Bertsekas–Shreve,
Def. 7.18, p. 164; Cohn, §8.4). -/
@[instance_reducible]
def universallyMeasurableSpace {X : Type u} (m : MeasurableSpace X := by infer_instance) :
    MeasurableSpace X :=
  ⨅ P : @ProbabilityMeasure X m, @NullMeasurableSpace.instMeasurableSpace X m P

/-- §2.1: predicate that a set `s : Set X` belongs to `universallyMeasurableSpace m`. -/
def UniversallyMeasurableSet {X : Type u} [m : MeasurableSpace X] (s : Set X) : Prop :=
  MeasurableSet[universallyMeasurableSpace m] s

/-- §2.1: predicate that a map `f : X → Y` is measurable from `universallyMeasurableSpace mX` to
`mY` (Bertsekas–Shreve, Def. 7.18, p. 165; Cohn, §8.4). -/
def UniversallyMeasurable {X : Type u} {Y : Type v}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y] (f : X → Y) : Prop :=
  @Measurable X Y (universallyMeasurableSpace mX) mY f

/-- §2.1: the σ-algebra `σ(Σ¹₁(X))` generated by the analytic subsets of a topological space `X`. -/
@[instance_reducible]
def analyticSigmaAlgebra (X : Type u) [TopologicalSpace X] : MeasurableSpace X :=
  MeasurableSpace.generateFrom {s : Set X | AnalyticSet s}

/-- §2.1: every `m`-measurable set is universally measurable. -/
theorem le_universallyMeasurableSpace {X : Type u} (m : MeasurableSpace X) :
    m ≤ universallyMeasurableSpace m :=
  le_iInf fun _ _ hs ↦ hs.nullMeasurableSet

/-- §2.1: every universally measurable set is null-measurable for every s-finite measure `μ`. -/
theorem universallyMeasurableSpace_le_nullMeasurableSpace {X : Type u} {m : MeasurableSpace X}
    (μ : @Measure X m) [SFinite μ] :
    universallyMeasurableSpace m ≤ @NullMeasurableSpace.instMeasurableSpace X m μ := by
  intro s hs
  obtain ⟨ν, hfin, hμν, -⟩ := exists_isFiniteMeasure_absolutelyContinuous (μ := μ)
  by_cases hν0 : ν = 0
  · have hμ0 : μ = 0 := Measure.absolutelyContinuous_zero_iff.mp (hν0 ▸ hμν)
    subst hμ0
    exact NullMeasurableSet.of_null (by simp)
  · have hpos : ν Set.univ ≠ 0 := fun h ↦ hν0 (Measure.measure_univ_eq_zero.mp h)
    let P : @ProbabilityMeasure X m :=
      ⟨(ν Set.univ)⁻¹ • ν, ⟨by simp [ENNReal.inv_mul_cancel hpos (measure_ne_top ν _)]⟩⟩
    have hνP : ν ≪ (P : @Measure X m) := by
      intro t ht
      have hmul : (ν Set.univ)⁻¹ * ν t = 0 := ht
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact absurd (ENNReal.inv_eq_zero.mp h1) (measure_ne_top ν _)
      · exact h2
    exact NullMeasurableSet.mono_ac (MeasurableSpace.measurableSet_iInf.mp hs P) (hμν.trans hνP)

/-- §2.1: characterization of `UniversallyMeasurableSet` via null-measurability for all
probability measures (Cohn, §8.4). -/
theorem universallyMeasurableSet_iff_forall_probabilityMeasure {X : Type u}
    [m : MeasurableSpace X] {s : Set X} :
    UniversallyMeasurableSet s ↔ ∀ P : ProbabilityMeasure X, NullMeasurableSet s (P : Measure X) :=
  MeasurableSpace.measurableSet_iInf

/-- §2.1: characterization of `UniversallyMeasurableSet` via null-measurability for all finite
measures (Cohn, §8.4). -/
theorem universallyMeasurableSet_iff_forall_isFiniteMeasure {X : Type u}
    [MeasurableSpace X] {s : Set X} :
    UniversallyMeasurableSet s ↔ ∀ (μ : Measure X) [IsFiniteMeasure μ], NullMeasurableSet s μ :=
  ⟨fun hs μ _ ↦ universallyMeasurableSpace_le_nullMeasurableSpace μ s hs,
    fun h ↦ MeasurableSpace.measurableSet_iInf.mpr fun P ↦ h (P : Measure X)⟩

/-- §2.1: characterization of `UniversallyMeasurableSet` via null-measurability for all σ-finite
measures (Cohn, §8.4). -/
theorem universallyMeasurableSet_iff_forall_sigmaFinite {X : Type u}
    [MeasurableSpace X] {s : Set X} :
    UniversallyMeasurableSet s ↔ ∀ (μ : Measure X) [SigmaFinite μ], NullMeasurableSet s μ :=
  ⟨fun hs μ _ ↦ universallyMeasurableSpace_le_nullMeasurableSpace μ s hs,
    fun h ↦ MeasurableSpace.measurableSet_iInf.mpr fun P ↦ h (P : Measure X)⟩

/-- §2.1: characterization of `UniversallyMeasurableSet` via null-measurability for all s-finite
measures (Cohn, §8.4). -/
theorem universallyMeasurableSet_iff_forall_sFinite {X : Type u}
    [MeasurableSpace X] {s : Set X} :
    UniversallyMeasurableSet s ↔ ∀ (μ : Measure X) [SFinite μ], NullMeasurableSet s μ :=
  ⟨fun hs μ _ ↦ universallyMeasurableSpace_le_nullMeasurableSpace μ s hs,
    fun h ↦ MeasurableSpace.measurableSet_iInf.mpr fun P ↦ h (P : Measure X)⟩

/-- §2.1: canonical universal extension of an s-finite measure `μ` on `(X, m)` to
`universallyMeasurableSpace m`, constructed by trimming `μ.completion` (Bertsekas–Shreve,
Lem. 7.26, p. 165; Cohn, §8.4). -/
def universalExtension {X : Type u} {m : MeasurableSpace X} (μ : @Measure X m) [SFinite μ] :
    @Measure X (universallyMeasurableSpace m) :=
  @Measure.trim X (universallyMeasurableSpace m) (@NullMeasurableSpace.instMeasurableSpace X m μ)
    μ.completion (universallyMeasurableSpace_le_nullMeasurableSpace μ)

/-- §2.1: `universalExtension μ` agrees with `μ` on every universally measurable set. -/
theorem universalExtension_apply {X : Type u} {m : MeasurableSpace X} (μ : @Measure X m)
    [SFinite μ] {s : Set X} (hs : MeasurableSet[universallyMeasurableSpace m] s) :
    universalExtension μ s = μ s :=
  MeasureTheory.trim_measurableSet_eq (universallyMeasurableSpace_le_nullMeasurableSpace μ) hs

/-- §2.1: the universal extension of a probability measure is a probability measure. -/
instance instIsProbabilityMeasure_universalExtension {X : Type u} {m : MeasurableSpace X}
    (μ : @Measure X m) [IsProbabilityMeasure μ] :
    @IsProbabilityMeasure X (universallyMeasurableSpace m) (universalExtension μ) :=
  ⟨by rw [universalExtension_apply μ (@MeasurableSet.univ X (universallyMeasurableSpace m))]; simp⟩

/-- §2.1: the universal extension of a finite measure is a finite measure. -/
instance instIsFiniteMeasure_universalExtension {X : Type u} {m : MeasurableSpace X}
    (μ : @Measure X m) [IsFiniteMeasure μ] :
    @IsFiniteMeasure X (universallyMeasurableSpace m) (universalExtension μ) :=
  ⟨by
    rw [universalExtension_apply μ (@MeasurableSet.univ X (universallyMeasurableSpace m))]
    exact measure_lt_top μ Set.univ⟩

/-- §2.1: the universal extension of an s-finite measure is s-finite. -/
theorem sFinite_universalExtension {X : Type u} {m : MeasurableSpace X}
    (μ : @Measure X m) [SFinite μ] :
    @SFinite X (universallyMeasurableSpace m) (universalExtension μ) := by
  sorry

/-- §2.1: `universalExtension μ` is the unique measure on `universallyMeasurableSpace m` whose trim
to `m` equals an s-finite measure `μ` (Bertsekas–Shreve, Lem. 7.26, p. 165). -/
theorem eq_universalExtension_of_trim_eq {X : Type u} {m : MeasurableSpace X}
    (μ : @Measure X m) [SFinite μ] (ν : @Measure X (universallyMeasurableSpace m))
    (hν : ν.trim (le_universallyMeasurableSpace m) = μ) :
    ν = universalExtension μ := by
  sorry

/-- §2.1: for s-finite `μ` and universally measurable `f : X → ℝ≥0∞`, `lintegral` against
`universalExtension μ` agrees with `lintegral` against the raw `m`-measure `μ`. -/
theorem lintegral_universalExtension {X : Type u} {m : MeasurableSpace X}
    (μ : @Measure X m) [SFinite μ] {f : X → ℝ≥0∞} (hf : UniversallyMeasurable f) :
    ∫⁻ x, f x ∂(universalExtension μ) = ∫⁻ x, f x ∂μ := by
  sorry

/-- §2.1: for s-finite `μ` and universally measurable `f : X → EReal`, `erealIntegral` against
`universalExtension μ` agrees with `erealIntegral` against the raw `m`-measure `μ`. -/
theorem erealIntegral_universalExtension {X : Type u} {m : MeasurableSpace X}
    (μ : @Measure X m) [SFinite μ] {f : X → EReal} (hf : UniversallyMeasurable f) :
    @erealIntegral X (universallyMeasurableSpace m) (universalExtension μ) f =
      erealIntegral μ f := by
  sorry

/-- §2.1: idempotence of the universal σ-algebra operator `𝒰(𝒰(X)) = 𝒰(X)` (Bertsekas–Shreve,
Lem. 7.27, p. 165). -/
theorem universallyMeasurableSpace_idem {X : Type u} (m : MeasurableSpace X) :
    universallyMeasurableSpace (universallyMeasurableSpace m) = universallyMeasurableSpace m := by
  sorry

/-- §2.1: on a Polish Borel space `X`, every Borel set belongs to `analyticSigmaAlgebra X`. -/
theorem borel_le_analyticSigmaAlgebra (X : Type u)
    [TopologicalSpace X] [PolishSpace X] [mX : MeasurableSpace X] [BorelSpace X] :
    mX ≤ analyticSigmaAlgebra X :=
  fun _ hs ↦ MeasurableSpace.measurableSet_generateFrom hs.analyticSet

/-- §2.1: on a Hausdorff space with measurable open sets, `analyticSigmaAlgebra X` lies inside
`universallyMeasurableSpace mX` (Bertsekas–Shreve, Prop. 7.42 and Cor. 7.42.1, pp. 165–166;
Cohn, Thm. 8.4.1). -/
theorem analyticSigmaAlgebra_le_universallyMeasurableSpace (X : Type u)
    [TopologicalSpace X] [T2Space X] [mX : MeasurableSpace X] [OpensMeasurableSpace X] :
    analyticSigmaAlgebra X ≤ universallyMeasurableSpace mX :=
  MeasurableSpace.generateFrom_le fun _ hT ↦
    MeasurableSpace.measurableSet_iInf.mpr fun P ↦ hT.nullMeasurableSet (P : Measure X)

/-- §2.1: every analytic subset of a Hausdorff space with measurable open sets is universally
measurable (Cohn, Thm. 8.4.1). -/
theorem AnalyticSet.universallyMeasurableSet {X : Type u}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {s : Set X} (hs : AnalyticSet s) :
    UniversallyMeasurableSet s :=
  analyticSigmaAlgebra_le_universallyMeasurableSpace X s
    (MeasurableSpace.measurableSet_generateFrom hs)

/-- §2.1: `f : X → Y` is universally measurable iff it is measurable from
`universallyMeasurableSpace mX` to `universallyMeasurableSpace mY` (Bertsekas–Shreve, Prop. 7.44,
p. 166; Cohn, §8.4). -/
theorem universallyMeasurable_iff_measurable_universallyMeasurableSpace
    {X : Type u} {Y : Type v} [mX : MeasurableSpace X] [mY : MeasurableSpace Y] {f : X → Y} :
    UniversallyMeasurable f ↔
      @Measurable X Y (universallyMeasurableSpace mX) (universallyMeasurableSpace mY) f := by
  sorry

/-- §2.1: universally measurable maps are closed under composition (Bertsekas–Shreve, Prop. 7.44,
p. 166; Cohn, §8.4). -/
theorem UniversallyMeasurable.comp {X : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {g : Y → Z} {f : X → Y}
    (hg : UniversallyMeasurable g) (hf : UniversallyMeasurable f) :
    UniversallyMeasurable (g ∘ f) :=
  Measurable.comp hg (universallyMeasurable_iff_measurable_universallyMeasurableSpace.mp hf)

/-- §2.1: the product of universal σ-algebras lies inside the universal σ-algebra of the product. -/
theorem prod_universallyMeasurableSpace_le {X : Type u} {Y : Type v}
    (mX : MeasurableSpace X) (mY : MeasurableSpace Y) :
    (universallyMeasurableSpace mX).prod (universallyMeasurableSpace mY) ≤
      universallyMeasurableSpace (mX.prod mY) := by
  sorry

/-- §2.1: measurable projection along a standard Borel factor produces a universally measurable set
on an arbitrary measurable space (Cohn, Prop. 8.4.4). -/
theorem isUniversallyMeasurableSet_image_snd {X : Type u} {Ω : Type v}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Ω]
    {s : Set (X × Ω)} (hs : MeasurableSet s) :
    UniversallyMeasurableSet (Prod.snd '' s) :=
  MeasurableSpace.measurableSet_iInf.mpr fun P ↦
    hs.nullMeasurableSet_image_snd (μ := (P : Measure Ω))

/-! ### §2.2 Universally measurable stochastic kernels, composition, and Fubini–Tonelli -/

/-- §2.2: a universally measurable kernel from `(X, mX)` to `(Y, mY)` is a kernel from
`universallyMeasurableSpace mX` to `mY` (Bertsekas–Shreve, Def. 7.19, p. 166). -/
abbrev UMKernel (X : Type u) (Y : Type v) [mX : MeasurableSpace X] [mY : MeasurableSpace Y] :
    Type _ :=
  @Kernel X Y (universallyMeasurableSpace mX) mY

/-- §2.2: evaluation of `κ : UMKernel X Y` at `x : X`, avoiding `MeasurableSpace X` synthesis
ambiguity between `mX` and `universallyMeasurableSpace mX`. -/
def UMKernel.eval {X : Type u} {Y : Type v} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (κ : UMKernel X Y) (x : X) : Measure Y :=
  @Kernel.toFun X Y (universallyMeasurableSpace mX) mY κ x

/-- §2.2: every fiber `UMKernel.eval κ x` of an s-finite universally measurable kernel is s-finite. -/
theorem UMKernel.sFinite_eval {X : Type u} {Y : Type v}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (κ : UMKernel X Y) [IsSFiniteKernel κ] (x : X) :
    SFinite (UMKernel.eval κ x) :=
  @IsSFiniteKernel.sfinite X Y (universallyMeasurableSpace mX) mY κ _ x

/-- §2.2: for an s-finite `κ : UMKernel X Y`, fiberwise universal extension is measurable from
`universallyMeasurableSpace mX` to the Giry σ-algebra of `universallyMeasurableSpace mY`
(Bertsekas–Shreve, Lem. 7.28 and Prop. 7.45, pp. 167–168). -/
theorem measurable_universalExtension_umKernel {X : Type u} {Y : Type v}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (κ : UMKernel X Y) [IsSFiniteKernel κ] :
    haveI : ∀ x, SFinite (UMKernel.eval κ x) := UMKernel.sFinite_eval κ
    @Measurable X (@Measure Y (universallyMeasurableSpace mY))
      (universallyMeasurableSpace mX)
      (@Measure.instMeasurableSpace Y (universallyMeasurableSpace mY))
      (fun x ↦ universalExtension (UMKernel.eval κ x)) := by
  sorry

/-- §2.2: canonical lift of an s-finite universally measurable kernel `κ : UMKernel X Y` to target
σ-algebra `universallyMeasurableSpace mY`. -/
def UMKernel.universalLift {X : Type u} {Y : Type v}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (κ : UMKernel X Y) [IsSFiniteKernel κ] :
    @Kernel X Y (universallyMeasurableSpace mX) (universallyMeasurableSpace mY) :=
  @Kernel.mk X Y (universallyMeasurableSpace mX) (universallyMeasurableSpace mY)
    (fun x ↦
      haveI : SFinite (UMKernel.eval κ x) := UMKernel.sFinite_eval κ x
      universalExtension (UMKernel.eval κ x))
    (measurable_universalExtension_umKernel κ)

/-- §2.2: `UMKernel.universalLift` preserves Markov kernels. -/
instance UMKernel.instIsMarkovKernelUniversalLift {X : Type u} {Y : Type v}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (κ : UMKernel X Y) [IsMarkovKernel κ] :
    @IsMarkovKernel X Y (universallyMeasurableSpace mX) (universallyMeasurableSpace mY)
      (UMKernel.universalLift κ) :=
  ⟨fun x ↦ by
    have : IsProbabilityMeasure (UMKernel.eval κ x) :=
      @IsMarkovKernel.isProbabilityMeasure X Y (universallyMeasurableSpace mX) mY κ _ x
    exact instIsProbabilityMeasure_universalExtension (UMKernel.eval κ x)⟩

/-- §2.2: `UMKernel.universalLift` preserves finite kernels. -/
instance UMKernel.instIsFiniteKernelUniversalLift {X : Type u} {Y : Type v}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (κ : UMKernel X Y) [IsFiniteKernel κ] :
    @IsFiniteKernel X Y (universallyMeasurableSpace mX) (universallyMeasurableSpace mY)
      (UMKernel.universalLift κ) :=
  ⟨@Kernel.bound X Y (universallyMeasurableSpace mX) mY κ,
    @Kernel.bound_lt_top X Y (universallyMeasurableSpace mX) mY κ _, fun x ↦ by
    have : SFinite (UMKernel.eval κ x) := UMKernel.sFinite_eval κ x
    change universalExtension (UMKernel.eval κ x) Set.univ ≤ _
    rw [universalExtension_apply (UMKernel.eval κ x)
      (@MeasurableSet.univ Y (universallyMeasurableSpace mY))]
    exact @Kernel.measure_le_bound X Y (universallyMeasurableSpace mX) mY κ x Set.univ⟩

/-- §2.2: `UMKernel.universalLift` preserves s-finite kernels. -/
theorem UMKernel.isSFiniteKernel_universalLift {X : Type u} {Y : Type v}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (κ : UMKernel X Y) [IsSFiniteKernel κ] :
    @IsSFiniteKernel X Y (universallyMeasurableSpace mX) (universallyMeasurableSpace mY)
      (UMKernel.universalLift κ) := by
  sorry

/-- §2.2: `IsSFiniteKernel` instance for `UMKernel.universalLift`. -/
instance UMKernel.instIsSFiniteKernelUniversalLift {X : Type u} {Y : Type v}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (κ : UMKernel X Y) [IsSFiniteKernel κ] :
    @IsSFiniteKernel X Y (universallyMeasurableSpace mX) (universallyMeasurableSpace mY)
      (UMKernel.universalLift κ) :=
  UMKernel.isSFiniteKernel_universalLift κ

/-- §2.2: composition of two s-finite universally measurable kernels via `UMKernel.universalLift`
and `Kernel.comp` (Bertsekas–Shreve, Prop. 7.45, p. 167). -/
def UMKernel.umComp {X : Type u} {Y : Type v} {Z : Type w}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y] [mZ : MeasurableSpace Z]
    (η : UMKernel Y Z) [IsSFiniteKernel η]
    (κ : UMKernel X Y) [IsSFiniteKernel κ] :
    UMKernel X Z :=
  @Kernel.comp X Y Z (universallyMeasurableSpace mX) (universallyMeasurableSpace mY) mZ
    η (UMKernel.universalLift κ)

/-- §2.2: composition of s-finite universally measurable kernels is s-finite. -/
instance UMKernel.instIsSFiniteKernelUmComp {X : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (η : UMKernel Y Z) [IsSFiniteKernel η]
    (κ : UMKernel X Y) [IsSFiniteKernel κ] :
    IsSFiniteKernel (UMKernel.umComp η κ) := by
  unfold UMKernel.umComp
  infer_instance

/-- §2.2: composition of Markov universally measurable kernels is a Markov kernel. -/
instance UMKernel.instIsMarkovKernelUmComp {X : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (η : UMKernel Y Z) [IsMarkovKernel η]
    (κ : UMKernel X Y) [IsMarkovKernel κ] :
    IsMarkovKernel (UMKernel.umComp η κ) := by
  unfold UMKernel.umComp
  infer_instance

/-- §2.2: evaluation of `UMKernel.umComp η κ` on measurable sets via the universal lift of `κ`. -/
theorem UMKernel.umComp_apply {X : Type u} {Y : Type v} {Z : Type w}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y] [mZ : MeasurableSpace Z]
    (η : UMKernel Y Z) [IsSFiniteKernel η]
    (κ : UMKernel X Y) [IsSFiniteKernel κ]
    (x : X) {s : Set Z} (hs : MeasurableSet s) :
    haveI : SFinite (UMKernel.eval κ x) := UMKernel.sFinite_eval κ x
    UMKernel.eval (UMKernel.umComp η κ) x s =
      ∫⁻ y, UMKernel.eval η y s ∂(universalExtension (UMKernel.eval κ x)) := by
  sorry

/-- §2.2: associativity of composition of s-finite universally measurable kernels. -/
theorem UMKernel.umComp_assoc {W : Type*} {X : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (ξ : UMKernel Y Z) [IsSFiniteKernel ξ]
    (η : UMKernel X Y) [IsSFiniteKernel η]
    (κ : UMKernel W X) [IsSFiniteKernel κ] :
    UMKernel.umComp (UMKernel.umComp ξ η) κ = UMKernel.umComp ξ (UMKernel.umComp η κ) := by
  sorry

/-- §2.2: fiberwise joint measure on `(Y × Z, mY.prod mZ)` binding
`universalExtension (UMKernel.eval κ x)` with `y ↦ (UMKernel.eval η (x, y)).map (Prod.mk y)`. -/
def umCompProdMeasure {X : Type u} {Y : Type v} {Z : Type w}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y] [mZ : MeasurableSpace Z]
    (κ : UMKernel X Y) [IsSFiniteKernel κ]
    (η : UMKernel (X × Y) Z) [IsSFiniteKernel η] (x : X) :
    Measure (Y × Z) :=
  haveI : SFinite (UMKernel.eval κ x) := UMKernel.sFinite_eval κ x
  @Measure.bind Y (Y × Z) (universallyMeasurableSpace mY) (@Prod.instMeasurableSpace Y Z mY mZ)
    (universalExtension (UMKernel.eval κ x))
    (fun y ↦ (UMKernel.eval η (x, y)).map (Prod.mk y))

/-- §2.2: universal measurability of `x ↦ umCompProdMeasure κ η x` (Bertsekas–Shreve, Prop. 7.45,
p. 167). -/
theorem measurable_umCompProdMeasure {X : Type u} {Y : Type v} {Z : Type w}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y] [mZ : MeasurableSpace Z]
    (κ : UMKernel X Y) [IsSFiniteKernel κ]
    (η : UMKernel (X × Y) Z) [IsSFiniteKernel η] :
    @Measurable X (Measure (Y × Z)) (universallyMeasurableSpace mX) _
      (umCompProdMeasure κ η) := by
  sorry

/-- §2.2: composition-product `UMKernel.umCompProd κ η : UMKernel X (Y × Z)` of s-finite universally
measurable kernels (Bertsekas–Shreve, Prop. 7.45, p. 167). -/
def UMKernel.umCompProd {X : Type u} {Y : Type v} {Z : Type w}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y] [mZ : MeasurableSpace Z]
    (κ : UMKernel X Y) [IsSFiniteKernel κ]
    (η : UMKernel (X × Y) Z) [IsSFiniteKernel η] :
    UMKernel X (Y × Z) :=
  @Kernel.mk X (Y × Z) (universallyMeasurableSpace mX) (@Prod.instMeasurableSpace Y Z mY mZ)
    (umCompProdMeasure κ η) (measurable_umCompProdMeasure κ η)

/-- §2.2: Markov preservation for `UMKernel.umCompProd`. -/
theorem isMarkovKernel_umCompProd {X : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (κ : UMKernel X Y) [IsMarkovKernel κ]
    (η : UMKernel (X × Y) Z) [IsMarkovKernel η] :
    IsMarkovKernel (UMKernel.umCompProd κ η) := by
  sorry

/-- §2.2: `IsMarkovKernel` instance for `UMKernel.umCompProd`. -/
instance UMKernel.instIsMarkovKernelUmCompProd {X : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (κ : UMKernel X Y) [IsMarkovKernel κ]
    (η : UMKernel (X × Y) Z) [IsMarkovKernel η] :
    IsMarkovKernel (UMKernel.umCompProd κ η) :=
  isMarkovKernel_umCompProd κ η

/-- §2.2: kernel-level universally measurable Tonelli theorem for `UMKernel.umCompProd`
(Bertsekas–Shreve, Prop. 7.45, pp. 167–168). -/
theorem universallyMeasurable_and_lintegral_umCompProd {X : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (κ : UMKernel X Y) [IsMarkovKernel κ]
    (η : UMKernel (X × Y) Z) [IsMarkovKernel η]
    {f : X × Y × Z → ℝ≥0∞} (hf : UniversallyMeasurable f) :
    haveI : ∀ x, SFinite (UMKernel.eval (UMKernel.umCompProd κ η) x) :=
      UMKernel.sFinite_eval (UMKernel.umCompProd κ η)
    haveI : ∀ x, SFinite (UMKernel.eval κ x) := UMKernel.sFinite_eval κ
    haveI : ∀ xy, SFinite (UMKernel.eval η xy) := UMKernel.sFinite_eval η
    UniversallyMeasurable (fun x ↦
      ∫⁻ yz, f (x, yz) ∂universalExtension (UMKernel.eval (UMKernel.umCompProd κ η) x)) ∧
    ∀ x, ∫⁻ yz, f (x, yz) ∂universalExtension (UMKernel.eval (UMKernel.umCompProd κ η) x) =
      ∫⁻ y, (∫⁻ z, f (x, y, z) ∂universalExtension (UMKernel.eval η (x, y)))
        ∂universalExtension (UMKernel.eval κ x) := by
  sorry

/-- §2.2: universally measurable composition-product measure on
`universallyMeasurableSpace (mX.prod mY)` (Bertsekas–Shreve, Prop. 7.45, pp. 167–168). -/
def universalCompProd {X : Type u} {Y : Type v} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ]
    (κ : UMKernel X Y) [IsFiniteKernel κ] :
    @Measure (X × Y) (universallyMeasurableSpace (mX.prod mY)) :=
  let prod_u : @Measure (X × Y) ((universallyMeasurableSpace mX).prod mY) :=
    @Measure.compProd X Y (universallyMeasurableSpace mX) mY (universalExtension μ) κ
  have hle : mX.prod mY ≤ (universallyMeasurableSpace mX).prod mY :=
    MeasurableSpace.prod_mono (le_universallyMeasurableSpace mX) le_rfl
  let prod_base : @Measure (X × Y) (mX.prod mY) := prod_u.trim hle
  haveI : @IsFiniteMeasure (X × Y) (mX.prod mY) prod_base :=
    ⟨by
      rw [MeasureTheory.trim_measurableSet_eq hle (@MeasurableSet.univ (X × Y) (mX.prod mY))]
      exact measure_lt_top prod_u Set.univ⟩
  universalExtension prod_base

/-- §2.2: measure-level universally measurable Tonelli theorem for `universalCompProd μ κ`
(Bertsekas–Shreve, Prop. 7.45, pp. 167–168). -/
theorem lintegral_universalCompProd {X : Type u} {Y : Type v}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ]
    (κ : UMKernel X Y) [IsFiniteKernel κ]
    {f : X × Y → ℝ≥0∞} (hf : UniversallyMeasurable f) :
    haveI : ∀ x, SFinite (UMKernel.eval κ x) := UMKernel.sFinite_eval κ
    UniversallyMeasurable (fun x ↦ ∫⁻ y, f (x, y) ∂(universalExtension (UMKernel.eval κ x))) ∧
      ∫⁻ p, f p ∂(universalCompProd μ κ) =
        ∫⁻ x, (∫⁻ y, f (x, y) ∂(universalExtension (UMKernel.eval κ x))) ∂(universalExtension μ) := by
  sorry

/-- §2.2: universally measurable Fubini theorem for `erealIntegral` under `universalCompProd μ κ`
when either the positive or negative part has finite joint integral (Bertsekas–Shreve, Prop. 7.45,
pp. 167–168). -/
theorem erealIntegral_universalCompProd {X : Type u} {Y : Type v}
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ]
    (κ : UMKernel X Y) [IsFiniteKernel κ]
    {f : X × Y → EReal} (hf : UniversallyMeasurable f)
    (hfin : ∫⁻ p, (f p).toENNReal ∂(universalCompProd μ κ) < ⊤ ∨
      ∫⁻ p, (-f p).toENNReal ∂(universalCompProd μ κ) < ⊤) :
    haveI : ∀ x, SFinite (UMKernel.eval κ x) := UMKernel.sFinite_eval κ
    UniversallyMeasurable (fun x ↦
      @erealIntegral Y (universallyMeasurableSpace mY)
        (universalExtension (UMKernel.eval κ x)) (fun y ↦ f (x, y))) ∧
      @erealIntegral (X × Y) (universallyMeasurableSpace (mX.prod mY)) (universalCompProd μ κ) f =
        @erealIntegral X (universallyMeasurableSpace mX) (universalExtension μ)
          (fun x ↦ @erealIntegral Y (universallyMeasurableSpace mY)
            (universalExtension (UMKernel.eval κ x)) (fun y ↦ f (x, y))) := by
  sorry

/-! ### §2.3 The universally measurable Ionescu–Tulcea theorem -/

section UMIonescuTulcea

variable {X : ℕ → Type u} [∀ n, MeasurableSpace (X n)]

/-- §2.3: fiberwise one-step transition measure extending a history `x : Π i : Finset.Iic k, X i`
by `κ k` to `Π i : Finset.Iic (k + 1), X i`. -/
def umStepMeasure (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    (k : ℕ) (x : Π i : Finset.Iic k, X i) :
    Measure (Π i : Finset.Iic (k + 1), X i) :=
  (UMKernel.eval (κ k) x).map (fun y ↦ IicProdIoc k (k + 1) (x, MeasurableEquiv.piSingleton k y))

/-- §2.3: universal measurability of `umStepMeasure κ k`. -/
theorem measurable_umStepMeasure
    (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (k : ℕ) :
    @Measurable (Π i : Finset.Iic k, X i) (Measure (Π i : Finset.Iic (k + 1), X i))
      (universallyMeasurableSpace inferInstance) inferInstance
      (umStepMeasure κ k) := by
  sorry

/-- §2.3: one-step transition extension kernel
`UMKernel (Π i : Finset.Iic k, X i) (Π i : Finset.Iic (k + 1), X i)`. -/
def umStepKernel (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (k : ℕ) :
    UMKernel (Π i : Finset.Iic k, X i) (Π i : Finset.Iic (k + 1), X i) :=
  @Kernel.mk (Π i : Finset.Iic k, X i) (Π i : Finset.Iic (k + 1), X i)
    (universallyMeasurableSpace inferInstance) inferInstance
    (umStepMeasure κ k) (measurable_umStepMeasure κ k)

/-- §2.3: Markov property of `umStepKernel`. -/
theorem isMarkovKernel_umStepKernel
    (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (k : ℕ) :
    IsMarkovKernel (umStepKernel κ k) := by
  sorry

/-- §2.3: finite-horizon partial trajectory kernel for universally measurable Markov kernels `κ`. -/
def umPartialTraj (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (a b : ℕ) :
    UMKernel (Π i : Finset.Iic a, X i) (Π i : Finset.Iic b, X i) :=
  if h : b ≤ a then
    @Kernel.deterministic (Π i : Finset.Iic a, X i) (Π i : Finset.Iic b, X i)
      (universallyMeasurableSpace inferInstance) inferInstance
      (frestrictLe₂ h)
      ((measurable_frestrictLe₂ h).mono (le_universallyMeasurableSpace _) le_rfl)
  else
    @Nat.leRec a (fun b _ ↦
        {η : UMKernel (Π i : Finset.Iic a, X i) (Π i : Finset.Iic b, X i) // IsMarkovKernel η})
      ⟨@Kernel.deterministic _ _ (universallyMeasurableSpace inferInstance) inferInstance id
        (measurable_id'' (le_universallyMeasurableSpace _)), by infer_instance⟩
      (fun k _ η_k ↦
        haveI : IsMarkovKernel η_k.1 := η_k.2
        haveI : IsMarkovKernel (umStepKernel κ k) := isMarkovKernel_umStepKernel κ k
        ⟨UMKernel.umComp (umStepKernel κ k) η_k.1, inferInstance⟩)
      b (Nat.le_of_not_ge h) |>.1

/-- §2.3: projectivity of the finite-horizon laws induced by `umPartialTraj` (Bertsekas–Shreve,
Prop. 7.46, pp. 168–169). -/
theorem isProjectiveMeasureFamily_umPartialTraj
    (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] {a : ℕ} (x₀ : Π i : Finset.Iic a, X i) :
    IsProjectiveMeasureFamily
      (inducedFamily (fun b ↦ UMKernel.eval (umPartialTraj κ a b) x₀)) := by
  sorry

/-- §2.3: projective cylinder content induced by `umPartialTraj`. -/
def umTrajContent (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] {a : ℕ} (x₀ : Π i : Finset.Iic a, X i) :
    AddContent ℝ≥0∞ (measurableCylinders X) :=
  projectiveFamilyContent (isProjectiveMeasureFamily_umPartialTraj κ x₀)

/-- §2.3: σ-subadditivity of `umTrajContent κ x₀` on `measurableCylinders X` (Bertsekas–Shreve,
Prop. 7.46, pp. 168–169). -/
theorem isSigmaSubadditive_umTrajContent
    (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] {a : ℕ} (x₀ : Π i : Finset.Iic a, X i) :
    (umTrajContent κ x₀).IsSigmaSubadditive := by
  sorry

/-- §2.3: Carathéodory trajectory measure fiber `umTrajFun κ a x₀` on `Π n, X n`. -/
def umTrajFun (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (a : ℕ) (x₀ : Π i : Finset.Iic a, X i) :
    Measure (Π n, X n) :=
  (umTrajContent κ x₀).measure isSetSemiring_measurableCylinders
    generateFrom_measurableCylinders.ge (isSigmaSubadditive_umTrajContent κ x₀)

/-- §2.3: universal measurability of `umTrajFun κ a`. -/
theorem measurable_umTrajFun
    (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (a : ℕ) :
    @Measurable (Π i : Finset.Iic a, X i) (Measure (Π n, X n))
      (universallyMeasurableSpace inferInstance) _ (umTrajFun κ a) := by
  sorry

/-- §2.3: universally measurable Ionescu–Tulcea trajectory kernel
`umTraj κ a : UMKernel (Π i : Finset.Iic a, X i) (Π n, X n)` (Bertsekas–Shreve, Prop. 7.46,
pp. 168–169). -/
def umTraj (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (a : ℕ) :
    UMKernel (Π i : Finset.Iic a, X i) (Π n, X n) :=
  @Kernel.mk (Π i : Finset.Iic a, X i) (Π n, X n)
    (universallyMeasurableSpace inferInstance) inferInstance
    (umTrajFun κ a) (measurable_umTrajFun κ a)

/-- §2.3: `umTraj κ a` is a Markov kernel. -/
theorem isMarkovKernel_umTraj
    (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (a : ℕ) :
    IsMarkovKernel (umTraj κ a) := by
  sorry

/-- §2.3: `IsMarkovKernel` instance for `umTraj κ a`. -/
instance instIsMarkovKernelUmTraj
    (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (a : ℕ) :
    IsMarkovKernel (umTraj κ a) :=
  isMarkovKernel_umTraj κ a

/-- §2.3: trajectory probability law on `Π n, X n` induced by `μ₀` and universally measurable
transition kernels `κ` (Bertsekas–Shreve, Prop. 7.46, p. 168). -/
def umTrajMeasure (μ₀ : ProbabilityMeasure (X 0))
    (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] :
    Measure (Π n, X n) :=
  @Measure.bind (X 0) (Π n, X n) (universallyMeasurableSpace inferInstance) inferInstance
    (universalExtension (μ₀ : Measure (X 0)))
    (fun x₀ ↦ UMKernel.eval (umTraj κ 0)
      ((MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i)).symm x₀))

/-- §2.3: prefix marginal consistency of `umTraj` (Bertsekas–Shreve, Prop. 7.46, pp. 168–169). -/
theorem umTraj_map_frestrictLe
    (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (a b : ℕ) (x₀ : Π i : Finset.Iic a, X i) :
    (UMKernel.eval (umTraj κ a) x₀).map (frestrictLe b) =
      UMKernel.eval (umPartialTraj κ a b) x₀ := by
  sorry

/-- §2.3: uniqueness of `umTraj` from its prefix marginals (Bertsekas–Shreve, Prop. 7.46,
pp. 168–169). -/
theorem eq_umTraj (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] {a : ℕ}
    (η : UMKernel (Π i : Finset.Iic a, X i) (Π n, X n))
    (hη : ∀ b x₀, (UMKernel.eval η x₀).map (frestrictLe b) =
      UMKernel.eval (umPartialTraj κ a b) x₀) :
    η = umTraj κ a := by
  sorry

/-- §2.3: `umTrajMeasure μ₀ κ` is a probability measure on `Π n, X n`. -/
theorem isProbabilityMeasure_umTrajMeasure (μ₀ : ProbabilityMeasure (X 0))
    (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] :
    IsProbabilityMeasure (umTrajMeasure μ₀ κ) := by
  sorry

/-- §2.3: on standard Borel spaces `X n`, `umTrajMeasure μ₀ κ` equals `Kernel.trajMeasure μ₀ κ'`
for Borel Markov kernels `κ'` agreeing a.e. with `κ` under each prefix marginal (Bertsekas–Shreve,
Prop. 7.46 and Lem. 7.28). -/
theorem exists_borel_trajMeasure_eq_universalTrajMeasure
    [∀ n, StandardBorelSpace (X n)]
    (μ₀ : ProbabilityMeasure (X 0))
    (κ : (n : ℕ) → UMKernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] :
    ∃ (κ' : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1))),
      (∀ n, IsMarkovKernel (κ' n)) ∧
      ∀ (h : ∀ n, IsMarkovKernel (κ' n)),
        letI := h
        umTrajMeasure μ₀ κ = Kernel.trajMeasure (μ₀ : Measure (X 0)) κ' ∧
        ∀ n, (fun x ↦ UMKernel.eval (κ n) x) =ᵐ[(umTrajMeasure μ₀ κ).map (frestrictLe n)]
          (fun x ↦ κ' n x) := by
  sorry

end UMIonescuTulcea

end Layer2

/-! ## Layer 3: Lower and upper semianalytic functions -/

section Layer3

/-! ### §3.1 Lower and upper semianalytic functions and lattice-algebraic closure -/

/-- §3.1: descriptive-set-theoretic lower semianalyticity of `f : X → EReal`, defined by analyticity
of all strict real sublevel sets (Bertsekas–Shreve, Def. 7.21, p. 177). -/
def IsLowerSemianalytic {X : Type u} [TopologicalSpace X] (f : X → EReal) : Prop :=
  ∀ c : ℝ, AnalyticSet {x : X | f x < (c : EReal)}

/-- §3.1: descriptive-set-theoretic upper semianalyticity of `f : X → EReal`, defined by analyticity
of all strict real superlevel sets (Bertsekas–Shreve, §7.7, p. 177). -/
def IsUpperSemianalytic {X : Type u} [TopologicalSpace X] (f : X → EReal) : Prop :=
  ∀ c : ℝ, AnalyticSet {x : X | (c : EReal) < f x}

/-- §3.1: negation exchanges upper and lower semianalyticity. -/
theorem isUpperSemianalytic_iff_isLowerSemianalytic_neg {X : Type u} [TopologicalSpace X]
    {f : X → EReal} :
    IsUpperSemianalytic f ↔ IsLowerSemianalytic (-f) := by
  constructor
  · intro hf c
    have heq : {x : X | (-f) x < (c : EReal)} = {x : X | ((-c : ℝ) : EReal) < f x} := by
      ext x
      simp only [mem_ofPred_eq, Pi.neg_apply, EReal.coe_neg, EReal.neg_lt_comm]
    rw [heq]
    exact hf (-c)
  · intro hf c
    have heq : {x : X | (c : EReal) < f x} = {x : X | (-f) x < ((-c : ℝ) : EReal)} := by
      ext x
      simp only [mem_ofPred_eq, Pi.neg_apply, EReal.coe_neg, EReal.lt_neg_comm, neg_neg]
    rw [heq]
    exact hf (-c)

/-- §3.1: non-strict sublevel characterization of `IsLowerSemianalytic` on any Hausdorff space
(Bertsekas–Shreve, Lem. 7.30(1), p. 177). -/
theorem isLowerSemianalytic_iff_forall_le {X : Type u} [TopologicalSpace X] [T2Space X]
    {f : X → EReal} :
    IsLowerSemianalytic f ↔ ∀ c : ℝ, AnalyticSet {x : X | f x ≤ (c : EReal)} := by
  sorry

/-- §3.1: on a Polish space `X`, `IsLowerSemianalytic f` is equivalent to analyticity of the strict
epigraph `{(x, c) : X × ℝ | f x < (c : EReal)}`. -/
theorem isLowerSemianalytic_iff_analyticSet_epigraph {X : Type u}
    [TopologicalSpace X] [PolishSpace X] {f : X → EReal} :
    IsLowerSemianalytic f ↔ AnalyticSet {p : X × ℝ | f p.1 < (p.2 : EReal)} := by
  sorry

/-- §3.1: on a Polish space `X`, `A` is analytic iff `-1_A` is lower semianalytic. -/
theorem isLowerSemianalytic_neg_indicator_iff {X : Type u}
    [TopologicalSpace X] [PolishSpace X] {A : Set X} :
    IsLowerSemianalytic (fun x ↦ @ite _ (x ∈ A) (Classical.propDecidable _) (-1 : EReal) 0) ↔
      AnalyticSet A := by
  sorry

/-- §3.1: on a Polish Borel space, every Borel measurable `f : X → EReal` is lower semianalytic. -/
theorem Measurable.isLowerSemianalytic {X : Type u}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → EReal} (hf : Measurable f) :
    IsLowerSemianalytic f :=
  fun _ ↦ (hf measurableSet_Iio).analyticSet

/-- §3.1: on a Polish space, every lower semicontinuous `f : X → EReal` is lower semianalytic. -/
theorem LowerSemicontinuous.isLowerSemianalytic {X : Type u}
    [TopologicalSpace X] [PolishSpace X] {f : X → EReal} (hf : LowerSemicontinuous f) :
    IsLowerSemianalytic f := by
  borelize X
  exact Measurable.isLowerSemianalytic hf.measurable

/-- §3.1: on a Hausdorff space with measurable open sets, a function that is both lower and upper
semianalytic is measurable. -/
theorem measurable_of_isLowerSemianalytic_of_isUpperSemianalytic {X : Type u}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {f : X → EReal} (hl : IsLowerSemianalytic f) (hu : IsUpperSemianalytic f) :
    Measurable f := by
  sorry

/-- §3.1: on a Polish Borel space, `f : X → EReal` is both lower and upper semianalytic iff `f` is
Borel measurable (Bertsekas–Shreve, Lem. 7.30(2), p. 177). -/
theorem isLowerSemianalytic_and_isUpperSemianalytic_iff_measurable {X : Type u}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → EReal} :
    IsLowerSemianalytic f ∧ IsUpperSemianalytic f ↔ Measurable f := by
  sorry

/-- §3.1: every lower semianalytic function is measurable for `analyticSigmaAlgebra X`
(Bertsekas–Shreve, Lem. 7.30(2), p. 177). -/
theorem IsLowerSemianalytic.measurable_analyticSigmaAlgebra {X : Type u}
    [TopologicalSpace X] {f : X → EReal} (hf : IsLowerSemianalytic f) :
    @Measurable X EReal (analyticSigmaAlgebra X) _ f := by
  sorry

/-- §3.1: every lower semianalytic function on a Hausdorff space with measurable open sets is
`UniversallyMeasurable` (Bertsekas–Shreve, Lem. 7.30(2), p. 177). -/
theorem IsLowerSemianalytic.universallyMeasurable {X : Type u}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {f : X → EReal} (hf : IsLowerSemianalytic f) :
    UniversallyMeasurable f :=
  hf.measurable_analyticSigmaAlgebra.mono
    (analyticSigmaAlgebra_le_universallyMeasurableSpace X) le_rfl

/-- §3.1: countable infimum closure of `IsLowerSemianalytic` on Polish spaces (Bertsekas–Shreve,
Lem. 7.30(2), p. 177). -/
theorem IsLowerSemianalytic.iInf {X : Type u} {ι : Sort v} [TopologicalSpace X] [PolishSpace X]
    [Countable ι] {f : ι → X → EReal} (hf : ∀ i, IsLowerSemianalytic (f i)) :
    IsLowerSemianalytic (fun x ↦ ⨅ i, f i x) := by
  sorry

/-- §3.1: countable supremum closure of `IsLowerSemianalytic` on Polish spaces (Bertsekas–Shreve,
Lem. 7.30(2), p. 177). -/
theorem IsLowerSemianalytic.iSup {X : Type u} {ι : Sort v} [TopologicalSpace X] [PolishSpace X]
    [Countable ι] {f : ι → X → EReal} (hf : ∀ i, IsLowerSemianalytic (f i)) :
    IsLowerSemianalytic (fun x ↦ ⨆ i, f i x) := by
  sorry

/-- §3.1: closure of `IsLowerSemianalytic` under `EReal` addition on Polish spaces
(Bertsekas–Shreve, Lem. 7.30(4), p. 178). -/
theorem IsLowerSemianalytic.add {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {f g : X → EReal} (hf : IsLowerSemianalytic f) (hg : IsLowerSemianalytic g) :
    IsLowerSemianalytic (f + g) := by
  sorry

/-- §3.1: closure of `IsLowerSemianalytic` under `erealUpperAdd` on Polish spaces
(Bertsekas–Shreve, Lem. 7.30(4), p. 178). -/
theorem isLowerSemianalytic_erealUpperAdd {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {f g : X → EReal} (hf : IsLowerSemianalytic f) (hg : IsLowerSemianalytic g) :
    IsLowerSemianalytic (fun x ↦ erealUpperAdd (f x) (g x)) := by
  sorry

/-- §3.1: closure of `IsLowerSemianalytic` under nonnegative real scaling on Polish spaces
(Bertsekas–Shreve, Lem. 7.30(4), p. 178). -/
theorem IsLowerSemianalytic.const_mul_of_nonneg {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {f : X → EReal} (hf : IsLowerSemianalytic f) {a : ℝ} (ha : 0 ≤ a) :
    IsLowerSemianalytic (fun x ↦ (a : EReal) * f x) := by
  sorry

/-- §3.1: precomposition of a lower semianalytic function with a Borel measurable map between
Polish Borel spaces is lower semianalytic (Bertsekas–Shreve, Lem. 7.30(3), p. 178). -/
theorem IsLowerSemianalytic.comp_measurable {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : Y → EReal} (hf : IsLowerSemianalytic f) {g : X → Y} (hg : Measurable g) :
    IsLowerSemianalytic (f ∘ g) := by
  sorry

/-! ### §3.2 Partial infimum and supremum theorems over analytic domains -/

/-- §3.2: partial infimum `inf {f(x, y) | (x, y) ∈ D}` over the vertical section `D_x`, taking `⊤`
when `D_x` is empty. -/
def partialInf {X : Type u} {Y : Type v} (D : Set (X × Y)) (f : X × Y → EReal) (x : X) : EReal :=
  ⨅ y : Y, ⨅ (_ : (x, y) ∈ D), f (x, y)

/-- §3.2: partial supremum `sup {f(x, y) | (x, y) ∈ D}` over the vertical section `D_x`, taking `⊥`
when `D_x` is empty. -/
def partialSup {X : Type u} {Y : Type v} (D : Set (X × Y)) (f : X × Y → EReal) (x : X) : EReal :=
  ⨆ y : Y, ⨆ (_ : (x, y) ∈ D), f (x, y)

/-- §3.2: restricted-domain partial infimum theorem on Hausdorff spaces (Bertsekas–Shreve,
Prop. 7.47, p. 179). -/
theorem isLowerSemianalytic_partialInf_of_inter {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    {D : Set (X × Y)} (hD : AnalyticSet D) {f : X × Y → EReal}
    (hf : ∀ c : ℝ, AnalyticSet (D ∩ {z : X × Y | f z < (c : EReal)})) :
    IsLowerSemianalytic (partialInf D f) := by
  sorry

/-- §3.2: partial infimum theorem for lower semianalytic functions on analytic domains
(Bertsekas–Shreve, Prop. 7.47, p. 179). -/
theorem isLowerSemianalytic_partialInf {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    {D : Set (X × Y)} (hD : AnalyticSet D)
    {f : X × Y → EReal} (hf : IsLowerSemianalytic f) :
    IsLowerSemianalytic (partialInf D f) :=
  isLowerSemianalytic_partialInf_of_inter hD fun c ↦ hD.inter (hf c)

/-- §3.2: dual partial supremum theorem for upper semianalytic functions on analytic domains. -/
theorem isUpperSemianalytic_partialSup {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    {D : Set (X × Y)} (hD : AnalyticSet D)
    {f : X × Y → EReal} (hf : IsUpperSemianalytic f) :
    IsUpperSemianalytic (partialSup D f) := by
  sorry

/-! ### §3.3 Analyticity of measure evaluation sets and the kernel integration theorem -/

/-- §3.3: analyticity of strict measure superlevel sets `{P | r < P A}` for analytic `A`
(Bertsekas–Shreve, Prop. 7.43, p. 166; Kechris, Thm. 29.26, p. 232). -/
theorem AnalyticSet.analyticSet_setOf_probabilityMeasure_lt {Y : Type u}
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {A : Set Y} (hA : AnalyticSet A) (r : ℝ≥0∞) :
    AnalyticSet {P : ProbabilityMeasure Y | r < (P : Measure Y) A} := by
  sorry

/-- §3.3: analyticity of non-strict measure superlevel sets `{P | r ≤ P A}` for analytic `A`
(Bertsekas–Shreve, Prop. 7.43, p. 166). -/
theorem AnalyticSet.analyticSet_setOf_probabilityMeasure_le {Y : Type u}
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {A : Set Y} (hA : AnalyticSet A) (r : ℝ≥0∞) :
    AnalyticSet {P : ProbabilityMeasure Y | r ≤ (P : Measure Y) A} := by
  sorry

/-- §3.3: parametric analyticity of `{(x, P) | r < P (A_x)}` for analytic `A ⊆ X × Y`
(Bertsekas–Shreve, Props. 7.43 and 7.48). -/
theorem AnalyticSet.analyticSet_setOf_fiber_probabilityMeasure_lt {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {A : Set (X × Y)} (hA : AnalyticSet A) (r : ℝ≥0∞) :
    AnalyticSet {p : X × ProbabilityMeasure Y |
      r < (p.2 : Measure Y) (Prod.mk p.1 ⁻¹' A)} := by
  sorry

/-- §3.3: upper semianalyticity of `(x, P) ↦ ((P (A_x) : ℝ≥0∞) : EReal)` for analytic `A ⊆ X × Y`. -/
theorem AnalyticSet.isUpperSemianalytic_probabilityMeasure_apply {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {A : Set (X × Y)} (hA : AnalyticSet A) :
    IsUpperSemianalytic (fun p : X × ProbabilityMeasure Y ↦
      (((p.2 : Measure Y) (Prod.mk p.1 ⁻¹' A) : ℝ≥0∞) : EReal)) := by
  sorry

/-- §3.3: measure integration theorem for lower semianalytic `f : X × Y → EReal`
(Bertsekas–Shreve, Prop. 7.48, p. 180). -/
theorem IsLowerSemianalytic.erealIntegral_probabilityMeasure_prod {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X × Y → EReal} (hf : IsLowerSemianalytic f) :
    IsLowerSemianalytic (fun p : X × ProbabilityMeasure Y ↦
      erealIntegral (p.2 : Measure Y) (fun y ↦ f (p.1, y))) := by
  sorry

/-- §3.3: Borel Markov-kernel integration preserves lower semianalyticity (Bertsekas–Shreve,
Prop. 7.48, p. 180). -/
theorem IsLowerSemianalytic.erealIntegral_kernel {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X × Y → EReal} (hf : IsLowerSemianalytic f)
    (q : Kernel X Y) [IsMarkovKernel q] :
    IsLowerSemianalytic (fun x ↦ erealIntegral (q x) (fun y ↦ f (x, y))) := by
  sorry

/-- §3.3: Borel Markov-kernel integration preserves upper semianalyticity for functions bounded
above by a real constant. -/
theorem IsUpperSemianalytic.erealIntegral_kernel_of_bddAbove {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X × Y → EReal} (hf : IsUpperSemianalytic f)
    {M : ℝ} (hM : ∀ z, f z ≤ (M : EReal))
    (q : Kernel X Y) [IsMarkovKernel q] :
    IsUpperSemianalytic (fun x ↦ erealIntegral (q x) (fun y ↦ f (x, y))) := by
  sorry

/-- §3.3: Borel Markov-kernel `lintegral` preserves both lower and upper semianalyticity of
`ℝ≥0∞`-valued functions. -/
theorem isLowerSemianalytic_and_isUpperSemianalytic_kernel_lintegral {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (q : Kernel X Y) [IsMarkovKernel q] {f : X × Y → ℝ≥0∞} :
    (IsLowerSemianalytic (fun z ↦ (f z : EReal)) →
        IsLowerSemianalytic (fun x ↦ (∫⁻ y, f (x, y) ∂(q x) : EReal))) ∧
      (IsUpperSemianalytic (fun z ↦ (f z : EReal)) →
        IsUpperSemianalytic (fun x ↦ (∫⁻ y, f (x, y) ∂(q x) : EReal))) := by
  sorry

end Layer3

/-! ## Layer 4: Measurable selection theorems for optimization and stochastic control -/

section Layer4

/-! ### §4.1 Semianalytic `ε`-optimal and exact universally measurable selection and Bellman
operators -/

/-- §4.1: attainment locus `{x | ∃ y, (x, y) ∈ D ∧ f (x, y) = partialInf D f x}` of the partial
infimum (Bertsekas–Shreve, Prop. 7.50(b), p. 184). -/
def attainmentSet {X : Type u} {Y : Type v} (D : Set (X × Y)) (f : X × Y → EReal) : Set X :=
  {x : X | ∃ y : Y, (x, y) ∈ D ∧ f (x, y) = partialInf D f x}

/-- §4.1: one-step discounted Bellman infimum operator on state-action spaces `(X, A)`
(Bertsekas–Shreve, Ch. 8, §8.2). -/
def bellmanInf {X : Type u} {A : Type v} [MeasurableSpace X] [MeasurableSpace A]
    (D : Set (X × A)) (q : Kernel (X × A) X) (c : X × A → EReal) (α : ℝ)
    (J : X → EReal) (x : X) : EReal :=
  partialInf D (fun xa ↦ erealUpperAdd (c xa) ((α : EReal) * erealIntegral (q xa) J)) x

/-- §4.1: `analyticSigmaAlgebra X`-measurable `ε`-optimal selection for lower semianalytic
objectives on analytic domains, with Borel fallback `b` where `partialInf D f = ⊥`
(Bertsekas–Shreve, Prop. 7.50(a), pp. 184–185). -/
theorem IsLowerSemianalytic.exists_analyticSigmaAlgebra_measurable_eps_optimal
    {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    {D : Set (X × Y)} (hD : AnalyticSet D)
    {f : X × Y → EReal} (hf : IsLowerSemianalytic f)
    {ε : ℝ} (hε : 0 < ε) {b : X → ℝ} (hb : Measurable b) :
    ∃ g : X → Y, @Measurable X Y (analyticSigmaAlgebra X) _ g ∧
      ∀ x ∈ Prod.fst '' D, (x, g x) ∈ D ∧
        (partialInf D f x ≠ ⊥ → f (x, g x) ≤ partialInf D f x + (ε : EReal)) ∧
        (partialInf D f x = ⊥ → f (x, g x) ≤ (b x : EReal)) := by
  sorry

/-- §4.1: the attainment set `attainmentSet D f` of a lower semianalytic function on an analytic
domain is universally measurable (Bertsekas–Shreve, Prop. 7.50(b), p. 185). -/
theorem IsLowerSemianalytic.universallyMeasurableSet_attainmentSet {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {D : Set (X × Y)} (hD : AnalyticSet D)
    {f : X × Y → EReal} (hf : IsLowerSemianalytic f) :
    UniversallyMeasurableSet (attainmentSet D f) := by
  sorry

/-- §4.1: universally measurable selection attaining `partialInf D f` on `attainmentSet D f` and
satisfying `ε`-optimality with fallback `b` on `Prod.fst '' D` (Bertsekas–Shreve, Prop. 7.50(b),
pp. 184–186). -/
theorem IsLowerSemianalytic.exists_universallyMeasurable_exact_on_attainmentSet
    {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    {D : Set (X × Y)} (hD : AnalyticSet D)
    {f : X × Y → EReal} (hf : IsLowerSemianalytic f)
    {ε : ℝ} (hε : 0 < ε) {b : X → ℝ} (hb : Measurable b) :
    ∃ g : X → Y, UniversallyMeasurable g ∧
      (∀ x ∈ Prod.fst '' D, (x, g x) ∈ D) ∧
      (∀ x ∈ attainmentSet D f, f (x, g x) = partialInf D f x) ∧
      (∀ x ∈ Prod.fst '' D,
        (partialInf D f x ≠ ⊥ → f (x, g x) ≤ partialInf D f x + (ε : EReal)) ∧
        (partialInf D f x = ⊥ → f (x, g x) ≤ (b x : EReal))) := by
  sorry

/-- §4.1: one-step Polish semianalytic Bellman preservation and universally measurable policy
selection for `α ≥ 0` (Bertsekas–Shreve, Ch. 8, §8.2). -/
theorem IsLowerSemianalytic.bellmanInf_and_exists_policy {X : Type u} {A : Type v}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    {D : Set (X × A)} (hD : AnalyticSet D)
    (q : Kernel (X × A) X) [IsMarkovKernel q]
    {c : X × A → EReal} (hc : IsLowerSemianalytic c)
    {α : ℝ} (hα : 0 ≤ α)
    {J : X → EReal} (hJ : IsLowerSemianalytic J)
    {ε : ℝ} (hε : 0 < ε) {b : X → ℝ} (hb : Measurable b) :
    IsLowerSemianalytic (bellmanInf D q c α J) ∧
      ∃ π : X → A, UniversallyMeasurable π ∧
        ∀ x ∈ Prod.fst '' D, (x, π x) ∈ D ∧
          ((∃ a, (x, a) ∈ D ∧
              erealUpperAdd (c (x, a)) ((α : EReal) * erealIntegral (q (x, a)) J) =
                bellmanInf D q c α J x) →
            erealUpperAdd (c (x, π x)) ((α : EReal) * erealIntegral (q (x, π x)) J) =
              bellmanInf D q c α J x) ∧
          (bellmanInf D q c α J x ≠ ⊥ →
            erealUpperAdd (c (x, π x)) ((α : EReal) * erealIntegral (q (x, π x)) J) ≤
              bellmanInf D q c α J x + (ε : EReal)) ∧
          (bellmanInf D q c α J x = ⊥ →
            erealUpperAdd (c (x, π x)) ((α : EReal) * erealIntegral (q (x, π x)) J) ≤
              (b x : EReal)) := by
  sorry

/-! ### §4.2 Exact and `ε`-optimal Borel selection under semicontinuity and inf-compactness -/

/-- §4.2: `K`-inf-compactness of `f : X × Y → EReal` on `D ⊆ X × Y`: compact sublevel slices over
compact `K ⊆ X` (Feinberg–Kasyanov–Zadoianchuk, Thm. 2.1; Bertsekas–Shreve, Prop. 7.33). -/
def IsInfCompact {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (D : Set (X × Y)) (f : X × Y → EReal) : Prop :=
  ∀ (K : Set X), IsCompact K → ∀ c : ℝ,
    IsCompact {p : X × Y | p ∈ D ∧ p.1 ∈ K ∧ f p ≤ (c : EReal)}

/-- §4.2: lower semicontinuity of `partialInf D f` and exact Borel minimizer under
`IsInfCompact D f` with finite fiberwise infima (Feinberg–Kasyanov–Zadoianchuk, Thm. 2.1;
Bertsekas–Shreve, Prop. 7.33). -/
theorem IsInfCompact.exists_measurable_minimizer {X : Type u} {Y : Type v}
    [TopologicalSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {D : Set (X × Y)} {f : X × Y → EReal} (hinf : IsInfCompact D f)
    (hlt : ∀ x, ∃ y, (x, y) ∈ D ∧ f (x, y) < ⊤) :
    LowerSemicontinuous (partialInf D f) ∧
      ∃ g : X → Y, Measurable g ∧ ∀ x, (x, g x) ∈ D ∧ f (x, g x) = partialInf D f x := by
  sorry

/-- §4.2: lower semicontinuity of `partialInf D f` and exact Borel minimizer for closed `D` and
lower semicontinuous `f` on a compact Polish action space (Bertsekas–Shreve, Prop. 7.33,
pp. 153–154). -/
theorem LowerSemicontinuous.exists_measurable_minimizer_of_compactSpace {X : Type u} {Y : Type v}
    [TopologicalSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {D : Set (X × Y)} (hD : IsClosed D) (hne : ∀ x, ∃ y, (x, y) ∈ D)
    {f : X × Y → EReal} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (partialInf D f) ∧
      ∃ g : X → Y, Measurable g ∧ ∀ x, (x, g x) ∈ D ∧ f (x, g x) = partialInf D f x := by
  sorry

/-- §4.2: global upper semicontinuity of `partialInf D f` and `ε`-optimal Borel selection for open
`D` and upper semicontinuous `f` (Bertsekas–Shreve, Prop. 7.34, p. 155). -/
theorem UpperSemicontinuous.exists_measurable_eps_optimal_of_isOpen {X : Type u} {Y : Type v}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MetrizableSpace Y] [SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty Y] {D : Set (X × Y)} (hD : IsOpen D)
    {f : X × Y → EReal} (hf : UpperSemicontinuous f)
    {ε : ℝ} (hε : 0 < ε) {b : X → ℝ} (hb : Measurable b) :
    UpperSemicontinuous (partialInf D f) ∧
      ∃ g : X → Y, Measurable g ∧
        ∀ x ∈ Prod.fst '' D,
          (x, g x) ∈ D ∧
          (partialInf D f x ≠ ⊥ → f (x, g x) ≤ partialInf D f x + (ε : EReal)) ∧
          (partialInf D f x = ⊥ → f (x, g x) ≤ (b x : EReal)) := by
  sorry

/-! ### §4.3 Universal Sainte-Beuve–Aumann measurable selection and Castaing representations -/

/-- §4.3: universal measurability of the first projection of a measurable subset of `Ω × Y` with
standard Borel `Y` (Sainte-Beuve, Thm. 4, p. 121; Cohn, Prop. 8.4.4). -/
theorem MeasurableSet.universallyMeasurableSet_image_fst {Ω : Type u} {Y : Type v}
    [MeasurableSpace Ω] [MeasurableSpace Y] [StandardBorelSpace Y]
    {S : Set (Ω × Y)} (hS : MeasurableSet S) :
    UniversallyMeasurableSet (Prod.fst '' S) := by
  sorry

/-- §4.3: universal Sainte-Beuve measurable selection on an arbitrary measurable space `(Ω, mΩ)`
with nonempty standard Borel target `Y` (Sainte-Beuve, Thm. 3, p. 119; Castaing–Valadier,
Thm. III.22, p. 74). -/
theorem MeasurableSet.exists_universallyMeasurable_mem {Ω : Type u} {Y : Type v}
    [MeasurableSpace Ω] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {S : Set (Ω × Y)} (hS : MeasurableSet S) :
    ∃ g : Ω → Y, UniversallyMeasurable g ∧ ∀ ω ∈ Prod.fst '' S, (ω, g ω) ∈ S := by
  sorry

/-- §4.3: universal Castaing representation for a nonempty closed-valued correspondence with
product-measurable graph (Castaing–Valadier, Thms. III.9 and III.22). -/
theorem exists_universallyMeasurable_castaing_representation {Ω : Type u} {Y : Type v}
    [MeasurableSpace Ω] [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    {Γ : Ω → Set Y} (hclosed : ∀ ω, IsClosed (Γ ω)) (hne : ∀ ω, (Γ ω).Nonempty)
    (hgraph : MeasurableSet {p : Ω × Y | p.2 ∈ Γ p.1}) :
    ∃ φ : ℕ → Ω → Y, (∀ n, UniversallyMeasurable (φ n)) ∧
      (∀ n ω, φ n ω ∈ Γ ω) ∧ ∀ ω, closure (Set.range fun n ↦ φ n ω) = Γ ω := by
  sorry

/-- §4.3: Aumann `μ`-a.e. measurable selection for an s-finite measure `μ` and nonempty standard
Borel target `Y` (Cohn, Thm. 8.5.3, p. 277; Castaing–Valadier, Thm. III.22, p. 74). -/
theorem MeasurableSet.exists_measurable_ae_mem {Ω : Type u} {Y : Type v}
    [MeasurableSpace Ω] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure Ω) [SFinite μ]
    {S : Set (Ω × Y)} (hS : MeasurableSet S) :
    ∃ g : Ω → Y, Measurable g ∧ ∀ᵐ ω ∂μ, ω ∈ Prod.fst '' S → (ω, g ω) ∈ S := by
  sorry

/-- §4.3: exact measurable projection and selection on a complete s-finite measure space. -/
theorem MeasurableSet.exists_measurable_mem_of_isComplete {Ω : Type u} {Y : Type v}
    [MeasurableSpace Ω] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure Ω) [SFinite μ] [μ.IsComplete]
    {S : Set (Ω × Y)} (hS : MeasurableSet S) :
    MeasurableSet (Prod.fst '' S) ∧
      ∃ g : Ω → Y, Measurable g ∧ ∀ ω ∈ Prod.fst '' S, (ω, g ω) ∈ S := by
  sorry

end Layer4

/-! ## Layer 5: Lusin, Suslin, and Blackwell spaces -/

section Layer5

/-! ### §5.1 Topological Lusin and Suslin spaces -/

/-- §5.1: topological Suslin space: Hausdorff with `AnalyticSet univ` (Dellacherie–Meyer, Ch. III,
Def. 16, p. 58). -/
class IsSuslinTopSpace (X : Type u) [TopologicalSpace X] : Prop where
  toT2Space : T2Space X
  analyticSet_univ : AnalyticSet (Set.univ : Set X)

/-- §5.1: topological Lusin space: Hausdorff and admitting a finer Polish topology
(Dellacherie–Meyer, Ch. III, Def. 16, p. 58). -/
class IsLusinTopSpace (X : Type u) [τ : TopologicalSpace X] : Prop where
  toT2Space : T2Space X
  exists_polish_le : ∃ τ' : TopologicalSpace X, τ' ≤ τ ∧ @PolishSpace X τ'

attribute [instance 150] IsSuslinTopSpace.toT2Space
attribute [instance 100] IsLusinTopSpace.toT2Space

/-- §5.1: every Polish space is a topological Lusin space. -/
instance PolishSpace.instIsLusinTopSpace {X : Type u} [τ : TopologicalSpace X] [PolishSpace X] :
    IsLusinTopSpace X :=
  ⟨inferInstance, τ, le_rfl, inferInstance⟩

/-- §5.1: every topological Lusin space is a topological Suslin space. -/
theorem isSuslinTopSpace_of_isLusinTopSpace (X : Type u)
    [TopologicalSpace X] [IsLusinTopSpace X] :
    IsSuslinTopSpace X := by
  sorry

/-- §5.1: `IsSuslinTopSpace` instance for `IsLusinTopSpace`. -/
instance IsLusinTopSpace.instIsSuslinTopSpace {X : Type u}
    [TopologicalSpace X] [IsLusinTopSpace X] :
    IsSuslinTopSpace X :=
  isSuslinTopSpace_of_isLusinTopSpace X

/-- §5.1: a subset `A` of a Hausdorff space `Y` is `AnalyticSet A` iff the subspace `A` is
`IsSuslinTopSpace A` (Dellacherie–Meyer, Ch. III, §§16–20). -/
theorem isSuslinTopSpace_subtype_iff_analyticSet {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    {A : Set Y} :
    IsSuslinTopSpace A ↔ AnalyticSet A := by
  sorry

/-- §5.1: every topological Lusin Borel space is a `StandardBorelSpace` (Dellacherie–Meyer,
Ch. III, Thm. 18, p. 59; Bogachev, Vol. II, Thm. 6.7.4). -/
theorem IsLusinTopSpace.standardBorelSpace (X : Type u)
    [TopologicalSpace X] [IsLusinTopSpace X] [MeasurableSpace X] [BorelSpace X] :
    StandardBorelSpace X := by
  sorry

/-- §5.1: a measurable space admits a compatible Lusin topology iff it is a `StandardBorelSpace`
(Dellacherie–Meyer, Ch. III, Thm. 18 and §20, pp. 59–60). -/
theorem exists_isLusinTopSpace_borelSpace_iff_standardBorelSpace (X : Type u) [MeasurableSpace X] :
    (∃ _ : TopologicalSpace X, BorelSpace X ∧ IsLusinTopSpace X) ↔ StandardBorelSpace X := by
  refine ⟨fun ⟨τ, hB, hL⟩ ↦ @IsLusinTopSpace.standardBorelSpace X τ hL _ hB, fun h ↦ ?_⟩
  obtain ⟨τ, hB, hP⟩ := h.polish
  exact ⟨τ, hB, @PolishSpace.instIsLusinTopSpace X τ hP⟩

/-- §5.1: every topological Suslin Borel space is countably separated, and every finite Borel
measure on it is inner regular by compact sets (Dellacherie–Meyer, Ch. III, Thms. 18–20). -/
theorem countablySeparated_and_innerRegular_of_isSuslinTopSpace (X : Type u)
    [TopologicalSpace X] [IsSuslinTopSpace X] [MeasurableSpace X] [BorelSpace X] :
    CountablySeparated X ∧
      ∀ (μ : Measure X) [IsFiniteMeasure μ], μ.InnerRegularCompactLTTop := by
  sorry

/-- §5.1: continuous Hausdorff surjections preserve `IsSuslinTopSpace` and continuous Hausdorff
bijections preserve `IsLusinTopSpace`. -/
theorem isSuslinTopSpace_and_isLusinTopSpace_image {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) :
    (IsSuslinTopSpace X → Surjective f → IsSuslinTopSpace Y) ∧
      (IsLusinTopSpace X → Bijective f → IsLusinTopSpace Y) := by
  sorry

/-- §5.1: analytic graph theorem between topological Suslin Borel spaces (Dellacherie–Meyer,
Ch. III, Thm. 21). -/
theorem analyticSet_graph_iff_measurable_of_isSuslinTopSpace {X : Type u} {Y : Type v}
    [TopologicalSpace X] [IsSuslinTopSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [IsSuslinTopSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} :
    AnalyticSet {p : X × Y | p.2 = f p.1} ↔ Measurable f := by
  sorry

/-! ### §5.2 Analytic measurable spaces and Souslin image preservation -/

/-- §5.2: analytic (Suslin) measurable space: countably separated and either empty or a measurable
surjective image of `ℕ → ℕ` (Cohn, §8.6, p. 281; Dellacherie–Meyer, Ch. III, Def. 20, p. 60). -/
class AnalyticMeasurableSpace (X : Type u) [MeasurableSpace X] : Prop where
  countablySeparated : CountablySeparated X
  exists_surjective : IsEmpty X ∨ ∃ f : (ℕ → ℕ) → X, Measurable f ∧ Surjective f

attribute [instance] AnalyticMeasurableSpace.countablySeparated

/-- §5.2: a measurable space is `AnalyticMeasurableSpace` iff it is measurably isomorphic to an
analytic subset of `ℕ → Bool` (Cohn, §8.6, p. 281). -/
theorem analyticMeasurableSpace_iff_exists_measurableEquiv_analyticSet (X : Type u)
    [MeasurableSpace X] :
    AnalyticMeasurableSpace X ↔
      ∃ (A : Set (ℕ → Bool)), AnalyticSet A ∧ Nonempty (X ≃ᵐ A) := by
  sorry

/-- §5.2: a measurable space is `AnalyticMeasurableSpace` iff it arises as the Borel σ-algebra of a
compatible topological Suslin space (Dellacherie–Meyer, Ch. III, Def. 20 and Thms. 21–22,
pp. 60–61). -/
theorem analyticMeasurableSpace_iff_exists_isSuslinTopSpace (X : Type u) [MeasurableSpace X] :
    AnalyticMeasurableSpace X ↔ ∃ _ : TopologicalSpace X, BorelSpace X ∧ IsSuslinTopSpace X := by
  sorry

/-- §5.2: every topological Suslin Borel space is an `AnalyticMeasurableSpace`. -/
theorem analyticMeasurableSpace_of_isSuslinTopSpace (X : Type u)
    [TopologicalSpace X] [IsSuslinTopSpace X] [MeasurableSpace X] [BorelSpace X] :
    AnalyticMeasurableSpace X := by
  sorry

/-- §5.2: `AnalyticMeasurableSpace` instance for topological Suslin Borel spaces. -/
instance (priority := 150) IsSuslinTopSpace.instAnalyticMeasurableSpace {X : Type u}
    [TopologicalSpace X] [IsSuslinTopSpace X] [MeasurableSpace X] [BorelSpace X] :
    AnalyticMeasurableSpace X :=
  analyticMeasurableSpace_of_isSuslinTopSpace X

/-- §5.2: every `StandardBorelSpace` is an `AnalyticMeasurableSpace`. -/
theorem analyticMeasurableSpace_of_standardBorelSpace (X : Type u)
    [MeasurableSpace X] [StandardBorelSpace X] :
    AnalyticMeasurableSpace X := by
  sorry

/-- §5.2: `AnalyticMeasurableSpace` instance for `StandardBorelSpace`. -/
instance (priority := 100) StandardBorelSpace.instAnalyticMeasurableSpace {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] :
    AnalyticMeasurableSpace X :=
  analyticMeasurableSpace_of_standardBorelSpace X

/-- §5.2: every `AnalyticMeasurableSpace` is countably generated and separates points (Cohn, §8.6). -/
theorem AnalyticMeasurableSpace.countablyGenerated_and_separatesPoints (X : Type u)
    [MeasurableSpace X] [AnalyticMeasurableSpace X] :
    CountablyGenerated X ∧ SeparatesPoints X := by
  sorry

/-- §5.2: binary products of `AnalyticMeasurableSpace`s are `AnalyticMeasurableSpace`, universe-polymorphic
across factors (Cohn, §8.6). -/
theorem AnalyticMeasurableSpace.prod (X : Type u) (Y : Type v)
    [MeasurableSpace X] [AnalyticMeasurableSpace X]
    [MeasurableSpace Y] [AnalyticMeasurableSpace Y] :
    AnalyticMeasurableSpace (X × Y) := by
  sorry

/-- §5.2: Souslin image preservation: any countably separated measurable surjective image of an
`AnalyticMeasurableSpace` is `AnalyticMeasurableSpace` (Cohn, §8.6; Dellacherie–Meyer, Ch. III,
Thms. 21–22, pp. 60–61). -/
theorem AnalyticMeasurableSpace.of_measurable_surjective {X : Type u} {Y : Type v}
    [MeasurableSpace X] [AnalyticMeasurableSpace X]
    [MeasurableSpace Y] [CountablySeparated Y]
    {f : X → Y} (hf : Measurable f) (hsurj : Surjective f) :
    AnalyticMeasurableSpace Y := by
  sorry

/-- §5.2: universal Sainte-Beuve selection for nonempty `AnalyticMeasurableSpace` targets
(Sainte-Beuve, Thm. 3, p. 119). -/
theorem exists_universallyMeasurable_selection_of_analyticMeasurableSpace {Ω : Type u} {X : Type v}
    [MeasurableSpace Ω] [MeasurableSpace X] [AnalyticMeasurableSpace X] [Nonempty X]
    {G : Set (Ω × X)} (hG : MeasurableSet G) :
    UniversallyMeasurableSet (Prod.fst '' G) ∧
      ∃ φ : Ω → X, UniversallyMeasurable φ ∧ ∀ ω ∈ Prod.fst '' G, (ω, φ ω) ∈ G := by
  sorry

/-! ### §5.3 Blackwell and strongly Blackwell spaces, atom determination, and the Borel graph
theorem -/

/-- §5.3: two σ-algebras `m₁` and `m₂` on `X` have the same measurable atoms if they assign the
same `measurableAtom` to every `x : X` (Cohn, §8.6, p. 284). -/
def SameMeasurableAtoms {X : Type u} (m₁ m₂ : MeasurableSpace X) : Prop :=
  ∀ x : X, @measurableAtom X m₁ x = @measurableAtom X m₂ x

/-- §5.3: a subset `s : Set X` is atom-saturated under `m` if it contains the `m`-atom of each of
its elements. -/
def IsAtomSaturated {X : Type u} (m : MeasurableSpace X) (s : Set X) : Prop :=
  ∀ x : X, x ∈ s → @measurableAtom X m x ⊆ s

/-- §5.3: Blackwell space: countably generated `(X, m)` with no proper countably generated
sub-σ-algebra having the same atoms as `m` (Blackwell, 1956; Cohn, §8.6, p. 284; Dellacherie–Meyer,
Ch. III, Def. 24, p. 62). -/
class IsBlackwellSpace (X : Type u) [m : MeasurableSpace X] : Prop where
  toCountablyGenerated : CountablyGenerated X
  eq_of_le_of_sameMeasurableAtoms :
    ∀ (m' : MeasurableSpace X), m' ≤ m → @CountablyGenerated X m' →
      SameMeasurableAtoms m' m → m' = m

/-- §5.3: strongly Blackwell space: countably generated `(X, m)` in which every `m`-measurable set
saturated under the atoms of a countably generated `m' ≤ m` belongs to `m'` (Maitra, 1970;
Srivastava, §4.2; Cohn, §8.6). -/
class IsStronglyBlackwellSpace (X : Type u) [m : MeasurableSpace X] : Prop where
  toCountablyGenerated : CountablyGenerated X
  measurableSet_of_isAtomSaturated :
    ∀ (m' : MeasurableSpace X), m' ≤ m → @CountablyGenerated X m' →
      ∀ s : Set X, MeasurableSet[m] s → IsAtomSaturated m' s → MeasurableSet[m'] s

attribute [instance 150] IsBlackwellSpace.toCountablyGenerated
attribute [instance 100] IsStronglyBlackwellSpace.toCountablyGenerated

/-- §5.3: every strongly Blackwell space is a Blackwell space. -/
instance IsStronglyBlackwellSpace.instIsBlackwellSpace {X : Type u}
    [m : MeasurableSpace X] [h : IsStronglyBlackwellSpace X] :
    IsBlackwellSpace X where
  toCountablyGenerated := h.toCountablyGenerated
  eq_of_le_of_sameMeasurableAtoms m' hm' hcg' hsame := by
    refine le_antisymm hm' fun s hs ↦
      h.measurableSet_of_isAtomSaturated m' hm' hcg' s hs fun x hx y hy ↦ ?_
    rw [hsame x] at hy
    exact @mem_of_mem_measurableAtom X m x y hy s hs hx

/-- §5.3: in any point-separating measurable space, every `measurableAtom x` is `{x}`. -/
theorem measurableAtom_eq_singleton_of_separatesPoints {X : Type u}
    [MeasurableSpace X] [SeparatesPoints X] (x : X) :
    measurableAtom x = {x} := by
  refine Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.mpr (mem_measurableAtom_self x))
  rw [mem_singleton_iff]
  exact (separatesPoints_def fun s hs hxs ↦ mem_of_mem_measurableAtom hy hs hxs).symm

/-- §5.3: in any countably generated σ-algebra `m'`, a countable `m'`-measurable family separates
distinct `m'`-atoms simultaneously (Cohn, §8.6, p. 284). -/
theorem exists_countable_measurableSet_separating_atoms {X : Type u}
    (m' : MeasurableSpace X) [@CountablyGenerated X m'] :
    ∃ C : Set (Set X), C.Countable ∧ (∀ s ∈ C, @MeasurableSet X m' s) ∧
      ∀ x y : X, @measurableAtom X m' x ≠ @measurableAtom X m' y →
        ∃ s ∈ C, x ∈ s ∧ y ∉ s := by
  sorry

/-- §5.3: equivalence of `IsStronglyBlackwellSpace` with Maitra's two-sub-σ-algebra atom
determination property (Srivastava, Def. 3.3.7, p. 102; Cohn, §8.6). -/
theorem isStronglyBlackwellSpace_iff_eq_of_sameMeasurableAtoms (X : Type u)
    [m : MeasurableSpace X] :
    IsStronglyBlackwellSpace X ↔
      CountablyGenerated X ∧
        ∀ (m₁ m₂ : MeasurableSpace X), m₁ ≤ m → m₂ ≤ m →
          @CountablyGenerated X m₁ → @CountablyGenerated X m₂ →
          SameMeasurableAtoms m₁ m₂ → m₁ = m₂ := by
  sorry

/-- §5.3: Blackwell's sub-σ-algebra theorem: every `AnalyticMeasurableSpace` is strongly Blackwell
(Blackwell, 1956, Thm. 1; Cohn, Thm. 8.6.7; Dellacherie–Meyer, Ch. III, Thm. 26, p. 63). -/
theorem isStronglyBlackwellSpace_of_analyticMeasurableSpace (X : Type u)
    [MeasurableSpace X] [AnalyticMeasurableSpace X] :
    IsStronglyBlackwellSpace X := by
  sorry

/-- §5.3: `IsStronglyBlackwellSpace` instance for `AnalyticMeasurableSpace`. -/
instance AnalyticMeasurableSpace.instIsStronglyBlackwellSpace {X : Type u}
    [MeasurableSpace X] [AnalyticMeasurableSpace X] :
    IsStronglyBlackwellSpace X :=
  isStronglyBlackwellSpace_of_analyticMeasurableSpace X

/-- §5.3: Mackey–Blackwell theorem: on an `AnalyticMeasurableSpace`, every countably generated
point-separating sub-σ-algebra coincides with the ambient σ-algebra (Blackwell, 1956, Thms. 4–5;
Cohn, Thm. 8.6.7). -/
theorem eq_of_countablyGenerated_separatesPoints {X : Type u}
    [m : MeasurableSpace X] [AnalyticMeasurableSpace X]
    (m₁ : MeasurableSpace X) (hm₁ : m₁ ≤ m)
    (hcg : @CountablyGenerated X m₁) (hsep : @SeparatesPoints X m₁) :
    m₁ = m := by
  sorry

/-- §5.3: every measurable bijection from a Blackwell space onto a countably generated,
point-separating space promotes to a `MeasurableEquiv` (Cohn, §8.6; Dellacherie–Meyer, Ch. III,
Thm. 26, p. 63). -/
theorem IsBlackwellSpace.isMeasurableEquiv_of_bijective {X : Type u} {Y : Type v}
    [MeasurableSpace X] [IsBlackwellSpace X]
    [MeasurableSpace Y] [CountablyGenerated Y] [SeparatesPoints Y]
    {f : X → Y} (hf : Measurable f) (hbij : Bijective f) :
    ∃ e : X ≃ᵐ Y, ⇑e = f := by
  sorry

/-- §5.3: quotient measurable factorization along a measurable surjection from a strongly Blackwell
space onto a countably generated, point-separating space, for arbitrary codomain `Z`
(Dellacherie–Meyer, Ch. III, Thm. 28, p. 64). -/
theorem IsStronglyBlackwellSpace.factorsThrough_measurable {X : Type u} {Y : Type v} {Z : Type w}
    [MeasurableSpace X] [IsStronglyBlackwellSpace X]
    [MeasurableSpace Y] [CountablyGenerated Y] [SeparatesPoints Y]
    [MeasurableSpace Z]
    {p : X → Y} (hp : Measurable p) (hsurj : Surjective p)
    {h : Y → Z} (hcomp : Measurable (h ∘ p)) :
    Measurable h := by
  sorry

/-- §5.3: Blackwell Borel graph theorem: a map from a countably generated, point-separating space
whose graph subtype is Blackwell is `Measurable` (Cohn, §8.6; Dellacherie–Meyer, Ch. III, Thm. 27,
p. 63). -/
theorem IsBlackwellSpace.measurable_of_isBlackwellSpace_graph {X : Type u} {Y : Type v}
    [MeasurableSpace X] [CountablyGenerated X] [SeparatesPoints X]
    [MeasurableSpace Y] {f : X → Y}
    (hG : IsBlackwellSpace {p : X × Y // p.2 = f p.1}) :
    Measurable f := by
  sorry

/-- §5.3: measurable graph theorem between `AnalyticMeasurableSpace`s (Cohn, §8.6;
Dellacherie–Meyer, Ch. III, Thm. 27, p. 63). -/
theorem AnalyticMeasurableSpace.measurableSet_graph_iff_measurable {X : Type u} {Y : Type v}
    [MeasurableSpace X] [AnalyticMeasurableSpace X]
    [MeasurableSpace Y] [AnalyticMeasurableSpace Y]
    {f : X → Y} :
    MeasurableSet {p : X × Y | p.2 = f p.1} ↔ Measurable f := by
  sorry

end Layer5

end TauCetiRoadmap.PolishProbabilityMeasuresAndSemianalyticSelection
