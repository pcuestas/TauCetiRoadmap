# Roadmap: semimartingale Girsanov theorems, martingale problems, and martingale representation

**Summary.** This roadmap develops the measure-change, uniqueness, representation, and
characteristic-calculus theory of general discontinuous semimartingales on the nonnegative
half-line. It formulates martingale problems for general families of processes, random measures,
multivariate point processes, and multidimensional semimartingales with path-dependent candidate
triplets, establishing convexity of solution sets, equivalence between weak jump-diffusion
solutions and canonical martingale problems, and local uniqueness at strict stopping times via
Markov-type pasting. It then develops local absolute continuity and the density process on raw
right-continuous filtrations, proves the Girsanov–Meyer and Lenglart theorems for local
martingales, random measures, semimartingales with jumps, and convex combinations of measures, and
proves sharp uniformly integrable martingale criteria for Doléans-Dade exponentials with jumps due
to Lépingle–Mémin, Protter–Shimbo, Kazamaki, and Yan, yielding constructive equivalent changes of
measure. Building on stable subspaces and orthogonal projections onto continuous martingale parts
and jump measures, it proves the Douglas–Dellacherie and Jacod–Yor equivalences between the
predictable representation property and extremality of a martingale-problem solution, derives
representation theorems for conditionally independent increments, Wiener processes, and
multivariate point processes, and computes the density process explicitly as a stochastic
exponential on its predictable Hellinger domain both under representation and under local
uniqueness. Finally, it characterizes vector stochastic integrability and sigma-martingales
directly through differential characteristics and develops Laplace cumulant processes and Esscher
changes of measure.

[SemimartingaleCharacteristics](../SemimartingaleCharacteristics/README.md) supplies random
measures, predictable compensators, compensated random-measure integrals, semimartingale
characteristics, Doléans-Dade exponentials, stochastic logarithms, multiplicative decompositions,
exponential compensators, Watanabe characterizations, and processes with independent or
conditionally independent increments.
[GeneralTheoryOfProcesses](../GeneralTheoryOfProcesses/README.md) supplies predictable and
optional sigma-algebras, random times, announcing sequences, section theorems, localization,
Doob–Meyer decompositions, Stieltjes integrals, and finite-variation compensators.
[SemimartingaleIntegration](../SemimartingaleIntegration/README.md) supplies square-integrable
martingales, predictable and optional brackets, continuous martingale parts, abstract vector
stochastic integration, abstract sigma-martingales, and Itô's formula.
[SkorokhodSpace](../SkorokhodSpace/README.md) supplies the Borel and evaluation sigma-algebras
together with path shifts and concatenation on canonical càdlàg path space.
This roadmap leaves continuous Brownian Girsanov and continuous Novikov–Kazamaki criteria to
[StochasticCalculus](../StochasticCalculus/README.md), bounded mean oscillation martingales and
reverse Hölder exponential criteria to
[ContinuousTimeHpBMOAndBDG](../ContinuousTimeHpBMOAndBDG/README.md), internal-history
finite-intensity point process likelihood ratios to
[PointProcessLikelihood](../PointProcessLikelihood/README.md), and deterministic Markov generator
martingale problems to [MarkovProcesses](../MarkovProcesses/README.md).

Layer 1 formulates general, random-measure, multivariate point-process, and semimartingale
martingale problems, proves convexity and canonical jump-diffusion equivalences, and establishes
local uniqueness via strict stopping times and Markov pasting. Layer 2 builds local absolute
continuity and the density process under joint null augmentation and proves the Girsanov–Meyer and
Lenglart theorems for local martingales, random measures, semimartingales, and convex combinations.
Layer 3 proves the supermartingale class-D characterization, Lépingle–Mémin, Protter–Shimbo, and
jump Kazamaki uniform-integrability criteria for Doléans-Dade exponentials and derives constructive
equivalent measure changes. Layer 4 develops stable subspaces, multidimensional continuous
integrals, projections onto continuous martingale parts and jump measures, the Jacod–Yor
extremal-measure theorem, and representation for conditionally independent increments, Wiener
processes, random measures, and multivariate point processes. Layer 5 computes the explicit
Doléans-Dade density process on its predictable Hellinger domain under representation and under
local uniqueness, specializing to independent increments, generalized diffusions, and point
processes. Layer 6 characterizes vector stochastic integrability and sigma-martingales through
differential characteristics and develops Laplace cumulant processes and Esscher changes of
measure.

## Conventions

The conventions of
[GeneralTheoryOfProcesses](../GeneralTheoryOfProcesses/README.md#conventions),
[SemimartingaleIntegration](../SemimartingaleIntegration/README.md#conventions), and
[SemimartingaleCharacteristics](../SemimartingaleCharacteristics/README.md#conventions) apply.
Time is `ℝ≥0`. Mark spaces `(E, mE)` are nonempty standard Borel spaces, and finite-dimensional
state spaces are `EuclideanSpace ℝ (Fin d)`.

Two-measure filtration completions require explicit discipline. Because `Filtration.IsComplete P`
places every ambient `P`-null set of `mΩ` into `𝓕 0`, assuming `[𝓕.IsComplete P]` together with
`P' ≪_loc P` collapses local absolute continuity to global `P' ≪ P` on `mΩ`, excluding canonical
singular-tail examples such as drifted Brownian motion on `[0, ∞)`. Conversely, demanding an
everywhere càdlàg `P`-martingale on a raw uncompleted `𝓕₀` fails even under global `P' ≪ P` (for
instance on dyadic product filtrations approaching `t = 1`). Accordingly, all two-measure theorems
in Layers 1, 2, 4, and 5 work on a **raw** right-continuous filtration `𝓕₀`, complete each measure
separately as `(𝓕₀.nullAugment P, P.completion)` and `(𝓕₀.nullAugment P', P'.completion)`, and use
the **joint null augmentation** `𝓕_Q := 𝓕₀.nullAugment (P + P')` for density processes and common
adapted or predictable versions of brackets and compensators (eliminating `Classical.choose`
leakage on `P`-null `P'`-full sets). Single-measure theorems in Layers 3, 4, and 6 work on a usual
basis `(𝓕, P)` with `[𝓕.IsRightContinuous]` and `[𝓕.IsComplete P]`; when `P'` is globally
equivalent to `P` (`P' ~ P`), `Filtration.IsComplete.of_absolutelyContinuous` preserves completeness
of `𝓕` directly under `P'`.

Jump-intensity weights `Y` in Layers 2, 3, and 5 are nonnegative real-valued functions
(`0 ≤ Y t ω x`) combined with `weightedRandomMeasure`, eliminating `ENNReal.toReal ⊤ = 0` hazards.
Integrability and exponential moment hypotheses are stated in `ℝ≥0∞` (using `lintegral`,
`lintegralRandomMeasure`, and `ennrealExp` sending `∞ ↦ ∞`) so divergent integrals never collapse
to `0`.

`Suggested.lean` provides suggested Lean 4 signatures that typecheck directly against
`TauCetiRoadmap.SemimartingaleCharacteristics.Suggested`, `SemimartingaleIntegration.Suggested`,
and `GeneralTheoryOfProcesses.Suggested`; `README.md` is the definitive roadmap.

## Layer 1: Martingale problems and local uniqueness

Martingale problems for general families of processes, random measures, multivariate point
processes, and semimartingales, together with convexity, jump-diffusion equivalences, strict
stopping times, and local uniqueness (Jacod–Shiryaev Chapter III §§1–2, pp. 142–163).

### 1.1 General and random-measure martingale problems

Formulation of general and random-measure martingale problems on a raw filtered space `(Ω, mΩ, 𝓕₀)`,
reduction to process martingale problems and convexity, extended Poisson uniqueness, and explicit
compensators and uniqueness for multivariate point processes (Jacod–Shiryaev §§III.1a–III.1c,
pp. 142–154).

**Targets.**

1. *General and random-measure martingale problems* (JS Definitions III.1.3, III.1.7–III.1.9,
   pp. 143–145). Define `IsMartingaleProblemSolution` for initial data `(ℋ, P_H)` (`ℋ ≤ 𝓕₀ 0`,
   `P_H : @Measure Ω ℋ`) and a family `𝓜` of real processes, requiring `P|_ℋ = P_H` and every
   `X ∈ 𝓜` to be a local martingale on `(𝓕₀.nullAugment P, P.completion)`. Define measure-free
   uniform predictable σ-finiteness `HasUniformPredictableBound` (`∃ V` predictable with
   `0 < V < ∞` and `(V * μ)_∞(ω) < ∞` for all `ω`) and the random-measure martingale problem
   `IsRMMartingaleProblemSolution` (`𝒮(ℋ, μ | P_H; ν)`).
2. *Multivariate point processes and generated filtrations* (JS Definitions III.1.23–III.1.25,
   pp. 148–149). Define `IsMultivariatePointProcess` (an optional `ℕ ∪ {∞}`-valued random measure
   with `μ({t} × E) ≤ 1` and `μ([0, t] × E) < ∞` for every `ω, t`), the `n`-th event time
   `mppEventTime` (`T_0 = 0`, `T_n = inf {t : μ([0, t] × E) ≥ n}`), and `IsGeneratedByRM`
   (`ℋ ≤ 𝓕₀ 0`, `mΩ = ⨆ t, 𝓕₀ t`, and `𝓕₀` equal to the right-continuous filtration generated by
   `ℋ` and the counts `μ([0, r] × B)`).
3. **Reduction to a process martingale problem and convexity** (JS Propositions III.1.10 and
   III.1.13, pp. 145–146). Under `HasUniformPredictableBound 𝓕₀ μ`, prove that there exists a
   strictly positive `P̃`-measurable `V` with `(V * μ)_∞ < ∞` everywhere such that `P ∈ 𝒮(ℋ, μ | P_H; ν)`
   (with `(V * ν)_t < ∞` everywhere) iff `P` solves the general martingale problem for
   `{(W V) * μ − (W V) * ν}` over bounded nonnegative predictable `W`, and deduce convexity of
   `𝒮(ℋ, μ | P_H; ν)` (`isRMMartingaleProblemSolution_iff_and_convex`).
4. **Extended Poisson martingale problem and uniqueness** (JS Theorem III.1.14, p. 146). For a
   deterministic σ-finite intensity `m` with `m({0} × E) = 0`, prove that `P ∈ 𝒮(ℋ, μ | P_H; m)`
   iff `P|_ℋ = P_H` and `μ` is an extended Poisson random measure of intensity `m` on
   `(𝓕₀.nullAugment P, P.completion)`, with at most one solution under `IsGeneratedByRM 𝓕₀ ℋ μ`
   (`isRMMartingaleProblemSolution_extendedPoisson_iff_and_unique`).
5. **Explicit multivariate point-process compensator and uniqueness** (JS Theorems III.1.26 and
   III.1.33, Corollary III.1.21, eq. III.1.34, pp. 148–153). Given regular conditional laws `G_n`
   of `(T_{n+1}, Z_{n+1})` given `𝒢(n) = ℋ ∨ σ(T_1, Z_1, …, T_n, Z_n)` under `IsGeneratedByRM 𝓕₀ ℋ μ`,
   prove `ν(dt, dx) = ∑_n 1_{(T_n, T_{n+1}]}(t) G_n([t, ∞] × E)⁻¹ G_n(dt, dx)` a.s.
   (`multivariatePointProcess_compensator_from_condLaw`), and deduce uniqueness of
   `𝒮(ℋ, μ | P_H; ν)` (`multivariatePointProcess_martingaleProblem_unique`).

*Route.* Target 3: rescale the weight from `HasUniformPredictableBound` to a positive real `V`
with `(V * μ)_∞ < ∞`; then `E_P[(W V) * μ] = E_P[(W V) * ν]` for all `0 ≤ W ≤ 1` predictable is
equivalent to `(W V) * μ − (W V) * ν ∈ ℳ_loc(P)` (since the difference has finite variation and
bounded jumps on stopping intervals), and convexity follows immediately from linearity of the
compensator identity `E_{a P + b Q}[U * μ] = E_{a P + b Q}[U * ν]`. Target 4: equivalence with
`IsExtendedPoissonRandomMeasure` is Watanabe's theorem (SemimartingaleCharacteristics §5.1);
uniqueness under `IsGeneratedByRM` follows because `P|_ℋ = P_H` together with the independent
Poisson laws of `(μ((s, t] × B_k))` determine `P` on a π-system generating `mΩ`. Target 5: on each
interval `(T_n, T_{n+1}]`, predictable processes agree with `𝒢(n) ⊗ ℬ(ℝ≥0)`-measurable functions
(JS Lemma III.1.29), reducing the compensator identity to the one-point hazard computation of
SemimartingaleCharacteristics §4.3 conditioned on `𝒢(n)`. Uniqueness recovers each survival
function `G_n([t, ∞] × E) = ℰ(−ν((T_n, ·] × E))_t` and hence `G_n` inductively on `n` (JS Theorem
III.1.26), uniquely determining `P` on `mΩ`.

*Needs:* SemimartingaleCharacteristics §1.2, §1.3, §4.1, §4.3, §5.1; GeneralTheoryOfProcesses
§1.2, §2.6; Mathlib `ProbabilityTheory.Kernel`, `MeasureTheory.Measure.condKernel`,
`MeasureTheory.condExp`, `MeasurableSpace.generateFrom`; Tau Ceti
`MeasureTheory.Filtration.nullAugment`.

**Checks.**

- Single-mark Poisson process (`E = Unit`, `m = λ nnvolume ⊗ δ_()`): `G_n` is shifted `Exp(λ)`,
  `G_n([t, ∞])⁻¹ G_n(dt) = λ dt` on `(T_n, T_{n+1}]`, summing to `ν(dt) = λ dt`, and the martingale
  problem has a unique solution on `mΩ`.
- Negative control for `mΩ = ⨆ t, 𝓕₀ t`: adjoining an independent fair coin `U` to `mΩ` outside
  `⨆ t, 𝓕₀ t` produces distinct solutions `P ≠ Q` sharing `P_H` and `ν`.

### 1.2 Semimartingale martingale problems, convexity, and jump-diffusion equivalence

Semimartingale martingale problems `𝒮(ℋ, X | P_H; B, C, ν)`, reduction to a general martingale
problem and convexity, PII and `ℋ`-PII existence and uniqueness, and full equivalence between weak
solutions of jump SDEs and canonical jump-diffusion martingale problems (Jacod–Shiryaev
§§III.2a–III.2c, pp. 154–159).

**Targets.**

1. *Semimartingale martingale problems and generated filtrations* (JS Definitions III.2.4 and
   III.2.12, pp. 155–156). Define `IsSemimartingaleProblemSolution` on a raw right-continuous
   filtered space `(Ω, mΩ, 𝓕₀)` with initial data `(ℋ, P_H)` and truncation `h`, and define
   `IsGeneratedByProcess` (`ℋ ≤ 𝓕₀ 0`, `mΩ = ⨆ t, 𝓕₀ t`,
   `𝓕₀ = (Filtration.natural X ⊔ Filtration.const ℋ).rightCont`).
2. *Jump-diffusion coefficients, canonical triplet, and strong solutions* (JS Definitions III.2.18,
   III.2.21, III.2.24a, pp. 157–158). Define `JumpDiffusionCoefficients` (`(β, γ, δ)` Borel),
   `jumpDiffusionTriplet` (evaluating at `Function.leftLim (⇑ω) s` for `𝓕₀`-predictability while
   agreeing `ds`-a.e. with `ω s`), and `IsJumpSDEStrongSolution` on a completed stochastic basis
   driven by a continuous `m`-dimensional standard Wiener process `W` and an extended Poisson random
   measure `p` of intensity `nnvolume ⊗ F`.
3. **Reduction to a general martingale problem and convexity** (JS Theorem III.2.7 and Corollary
   III.2.8, p. 155). For an admissible triplet `(B, C, ν)`, prove that `P ∈ 𝒮(ℋ, X | P_H; B, C, ν)`
   iff `P` solves the general martingale problem for
   `{M(h)^i, M(h)^i M(h)^j − C̃^{ij}(h), g * μ^X − g * ν}`, and deduce convexity of
   `𝒮(ℋ, X | P_H; B, C, ν)` (`isSemimartingaleProblemSolution_iff_and_convex`).
4. **PII and `ℋ`-PII martingale problems** (JS Theorems III.2.16–III.2.17, pp. 156–157). Under
   `IsGeneratedByProcess 𝓕₀ ℋ X` with `Measurable[ℋ] (X 0)`, prove uniqueness for `ℋ`-measurable
   admissible triplets; on canonical càdlàg path space with a deterministic admissible triplet
   `(B, C, ν)` and any initial probability `η` on `ℝ^d`, prove existence and uniqueness
   (`isSemimartingaleProblemSolution_pii_and_conditionalPII`).
5. **Equivalence of weak jump-SDE solutions and canonical jump-diffusion martingale problems**
   (JS Theorem III.2.26, pp. 158–159). For arbitrary `m : ℕ`, a standard Borel mark space `E`, and
   an atomless infinite σ-finite measure `F` on `E`, prove that a probability measure `P` on
   `Cadlag (EuclideanSpace ℝ (Fin d))` with initial law `η` solves the canonical jump-diffusion
   martingale problem for `jumpDiffusionTriplet coeff F` iff `P` is the path law of a solution
   process `Y` satisfying `IsJumpSDEStrongSolution` on some stochastic basis
   (`jumpSDEWeakSolution_iff_martingaleProblem`).

*Route.* Target 3: equivalence with `IsMartingaleProblemSolution` applies
SemimartingaleCharacteristics §3.2 on `(𝓕₀.nullAugment P, P.completion)`; convexity takes common
reducing stopping times `T_n = T_n^P ∧ T_n^Q` (chosen on the raw filtration up to null sets) for
`a • P + b • Q`. Target 4: uniqueness under `Measurable[ℋ] (X 0)` uses
SemimartingaleCharacteristics §5.4 (every solution makes `X − X_0` an `ℋ`-PII with prescribed
conditional characteristic function, determining `P` on `mΩ = ⨆ t, 𝓕₀ t`); existence on canonical
path space builds the independent-increment transition laws from the inhomogeneous Lévy–Khintchine
formula (SemimartingaleCharacteristics §5.2) via Kolmogorov extension and takes a càdlàg
modification (GeneralTheoryOfProcesses §2.4). Target 5: `(⇐)` computes the characteristics of `Y`
from `IsJumpSDEStrongSolution` via SemimartingaleCharacteristics §2.2, §3.2 and pushes them forward
along `ω' ↦ Cadlag.ofFun (Y · ω')`; `(⇒)` enlarges the canonical basis by an independent auxiliary
`m`-dimensional Brownian motion and Poisson random measure (using atomlessness and `F(E) = ∞` to
invert the pushforward `(F.map (δ(s, y, ·))).restrict {0}ᶜ` via Borel isomorphism, JS Lemma
III.2.28) and extracts `(W, p)` on the enlarged space so that `X` satisfies the SDE.

*Needs:* §1.1; SemimartingaleCharacteristics §2.2, §3.1, §3.2, §5.2, §5.4;
GeneralTheoryOfProcesses §2.4, §2.6; SemimartingaleIntegration §5.3; SkorokhodSpace §1.4;
Mathlib `MeasureTheory.Measure.map`, `MeasureTheory.Filtration.natural`; Tau Ceti
`TauCeti.Cadlag`, `TauCeti.Cadlag.ofFun`, `TauCeti.nnvolume`,
`MeasureTheory.Filtration.nullAugment`.

**Checks.**

- Deterministic triplet `B_t = μ t`, `C_t = σ² t`, `ν = 0`, `η = δ_{x_0}`: the unique canonical
  solution is Brownian motion with drift `μ` and diffusion `σ` started at `x_0`.
- Negative control for `Measurable[ℋ] (X 0)` in `isSemimartingaleProblemSolution_pii_and_conditionalPII`:
  taking `ℋ = ⊥` and `B = C = ν = 0` allows constant paths `P = δ_0 ≠ δ_1 = Q`, both solving
  `𝒮(⊥, X | P_⊥; 0, 0, 0)` with identical `ℋ`-measurable characteristics.
- Negative control for `NoAtoms F` and `F Set.univ = ∞` in `jumpSDEWeakSolution_iff_martingaleProblem`:
  atomlessness and infinite total mass of `F` are what allow representing an arbitrary σ-finite jump
  kernel `K_s(y, ·)` as `(F.map (δ s y)).restrict {0}ᶜ` and inverting `δ` via Borel isomorphism
  (JS Lemma III.2.28), whereas `F = δ_1` caps the realizable total jump intensity at `1`.

### 1.3 Strict stopping times, stopped martingale problems, and local uniqueness

Strict stopping times relative to the raw filtration `𝓕_raw`, stopped martingale problems, local
uniqueness, and the Markov-type pasting criterion (Jacod–Shiryaev §III.2d, pp. 160–163).

**Targets.**

1. *Strict stopping times, stopped random measures, and local uniqueness* (JS Definitions III.2.35,
   III.2.37, III.2.38–III.2.39, pp. 160–162). Define `rawProcessFiltration` (`𝓕^0_t = ℋ ⊔ σ(X_r : r ≤ t)`),
   `IsStrictStoppingTime` (an `𝓕_raw`-stopping time before right-continuation),
   `strictStoppedMeasurableSpace` (`(𝓕_raw)_T`), `stoppedRandomMeasure`
   (`ν^T(ds, dx) = 1_{s ≤ T} ν(ds, dx)`), `HasLocalUniqueness`, the canonical shift `cadlagShift`
   (`Cadlag.ofFun (fun u ↦ ω (t + u))`), and `IsShiftCompatibleTriplet`.
2. **Local uniqueness implies global uniqueness** (JS §III.2d, p. 160). Prove that
   `HasLocalUniqueness` on `mΩ = ⨆ t, 𝓕_raw t` implies global uniqueness of
   `𝒮(ℋ, X | P_H; B, C, ν)` by taking `T ≡ ⊤` (`HasLocalUniqueness.unique`).
3. **Markov-type pasting criterion and PII local uniqueness** (JS Theorem III.2.40 and Corollary
   III.2.42, pp. 161–163). On canonical càdlàg path space, prove that a shift-compatible admissible
   family `(p_t B, p_t C, p_t ν)` equipped with a measurable Markov kernel `P_{x, t}` solving each
   shifted martingale problem from `x` at time `t`, together with global uniqueness at a single
   initial state `x` at `t = 0`, yields `HasLocalUniqueness` at `x`
   (`hasLocalUniqueness_of_markov_kernel`). Deduce `HasLocalUniqueness` for every deterministic
   admissible PII triplet (`hasLocalUniqueness_pii`).

*Route.* Target 2 specializes `HasLocalUniqueness` to `T ≡ ⊤`, where
`strictStoppedMeasurableSpace 𝓕_raw (fun _ ↦ ⊤) = ⨆ t, 𝓕_raw t = mΩ`. Target 3: given a strict
stopping time `T` of `𝓕_raw` and any solution `Q` of the stopped problem
`𝒮(ℋ, X^T | δ_x; B^T, C^T, ν^T)`, concatenate `Q` on `[0, T]` with the Markov kernel
`P_{ω(T), T(ω)}` after `T` (SkorokhodSpace §1.5); because `T` is a strict `𝓕_raw`-stopping time,
`(ω(T), T)` is `(𝓕_raw)_T`-measurable without leaking germs at `T+`. Shift compatibility implies
that the pasted law `Q̄` solves `𝒮(ℋ, X | δ_x; B, C, ν)` (JS Lemma III.2.41), so global uniqueness
at `x` forces `Q̄ = P_{x, 0}`, hence `Q = P_{x, 0}` on `(𝓕_raw)_T`. Applying this to the
deterministic PII shift `p_t B_s = B_{t+s} − B_t`, `p_t C_s = C_{t+s} − C_t`,
`p_t ν((0, s] × A) = ν((t, t+s] × A)` using §1.2 yields `hasLocalUniqueness_pii`.

*Needs:* §1.2; SemimartingaleCharacteristics §3.1, §5.2; GeneralTheoryOfProcesses §1.1;
SkorokhodSpace §1.4, §1.5; Mathlib `ProbabilityTheory.Kernel`, `MeasureTheory.Measure.trim`;
Tau Ceti `TauCeti.Cadlag.ofFun`.

**Checks.**

- Stationary Lévy triplet (`B_t = b t`, `C_t = c t`, `ν = nnvolume ⊗ F`): `p_t B = B`, `p_t C = C`,
  `p_t ν = ν` satisfy `IsShiftCompatibleTriplet` identically, yielding local uniqueness for every
  Lévy process.
- Negative control for strict vs right-continuous stopping times: the debut of an open set after
  `0` can be an `𝓕_raw.rightCont`-stopping time whose stopped σ-algebra contains germs at `T+`, so
  pasting after `T` preserves the `Q`-marginal only on `(𝓕_raw)_T` for a strict `𝓕_raw`-stopping
  time (JS Remark III.2.36).

## Layer 2: Local absolute continuity and general Girsanov theorems

Local absolute continuity, the density process under joint null augmentation, the Girsanov–Meyer
and Lenglart theorems for local martingales, and Girsanov's theorems for random measures,
semimartingales, and convex combinations (Jacod–Shiryaev Chapter III §3, pp. 163–178;
Dellacherie–Meyer Part B VII.48–50, pp. 235–240).

### 2.1 Local absolute continuity and the density process

Local absolute continuity `P' ≪_loc P`, local equivalence `P' ~_loc P`, existence and uniqueness
of the càdlàg density martingale `Z` under the joint null augmentation `𝓕_Q = 𝓕₀.nullAugment (P + P')`,
stopping-time Radon–Nikodym identities, absorption at zero, uniform integrability, and predictable
transfer (Jacod–Shiryaev §III.3a, pp. 164–167).

**Targets.**

1. *Local absolute continuity, local equivalence, and the density process* (JS Definition III.3.2,
   Theorem III.3.4, Lemma III.3.6, pp. 164–166). Define `IsLocallyAbsCont` (`P'|_{𝓕₀ t} ≪ P|_{𝓕₀ t}`
   for all `t`), `IsLocallyEquivalent` (`P' ≪_loc P ∧ P ≪_loc P'`), `IsDensityProcess` (a
   nonnegative càdlàg `𝓕_Q`-adapted `(𝓕₀.nullAugment P, P.completion)`-martingale representing
   `dP'|_{𝓕₀ t} / dP|_{𝓕₀ t}`), and `densityZeroTime` (`R = inf {t : Z_t = 0 or Z_{t−} = 0}`).
2. **Stopping-time characterization and existence/uniqueness of `Z`** (JS Lemma III.3.3 and
   Theorem III.3.4, pp. 164–165). Prove that `P' ≪_loc P` iff there exist increasing `𝓕₀`-stopping
   times `T_n ↑ ∞` `P'`-a.s. with `P'|_{𝓕₀_{T_n}} ≪ P|_{𝓕₀_{T_n}}`
   (`isLocallyAbsCont_iff_exists_stoppingTimes`). Prove that under `P' ≪_loc P` on a raw
   right-continuous `𝓕₀`, a density process `Z` exists, is unique up to both `P`- and
   `P'`-indistinguishability, and satisfies `dP'|_{𝓕_Q_T} = Z_T dP|_{𝓕_Q_T}` on `{T < ∞}` for
   `𝓕_Q`-stopping times `T` and `dP'|_{𝓕_Q_{T−}} = Z_{T−} dP|_{𝓕_Q_{T−}}` on `{T < ∞}` for
   `𝓕_Q`-predictable times `T` (`exists_isDensityProcess`).
3. **Positivity, absorption at zero, uniform integrability, and predictable transfer** (JS
   Proposition III.3.5, Lemmas III.3.6–III.3.7, pp. 165–167). Prove that `R = densityZeroTime Z` is
   an `𝓕_Q`-stopping time with `Z = 0` on `[[R, ∞[[` `P`-a.s., `∃ ε > 0, ∀ t, ε ≤ Z_t` and
   `R = ⊤` `P'`-a.s., `P' ≪ P` on `⨆ t, 𝓕₀ t` iff `Z` is bounded `P'`-a.s. iff `Z` is
   `P`-uniformly integrable, and two `𝓕_Q`-predictable processes are `P'`-indistinguishable iff they
   agree `P`-a.s. on `{Z₋ > 0}` (`IsDensityProcess.properties`).

*Route.* Target 2: for `isLocallyAbsCont_iff_exists_stoppingTimes`, forward takes `T_n = n`,
converse decomposes `A ∈ 𝓕₀ t` over `{T_n ≥ t}` and `{⨆_n T_n < t}`. For `exists_isDensityProcess`,
set `Q = ½(P + P')` on `(𝓕_Q, Q.completion)`: both `P ≪ Q` and `P' ≪ Q` globally with bounded
`Q`-martingales `Z^P, Z^{P'} ∈ [0, 2]` taking càdlàg `𝓕_Q`-adapted versions by
GeneralTheoryOfProcesses §2.4. Since `P' ≪_loc P`, on each bounded interval `[0, n]` every
`P|_{𝓕₀ n}`-null set is `Q`-null, so `Z^P > 0` on `[0, n]` `P`-a.s. and `P'`-a.s.; defining
`Z = Z^{P'} / Z^P` on `{Z^P > 0 ∧ Z^P₋ > 0}` (and `0` after its absorption time) produces an
everywhere càdlàg `𝓕_Q`-adapted density process `Z` unique up to `(P + P')`-indistinguishability.
Stopping-time and predictable-time Radon–Nikodym identities follow by optional sampling on `T ∧ n`
and backward convergence along announcing sequences `S_n ↑ T`. Target 3: absorption at `R` follows
from the nonnegative supermartingale minimum principle (GeneralTheoryOfProcesses §2.1);
`P'(Z_T = 0) = E_P[Z_T 1_{Z_T = 0}] = 0` and `P'(Z_{T−} = 0) = 0` yield `P'(R < ∞) = 0` via the
section theorem on `𝓕_Q` (GeneralTheoryOfProcesses §1.8); UI equivalence uses Scheffé's and Fatou's
lemmas; predictable transfer applies the predictable section theorem on `𝓕_Q`.

*Needs:* GeneralTheoryOfProcesses §1.1, §1.2, §1.3, §1.5, §1.8, §2.1, §2.3, §2.4; Mathlib
`MeasureTheory.Measure.rnDeriv`, `MeasureTheory.Measure.trim`, `MeasureTheory.Martingale`;
Tau Ceti `MeasureTheory.Filtration.nullAugment`.

**Checks.**

- Exponential Brownian martingale `Z_t = exp(W_t − t/2)` on `[0, ∞)` (raw canonical filtration):
  `P' ≪_loc P` holds while `P' ⊥ P` on `⨆ t, 𝓕₀ t`; `Z_t → 0` `P`-a.s. (not UI) and `sup_t Z_t = ∞`
  `P'`-a.s.
- Negative control for `[𝓕₀.IsComplete P]`: if `𝓕₀ 0` contains all ambient `P`-null sets, then
  `P'|_{𝓕₀ 0} ≪ P|_{𝓕₀ 0}` forces global `P' ≪ P` on `mΩ`, ruling out drifted Brownian motion on
  `[0, ∞)`.
- Negative control for omitting `adapted_joint`: if `P(N) = 0` and `P'(N) = 1`, setting
  `Z' = Z · 1_{Nᶜ}` remains `(𝓕₀.nullAugment P)`-adapted and satisfies `density_eq` while vanishing
  `P'`-a.s., violating `P'`-uniqueness.

### 2.2 Girsanov–Meyer and Lenglart theorems for local martingales

Bayes transfer of martingales and local martingales, the predictable-bracket Girsanov–Meyer
theorem, the Lenglart optional-bracket transform (`Z⁻¹ 1_{Z > 0}`), and local-absolute-continuity
invariance of semimartingales and quadratic covariation (Jacod–Shiryaev §III.3b, pp. 167–170;
Dellacherie–Meyer VII.48–50, pp. 235–240).

**Targets.**

1. *Predictable and optional Girsanov transforms* (JS eq. III.3.12; D&M VII.49a–b). Define
   `girsanovPredictableTransform` (`M − (Z₋⁻¹ 1_{Z₋ > 0}) ● A`) against a jointly predictable
   version `A` of `⟨M, Z⟩`, and `girsanovOptionalTransform` (`M − (Z⁻¹ 1_{Z > 0}) ● Q`) against a
   jointly adapted version `Q` of `[M, Z]`.
2. **Bayes martingale transfer and generalized Bayes formula** (JS Proposition III.3.8, eq.
   III.3.9, Corollary III.3.10; D&M VII.48). For `𝓕_Q`-adapted càdlàg `M'`, prove that `M'` is a
   `P'`-martingale iff `M' Z` is a `P`-martingale, `M' Z ∈ ℳ_loc(P)` (or `(M' Z)^{T_n} ∈ ℳ_loc(P)`
   for `T_n = inf {t : Z_t < (n + 1)⁻¹}`) implies `M' ∈ ℳ_loc(P')` (with equivalence under
   `P' ~_loc P`), and `Z_t E'[Y | 𝓕₀ t] = E[Y Z_s | 𝓕₀ t]` `P'`-a.s. for `t ≤ s`
   (`IsDensityProcess.martingale_iff_mul_and_bayes`).
3. **Predictable-bracket Girsanov–Meyer theorem** (JS Theorem III.3.11; D&M VII.49a). For an
   `𝓕_Q`-adapted càdlàg `P`-local martingale `M` with `M 0 = 0`, if `[M, Z]` has `P`-locally
   integrable variation, prove the existence of `𝓕_Q`-predictable common versions `A` of `⟨M, Z⟩`
   and `C_M` of `⟨Mᶜ⟩` such that `M' = girsanovPredictableTransform M Z A` is a `P'`-local
   martingale with `⟨(M')ᶜ⟩ = C_M = ⟨Mᶜ⟩`; under `P' ~_loc P`, prove `M` is `P'`-special iff
   `[M, Z]` has `P`-locally integrable variation (`girsanov_localMartingale_predictable`).
4. **Lenglart optional-bracket Girsanov and semimartingale invariance** (JS Theorem III.3.13; D&M
   VII.49b, VII.50a). Under general `P' ≪_loc P`, prove that every `𝓕_Q`-adapted `P`-semimartingale
   `X` stays a `P'`-semimartingale with `𝓕_Q`-adapted common versions of `[X, X]` and `[X^i, X^j]`.
   Under `P' ~_loc P` (or whenever `Z = 0 → ΔM = 0` `P`-a.s.), prove that every `𝓕_Q`-adapted
   `P`-local martingale `M` with `M 0 = 0` has an `𝓕_Q`-adapted càdlàg version `Q` of `[M, Z]` such
   that `girsanovOptionalTransform M Z Q` is a `P'`-local martingale without assuming
   `[M, Z] ∈ 𝒜_loc(P)` (`girsanov_localMartingale_optional_and_semimartingale`).

*Route.* Target 2: martingale equivalence and the generalized Bayes formula are direct from
`P'|_{𝓕₀ t} = Z_t · P|_{𝓕₀ t}`; for local martingales, `S_n ↑ ∞` `P`-a.s. implies `S_n ↑ ∞`
`P'`-a.s. by `P' ≪_loc P`, and `T_n = inf {t : Z_t < (n + 1)⁻¹}` increases to `⊤` `P'`-a.s. (§2.1)
while optional sampling gives `(M'^{T_n} Z) ∈ ℳ_loc(P) ↔ (M' Z)^{T_n} ∈ ℳ_loc(P)`. Target 3: on
each `[0, n]`, `𝓕_Q` has the same null sets as `𝓕₀.nullAugment P`, so `⟨M, Z⟩` and `⟨Mᶜ⟩` have
`𝓕_Q`-predictable versions `A, C_M` by patching across `n ∈ ℕ`. Setting `B = (Z₋⁻¹ 1_{Z₋ > 0}) ● A`,
integration by parts (SemimartingaleIntegration §8.2) gives
`((M − B) Z)^{T_n} = (M − B)₋ ● Z + Z₋ ● M + ([M, Z] − A) − [B, Z]` stopped at `T_n`, which is a
`P`-local martingale because `[B, Z] = ∑ ΔB ΔZ ∈ ℳ_loc(P)` (GeneralTheoryOfProcesses §4.5);
Target 2 yields `M' ∈ ℳ_loc(P')`, and `B` having finite variation preserves the continuous bracket
`C_M`. Target 4: under `P' ≪_loc P`, decompose `M = M_1 + M_2` with `M_1` having bounded jumps and
`M_2` of finite variation (GeneralTheoryOfProcesses §4.9); Target 3 handles `M_1` while `M_2` stays
finite variation under `P'`, giving semimartingale invariance, and pathwise dyadic-grid quadratic
variation limits (SemimartingaleIntegration §8.1) produce common `𝓕_Q`-adapted versions of
`[X, X]` and `[X^i, X^j]`. For Lenglart's optional transform, let `B = (Z⁻¹ 1_{Z > 0}) ● Q`; by
integration by parts `d((M − B) Z) = (M − B)₋ dZ + Z₋ dM + d[M, Z] − Z dB`, where
`d[M, Z] − Z dB = 1_{Z = 0} d[M, Z]` vanishes identically when `Z = 0 → ΔM = 0` (in particular
under `P' ~_loc P`), making `((M − B) Z)^{T_n} ∈ ℳ_loc(P)` and hence `M − B ∈ ℳ_loc(P')` without
requiring `[M, Z] ∈ 𝒜_loc(P)`.

*Needs:* §2.1; GeneralTheoryOfProcesses §4.2, §4.3, §4.5, §4.6, §4.9; SemimartingaleIntegration
§2.2, §3.1, §3.2, §5.4, §8.1, §8.2, §8.3; Tau Ceti `MeasureTheory.Filtration.nullAugment`.

**Checks.**

- Rate-`1` to rate-`2` Poisson process (`M_t = N_t − t`, `Z_t = 2^{N_t} e^{−t}`, `P' ~_loc P`):
  `[M, Z]_t = ∑_{T_k ≤ t} Z_{T_k−}`, so `Z⁻¹ ● [M, Z]_t = ½ N_t` and
  `girsanovOptionalTransform` yields `M_t − ½ N_t = ½ N_t − t = ½(N_t − 2 t)` (a `P'`-martingale!),
  whereas substituting `Z₋⁻¹` on `[M, Z]` would give `(N_t − t) − N_t = −t` (not a martingale!).
- Negative control for Lenglart's optional transform when `Z` jumps to `0` simultaneously with `M`:
  for a rate-`1` Poisson process `N`, `P' = e · 1_{N_1 = 0} · P` (globally `P' ≪ P`),
  `Z_t = e^{t ∧ 1} 1_{N_{t ∧ 1} = 0}`, and `M_t = N_{t ∧ 1} − (t ∧ 1)`, `[M, Z]` jumps only at
  `T_1 ≤ 1` where `Z_{T_1} = 0`, so `(Z⁻¹ 1_{Z > 0}) ● [M, Z] ≡ 0` and
  `M − (Z⁻¹ 1_{Z > 0}) ● [M, Z] = −(t ∧ 1)` `P'`-a.s. (not a `P'`-local martingale!), whereas the
  predictable transform uses `A_t = −∫_0^{t ∧ 1} Z_{s−} ds` and yields `M_t + (t ∧ 1) = N_{t ∧ 1} = 0`
  `P'`-a.s.

### 2.3 Girsanov theorems for random measures, semimartingales, and convex combinations

The Doléans integral `M_μ^P`, predictable conditional expectations `M_μ^P(W | P̃)`, Girsanov's
theorem for integer-valued random measures (`ν' = Y · ν`), the general semimartingale Girsanov
theorem (`B' = B + (c β) ● A + h(x)(Y − 1) * ν`, `C' = C`, `ν' = Y · ν`), and characteristics of
convex combinations of probability measures (Jacod–Shiryaev §§III.3c–III.3e, pp. 170–178).

**Targets.**

1. *Doléans integral, predictable conditional expectations, and weighted random measures* (JS eqs.
   III.3.15–III.3.17, pp. 170–171). Define `rmDoleansIntegral` (`M_μ^P(W) = E[∫ W dμ]`),
   `IsRMCondExp` (nonnegative `W' = M_μ^P(W | P̃)`), `IsRMCondExpReal` (signed `P̃`-σ-integrable
   conditional expectation under `M_μ^P`), and `weightedRandomMeasure` (`(Y · ν)(ds, dx) = Y ν(ds, dx)`
   for real `Y ≥ 0`).
2. **Girsanov's theorem for random measures** (JS Theorem III.3.17, p. 171). Under `P' ≪_loc P`
   with density process `Z`, prove that an `𝓕_Q`-optional `P`-integer-valued random measure `μ`
   with `𝓕_Q`-predictable `P`-compensator `ν` stays `P̃`-σ-finite under `P'`, that an
   `𝓕_Q`-predictable real `Y ≥ 0` satisfies `ν' = Y · ν` `P'`-a.s. iff
   `1_{Z₋ > 0} · ν' = Y 1_{Z₋ > 0} · ν` `P`-a.s. iff `Y Z₋ = M_μ^P(Z | P̃)`, and that such a `Y`
   exists preserving `{a = 1} ⊆ {a' = 1}` identically (`girsanov_randomMeasure`).
3. **Girsanov's theorem for semimartingales** (JS Theorem III.3.24 and Lemma III.3.31,
   pp. 172–176). For an `𝓕_Q`-adapted `P`-semimartingale `X` with `𝓕_Q`-admissible characteristics
   `(B, C, ν)` (`C = c ● A`), prove the existence and full `↔` characterization of `𝓕_Q`-predictable
   `(β, Y)` (`Y ≥ 0`) with `‖(Y − 1) • h(x)‖ * ν ∈ 𝒜_loc⁺(P')`, `∫ ‖c β‖ dA < ∞` and
   `∫ (βᵀ c β) dA < ∞` `P'`-a.s., and a `P'`-first characteristic `B'` equal `P'`-a.s. to
   `B + (c β) ● A + h(x)(Y − 1) * ν`, giving `P'`-characteristics `(B', C, Y · ν)`, characterized by
   `Y Z₋ = M_{μ^X}^P(Z | P̃)` and `⟨Zᶜ, X^{i, c}⟩ = ((c β)^i Z₋) ● A` (`girsanov_semimartingale`).
4. **Characteristics of a convex combination** (JS Theorem III.3.40 and Lemma III.3.38,
   pp. 176–178). For `P = α' • P' + α'' • P''` (`α', α'' > 0`, `α' + α'' = 1`), prove that `X` is a
   `P`-semimartingale with characteristics weighted by `α' Z'₋` and `α'' Z''₋`
   (`characteristics_convexCombination`).

*Route.* Target 2: restricting `P`-exhausting predictable sets of `μ` to `{Z₋ ≥ 1/n}` shows
`P̃`-σ-finiteness under `P'` (using `R = ⊤` `P'`-a.s., §2.1). Optional sampling at the jump times
of `μ` gives `M_μ^{P'}(U) = M_μ^P(Z U)` for nonnegative predictable `U`; Radon–Nikodym on `P̃`
yields `Y ≥ 0` with `Y Z₋ = M_μ^P(Z | P̃)` (modifying `Y` on the `P'`-evanescent set
`{a = 1, Ŷ ≠ 1}` preserves `{a = 1} ⊆ {a' = 1}` identically). Target 3: by §2.2, `X` stays a
`P'`-semimartingale with unchanged `C' = C`, and Target 2 gives `ν' = Y · ν`. For the bounded-jump
martingale `M(h) = X(h) − X_0 − B`, `[M(h), Z] ∈ 𝒜_loc(P)`, so §2.2 yields
`B' − B = Z₋⁻¹ ● ⟨M(h), Z⟩`. Split `⟨M(h), Z⟩ = ⟨Xᶜ, Zᶜ⟩ + ⟨M(h)ᵈ, Zᵈ⟩`: Kunita–Watanabe
factorizes `⟨X^{i, c}, Zᶜ⟩ = ((c β)^i Z₋) ● A` with `(βᵀ c β) ● A < ∞` `P'`-a.s. (JS Lemma
III.3.31), while projecting `ΔM(h)ᵈ ΔZ = (h(ΔX) − ΔB)(Z − Z₋)` onto `P̃` yields
`⟨M(h)ᵈ, Zᵈ⟩ = Z₋ h(x)(Y − 1) * ν` with `‖(Y − 1) • h(x)‖ * ν ∈ 𝒜_loc⁺(P')` (JS Lemma III.3.30).
Target 4: since `P' ≪ P` and `P'' ≪ P` with `α' Z' + α'' Z'' = 1`, apply Target 3 to both pairs,
weight by `α' Z'₋` and `α'' Z''₋`, and sum using `α' ⟨Z'ᶜ, Xᶜ⟩ + α'' ⟨Z''ᶜ, Xᶜ⟩ = 0` and
`α' Y' Z'₋ + α'' Y'' Z''₋ = 1`.

*Needs:* §2.1, §2.2; SemimartingaleCharacteristics §1.2, §1.3, §2.1, §3.1, §3.3;
GeneralTheoryOfProcesses §4.3, §4.6; SemimartingaleIntegration §2.2, §8.3; Mathlib
`MeasureTheory.Measure.withDensity`, `MeasureTheory.Measure.rnDeriv`; Tau Ceti
`MeasureTheory.Filtration.nullAugment`.

**Checks.**

- Pure-jump compound Poisson change of rate and jump law (`ν = λ dt ⊗ F`, `ν' = λ' dt ⊗ F'` with
  `F' = f · F`): `Y(t, x) = (λ'/λ) f(x)`, `β = 0`, `C' = 0`, and
  `B'_t − B_t = ∫_0^t ∫ h(x)(λ' f(x) − λ) F(dx) ds`.
- Negative control for `‖(Y − 1) • h(x)‖ * ν ∈ 𝒜_loc⁺(P')`: for the symmetric `3/2`-stable Lévy
  measure `ν(dt, dx) = dt · |x|^{−5/2} 1_{0 < |x| ≤ 1} dx`, constant scaling `Y ≡ 2` gives
  `|h(x)(Y − 1)| * ν_t = t ∫_{|x| ≤ 1} |x|^{−3/2} dx = ∞`, showing that a law `P'` with `ν' = 2 ν`
  cannot satisfy `P' ≪_loc P`.

## Layer 3: Uniformly integrable criteria for Doléans-Dade exponentials with jumps

Uniformly integrable martingale criteria for Doléans-Dade exponentials `ℰ(M)` with jumps—beyond
the continuous-only Novikov/Kazamaki criteria of `StochasticCalculus` §5.4 and disjoint from the
`BMO`/reverse-Hölder theory of `ContinuousTimeHpBMOAndBDG` §§3.2–3.3—together with the constructive
equivalent Girsanov change of measure (Lépingle–Mémin 1978; Kazamaki 1979; Yan 1982;
Protter–Shimbo 2008).

### 3.1 Supermartingale property, Lépingle–Mémin, and Protter–Shimbo criteria

Supermartingale and class-`(D)` characterization of `ℰ(M)`, Lépingle–Mémin predictable and optional
entropy criteria, and the Protter–Shimbo predictable-bracket criterion for `ℰ(M)` with jumps
`ΔM > −1` (Lépingle–Mémin 1978, §§II–III; Protter–Shimbo 2008, Theorem 9).

**Targets.**

1. *Extended exponential and entropy processes in `ℝ≥0∞`.* Define `ennrealExp` (sending `∞ ↦ ∞`),
   `lepingleMeminJumpFun` (`f(x) = (1 + x) log(1 + x) − x` for `x > −1`, `1` at `−1`, `0` below
   `−1`), `lepingleMeminPredictable` (`B^M_t = ½ ⟨Mᶜ⟩_t + (lepingleMeminJumpFun * ν^M)_t`), and
   `lepingleMeminOptional`
   (`A^M_t = ½ ⟨Mᶜ⟩_t + ∑_{s ≤ t} (log(1 + ΔM_s) − ΔM_s / (1 + ΔM_s))`).
2. **Supermartingale property and class-`(D)` / `E[Z_∞] = 1` equivalence** (Lépingle–Mémin 1978,
   §II). For a real local martingale `M` with `M 0 = 0` and `ΔM ≥ −1`, prove that `Z = ℰ(M)` is a
   nonnegative supermartingale converging a.s. to an integrable `Z_∞` with `E[Z_∞] ≤ 1`, and that
   `Z` is a uniformly integrable martingale iff `TauCeti.IsClassD Z 𝓕 P` iff `E[Z_∞] = 1`
   (`doleansDadeExpReal_supermartingale_and_ui_tfae`).
3. **Lépingle–Mémin predictable and optional criteria** (Lépingle–Mémin 1978, §§II–III). For a
   real local martingale `M` with `M 0 = 0` and `ΔM > −1`, prove that `E[exp(B^M_∞)] < ∞` implies
   `ℰ(M)` is a uniformly integrable martingale (`lepingleMemin_predictable`), and that
   `E[exp(A^M_∞)] < ∞` implies `ℰ(M)` is a uniformly integrable martingale
   (`lepingleMemin_optional`).
4. **Protter–Shimbo predictable-bracket criterion** (Protter–Shimbo 2008, Theorem 9, p. 274). For a
   locally square-integrable martingale `M = Mᶜ + Mᵈ` with `M 0 = 0` and `ΔM > −1`, prove that
   `E[exp(½ ⟨Mᶜ⟩_∞ + ⟨Mᵈ⟩_∞)] < ∞` implies `ℰ(M)` is a uniformly integrable martingale
   (`protterShimbo_ui`).

*Route.* Target 2: Fatou's lemma applied along any localizing sequence `τ_n ↑ ∞` of the nonnegative
local martingale `Z = ℰ(M)` shows `Z` is a supermartingale with a.s. limit `Z_∞ ≥ 0` and
`E[Z_∞] ≤ Z_0 = 1`; the TFAE follows from GeneralTheoryOfProcesses §2.3, §2.7 and Scheffé's lemma.
Target 3 (`lepingleMemin_optional`): for `a ∈ (0, 1)`, concavity of `x ↦ log(1 + a x) − a log(1 + x)`
and the elementary bound `log(1 + a x) − a log(1 + x) ≤ (1 − a)(log(1 + x) − x / (1 + x))`
(`x > −1`), together with `−½ a² + ½ a = ½ a(1 − a) ≤ (1 − a) · ½`, give the pointwise inequality
`ℰ(a M)_t ≤ ℰ(M)_t^a · exp(A^M_t)^{1 − a}`. Applying Hölder's inequality with exponents `1/a` and
`1/(1 − a)` across stopping times `τ` yields
`E[ℰ(a M)_τ] ≤ E[ℰ(M)_τ]^a · E[exp(A^M_∞)]^{1 − a} ≤ E[exp(A^M_∞)]^{1 − a}` and uniform
integrability of `ℰ(a M)` for every `a ∈ (0, 1)`; letting `a ↑ 1` gives `E[ℰ(M)_∞] = 1` (Target 2).
For `lepingleMemin_predictable`: localize on `τ_n = inf {t : B^M_t ≥ n}` and consider the
tilted measure `dQ_n = ℰ(M)_{τ_n} dP`, under which `μ^M` has compensator `(1 + x) · ν` (§2.3) and
the `Q_n`-expectation of `log ℰ(M)_{τ_n}` is bounded by `E_{Q_n}[B^M_{τ_n}]`; pairing this with
the `a ∈ (0, 1)` Hölder bound on `a M` (Lépingle–Mémin 1978, §III) yields `E[ℰ(M)_∞] = 1`.
Target 4 (`protterShimbo_ui`): because `M` is a local martingale, `ΔM^p = 0` identically
(GeneralTheoryOfProcesses §4.5), so `⟨Mᵈ⟩ = x² * ν^M` even when `M` has predictable jumps; since
`lepingleMeminJumpFun(x) ≤ x²` for all `x > −1`, we have `B^M_t ≤ ½ ⟨Mᶜ⟩_t + ⟨Mᵈ⟩_t` pointwise,
reducing directly to Target 3.

*Needs:* §2.2, §2.3; SemimartingaleCharacteristics §1.2, §2.1, §4.1; GeneralTheoryOfProcesses
§2.3, §2.6, §2.7, §4.5; SemimartingaleIntegration §2.2, §8.2, §8.3, §9.1; Mathlib `Real.log`,
`Real.exp`; Tau Ceti `TauCeti.IsClassD`.

**Checks.**

- Continuous local martingale `M = Mᶜ` (`ν = 0`): `B^M_t = A^M_t = ½ ⟨Mᶜ⟩_t`, recovering
  Novikov's condition `E[exp(½ ⟨Mᶜ⟩_∞)] < ∞`.
- Compensated Poisson martingale `M_t = c(N_t − λ t)` on `[0, T]` with `c > −1`:
  `B^M_T = λ T ((1 + c) log(1 + c) − c)` is deterministic and finite for every `c > −1`, even as
  `c ↓ −1` where `B^M_T → λ T` (whereas `A^M_T = N_T (log(1 + c) − c / (1 + c))` blows up as
  `c ↓ −1`, showing `B^M` is strictly sharper than `A^M` near `ΔM = −1`).
- Negative control for `ΔM > −1`: for `M_t = −(N_t − t)` on `[0, ∞)` (`ΔM = −1`),
  `ℰ(M)_t = e^t 1_{t < T_1}` is a martingale with `E[ℰ(M)_t] = 1` for every `t`, yet `ℰ(M)_∞ = 0`
  a.s., so `ℰ(M)` is not uniformly integrable.

### 3.2 Kazamaki criteria with jumps and constructive Girsanov change of measure

Lépingle–Mémin jump-penalized Kazamaki criteria, the sharp Yan–Kazamaki criterion for lower-bounded
jumps, and the constructive equivalent Girsanov change of measure from a uniformly integrable
Doléans-Dade exponential (Lépingle–Mémin 1978, §III; Kazamaki 1979; Yan 1982; Sokol 2013).

**Targets.**

1. *Jump-penalized Kazamaki process* (Lépingle–Mémin 1978, §III). Define `kazamakiJumpPenalty`
   (`ψ(x) = (log(1 + x) − ½ x − x / (2(1 + x))) 1_{−1 < x < 0} ≥ 0`) and
   `lepingleMeminKazamakiProcess` (`K^M_t = ½ M_t + ∑_{s ≤ t} ψ(ΔM_s)`).
2. **Lépingle–Mémin Kazamaki criteria with jumps** (Lépingle–Mémin 1978, §III; Sokol 2013). For a
   real local martingale `M` with `M 0 = 0` and `ΔM > −1`, prove that `ℰ(M)` is a uniformly
   integrable martingale under any of: (a) `sup_{τ bdd} E[exp(K^M_τ)] < ∞`; (b) `ΔM ≥ 0` and
   `sup_{τ bdd} E[exp(½ M_τ)] < ∞`; (c) `ΔM ≥ −1 + δ` (`δ ∈ (0, 1]`) and
   `sup_{τ bdd} E[exp(½ M_τ + ((1 − δ)/(2 δ²)) ∑_{s ≤ τ, ΔM_s < 0} (ΔM_s)²)] < ∞`
   (`doleansDadeExpReal_ui_of_kazamaki_jumps`).
3. **Sharp Yan–Kazamaki criterion with lower-bounded jumps** (Lépingle–Mémin 1978, §III; Kazamaki
   1979; Yan 1982). Prove that if `M` has `M 0 = 0`, `ΔM ≥ −1 + δ` (`δ ∈ (0, 1]`), and
   `sup_{τ bdd} E[exp((1 + δ)⁻¹ M_τ)] < ∞`, then `ℰ(M)` is a uniformly integrable martingale
   (`kazamaki_lowerBounded_jumps`).
4. **Constructive Girsanov change of measure with jumps.** Given `X` with characteristics
   `(B, C, ν)` (`C = c ● A`), predictable `(β, Y)` with `0 < Y`, `Ŷ ≤ 1`, **`a = 1 ↔ Ŷ = 1`**,
   `W = Y − 1 + (Ŷ − a)/(1 − a) 1_{a < 1} ∈ G_loc(μ^X)`, and `N = β ● Xᶜ + W * (μ^X − ν)` whose
   exponential `Z = ℰ(N)` is a uniformly integrable martingale, prove that `Z` converges a.s. to a
   strictly positive `Z_∞` with `E[Z_∞] = 1`, `P' = Z_∞ · P` is an equivalent probability measure on
   the same complete filtration `𝓕` with density process `Z`, and `X` has `P'`-characteristics
   `(B', C, Y · ν)` with `B' = B + (c β) ● A + h(Y − 1) * ν` `P'`-a.s.
   (`girsanov_measure_change_from_ui_exp`).

*Route.* Target 2: for `a ∈ (0, 1)`, set `p = a²` and compare `ℰ(a M)_t` against
`ℰ(M)_t^{a²} exp(2 a / (1 + a) · K^M_t)^{1 − a²}` using the elementary bound
`log(1 + a x) − a² log(1 + x) − (a − a²) x ≤ (1 − a²)(2 a / (1 + a)) ψ(x)` for all `x > −1` (where
`ψ(x) = 0` for `x ≥ 0` and `ψ(x) ≤ ((1 − δ)/(2 δ²)) x²` for `−1 + δ ≤ x < 0`); Hölder's inequality
yields uniform integrability of `ℰ(a M)`, and Fatou's lemma plus `[M]_∞ < ∞` a.s. on
`{ℰ(a M)_∞ > 0}` sends `a ↑ 1` to give `E[ℰ(M)_∞] = 1` (§3.1). Target 3: for `a ∈ (0, 1)` set
`p = a² δ / (1 − a(1 − δ)) ∈ (0, a²]` and `q = a / (1 + a δ) < (1 + δ)⁻¹`; direct differentiation
of `g(x) = log(1 + a x) − p log(1 + x) − (a − p) x` gives
`g'(x) = x ((p − a²) − a(a − p) x) / ((1 + a x)(1 + x))`, vanishing at `x = −1 + δ` and showing
`g(x) ≤ 0` for all `x ≥ −1 + δ`, so `ℰ(a M)_t ≤ ℰ(M)_t^p exp(q M_t)^{1 − p}` pointwise; Hölder's
inequality yields uniform integrability of `ℰ(a M)` and `[M]_∞ < ∞` a.s. on `{ℰ(a M)_∞ > 0}`
closes `a ↑ 1` via §3.1. Target 4: uniform integrability gives `E[Z_∞] = 1` (§3.1), while `Y > 0`
and `a = 1 ↔ Ŷ = 1` guarantee `ΔN = W(ΔX) 1_{ΔX ≠ 0} − Ŵ > −1` everywhere (including on
`{ΔX = 0, a < 1}` where `1 − Ŵ = (1 − Ŷ)/(1 − a) > 0`), so `Z_∞ > 0` a.s.
(SemimartingaleCharacteristics §4.1), giving `P ~ P'` and `[𝓕.IsComplete P']` via
`Filtration.IsComplete.of_absolutelyContinuous`; computing `⟨Zᶜ, X^{i, c}⟩` and `M_{μ^X}^P(Z | P̃)`
applies §2.3 to yield `(B', C, Y · ν)`.

*Needs:* §2.1, §2.3, §3.1; SemimartingaleCharacteristics §2.1, §3.1, §4.1;
GeneralTheoryOfProcesses §2.1, §2.3, §2.6; SemimartingaleIntegration §5.3, §8.3; Mathlib
`MeasureTheory.Measure.withDensity`, `MeasureTheory.Filtration.IsComplete.of_absolutelyContinuous`,
`Real.exp`, `Real.log`.

**Checks.**

- Nonnegative jumps `ΔM ≥ 0` (`δ = 1`): `ψ(ΔM) = 0` and `(1 + δ)⁻¹ = 1/2`, recovering the classical
  Kazamaki exponent `1/2`.
- Negative control for naive exponent `1/2` with negative jumps (`δ = 0.01`): for
  `M_t = −(1 − δ)(N_t − t)` stopped at `τ = inf {t : M_t ≤ −L}` or unbounded horizons, `ψ(−1 + δ)`
  diverges like `(2 δ)⁻¹` as `δ ↓ 0`, and `a / (1 + a δ) → (1 + δ)⁻¹ > 1/2`, explaining why either
  the penalty `ψ` or the sharp exponent `(1 + δ)⁻¹` is indispensable.
- Negative control for `a < 1 → Ŷ < 1` in `girsanov_measure_change_from_ui_exp`: for
  `X_t = ξ 1_{t ≥ 1}` with `P(ξ = 1) = 1/2` (`a_1 = 1/2`) and `Y(1, 1) = 2` (`Ŷ_1 = 1`), on
  `{ξ = 0}` (`P`-probability `1/2`) we get `ΔN_1 = −Ŵ_1 = −1` and `Z_1 = 0`, violating `P ≪ P'`.

## Layer 4: Stable subspaces, martingale representation, and extremal measures

Stable subspaces of `ℳ²` and `ℳ¹`, multidimensional continuous stochastic integrals and
projections, projections onto integer-valued random measures, the Jacod–Yor extremal-measure
theorem, and representation theorems for `ℋ`-PIIs, Wiener processes, random measures, and
multivariate point processes (Jacod–Shiryaev Chapter III §4, pp. 178–194; Dellacherie–Meyer Part B
VIII.46–58, pp. 354–367).

### 4.1 Stable subspaces, multidimensional continuous integrals, and projections

Hilbert-space stable subspaces of `ℳ²`, stable subspaces of `ℳ¹` and the Douglas–Dellacherie
extremality theorem, the multidimensional continuous local-martingale integral `H ● Xᶜ` on
`L²_loc(Xᶜ)` and orthogonal projection onto `Xᶜ`, and projection onto an integer-valued random
measure `μ` (Jacod–Shiryaev §§III.4a–III.4b, pp. 178–186; Dellacherie–Meyer VIII.46–57,
pp. 354–366).

**Targets.**

1. *Stable subspaces, extremal measures, and multidimensional continuous integrals* (D&M VIII.47,
   VIII.55–57; JS III.4.3, Theorem III.4.5). Define `IsStableSubspaceM2`, `IsStableSubspaceM1`,
   `IsExtremalMeasure`, `InL2LocCont` (`H` predictable with `(Hᵀ c H) ● A ∈ 𝒜_loc⁺`), and
   `contLocalMartIntegral` (`semimartIntegral (innerSL ℝ)`).
2. **Characterization of stable subspaces of `ℳ²` and Kunita–Watanabe projection** (D&M VIII.47,
   VIII.49–51, pp. 354–358). Prove that a closed subspace `G ⊆ ℳ²` is stable iff it is closed under
   bounded predictable martingale transforms `H_0 X_0 + H ● X`; for stable `G`, prove `Gᗮ` is
   stable and Hilbert orthogonality `⟪X, Y⟫ = 0` to `G` coincides with strong orthogonality plus
   `X_0 Y_0 = 0` a.s. (`stableSubspaceM2_tfae_and_projection`).
3. **Douglas–Dellacherie extremal representation theorem in `ℳ¹`** (D&M VIII.55–57, pp. 363–366).
   When `mΩ = ⨆ t, 𝓕 t`, prove that a stable subspace `G ⊆ ℳ¹` containing `1` equals `⊤` iff every
   bounded càdlàg martingale vanishing at `0` and strongly orthogonal to `G` vanishes a.s., iff `P`
   is extremal in `{Q ≪ P : Q|_{𝓕 0} = P|_{𝓕 0} ∧ ∀ M ∈ G, Martingale M 𝓕 Q}`
   (`stableSubspaceM1_douglasDellacherie_tfae`).
4. **Multidimensional continuous integral and projection onto `X`** (JS Theorems III.4.5 and
   III.4.11, pp. 179–182). For a continuous `d`-dimensional local martingale `X` with
   `⟨X^i, X^j⟩ = c^{ij} ● A` (`A` right-continuous increasing predictable), prove that every
   `H ∈ L²_loc(X)` lies in `L(X)` with `⟨H ● X, K ● X⟩ = (Hᵀ c K) ● A` and
   `H ● X ∈ ℳ² ↔ (Hᵀ c H) ● A ∈ 𝒜⁺`, and every real local martingale `Z` decomposes as
   `Z = H ● X + Y` with `H ∈ L²_loc(X)`, `⟨Yᶜ, X^i⟩ = 0`, and `H ● X` unique up to
   indistinguishability (`contLocalMartIntegral_spec_and_projection`).
5. **Projection onto an integer-valued random measure** (JS Lemma III.4.19 and Theorem III.4.20,
   pp. 184–185). For an integer-valued random measure `μ` with good compensator `ν` and a real
   local martingale `Z`, prove the existence of `U = M_μ^P(ΔZ | P̃)` with `Û = 0` on `{a = 1}` such
   that `W = U + (Û / (1 − a)) 1_{a < 1} ∈ G_loc(μ)` and `Y = Z − W * (μ − ν)` satisfies
   `M_μ^P(ΔY | P̃) = 0` (`localMartingale_projection_on_randomMeasure`).

*Route.* Target 2: closure under stopping and `𝓕 0`-indicators gives closure under elementary
predictable transforms `H_0 X_0 + H ● X`, and `L²`-isometry extends to all bounded predictable `H`;
for `Y ∈ Gᗮ` and `X ∈ G`, `E[X_T Y_T] = E[X^T_∞ Y_∞] = 0` for all stopping times `T` (including
`T = 0` with `1_B` indicators, giving `X_0 Y_0 = 0` a.s.), establishing strong orthogonality.
Target 3: Hahn–Banach represents any continuous functional vanishing on `G` by `N_∞ ∈ L^∞` whose
càdlàg martingale `N_t = E[N_∞ | 𝓕_t]` satisfies `N_0 = 0` (since `1 ∈ G` and `G` is `1_B`-closed)
and `E[M_T N_T] = 0` for all `M ∈ G` and stopping times `T`; conversely, a nonzero bounded `N`
with `|N| ≤ 1/2` and `N_0 = 0` yields `P^± = (1 ± N_∞) · P`, contradicting extremality of `P`.
Target 4: approximate `H ∈ L²_loc(X)` in `L²(c ● A)` by bounded predictable `H^n` via
`τ_k = inf {t : (Hᵀ c H) ● A_t ≥ k}` and use `ℳ²`-completeness (SemimartingaleIntegration §2.1,
§7.5); projection solves `c H = g` for the Kunita–Watanabe density `d⟨Zᶜ, X^i⟩ = g^i dA` via
measurable Moore–Penrose pseudoinverse on `ℝ^d` (JS Lemma III.4.12). Target 5: localize `Z` to
`ℳ²` so `∑ (ΔZ)² ∈ 𝒜⁺` yields `U = M_μ^P(ΔZ | P̃)` by Radon–Nikodym on `P̃` (JS Lemma III.4.19);
bounding `C'(W)` via SemimartingaleCharacteristics §2.2 places `W ∈ G_loc(μ)` and gives
`M_μ^P(ΔZ − W̃ | P̃) = U − (W − Ŵ) = 0`.

*Needs:* §2.3; SemimartingaleCharacteristics §1.2, §1.3, §2.1, §2.2; GeneralTheoryOfProcesses
§2.1, §2.3, §4.5; SemimartingaleIntegration §2.1, §2.2, §2.3, §5.3, §7.3, §7.5, §8.3; Mathlib
`Submodule.orthogonal`, `WeakDual`, `Matrix.PosSemidef`.

**Checks.**

- `d = 2`, degenerate rank-1 continuous martingale `X = (W, W)` (`c = ((1, 1), (1, 1))`, `A_t = t`):
  `H = (f, −f)` with `∫ f² = ∞` still satisfies `Hᵀ c H = 0`, so `H ∈ L²_loc(X)` with `H ● X = 0`.
- Negative control for `X_0 Y_0 = 0` and `N_0 = 0`: because `IsStronglyOrthogonal M N` asserts
  `Martingale (M * N)`, the constant martingale `N ≡ 1` is strongly orthogonal to every martingale
  `M`; on trivial `Ω = Unit`, omitting `N 0 = 0` breaks `stableSubspaceM1_douglasDellacherie_tfae`
  and omitting `X.out 0 * Y.out 0 = 0` breaks `stableSubspaceM2_tfae_and_projection`.

### 4.2 Predictable representation property and the Jacod–Yor theorem

Canonical orthogonal projection relative to `(Xᶜ, μ^X)`, the predictable representation property,
and the Jacod–Yor fundamental equivalence with extremal points of `𝒮(ℋ, X | P_H; B, C, ν)`
(Jacod–Shiryaev §III.4c, pp. 186–190; Dellacherie–Meyer VIII.57–58, pp. 365–367).

**Targets.**

1. *Predictable representation properties* (JS Definitions III.4.22 and III.4.35, pp. 186, 192).
   Define `HasRepresentationProperty` (`M = M_0 + H ● Xᶜ + W * (μ^X − ν)` with `H ∈ L²_loc(Xᶜ)`
   and `W ∈ G_loc(μ^X)`) and `HasRMRepresentationProperty` (`M = M_0 + W * (μ − ν)`).
2. **Canonical orthogonal projection and bounded-martingale criterion** (JS Lemma III.4.24 and
   Corollary III.4.27, pp. 186–188). Prove that every real local martingale `M` decomposes uniquely
   as `M_0 + H ● Xᶜ + W * (μ^X − ν) + N` with `N_0 = 0`, `⟨Nᶜ, X^{i, c}⟩ = 0`, and
   `M_{μ^X}^P(ΔN | P̃) = 0`, and prove the 3-way equivalence of `HasRepresentationProperty`,
   vanishing of all orthogonal local martingales, and vanishing of all bounded orthogonal
   martingales (`localMartingale_canonical_projection_and_bounded_criterion`).
3. **Jacod–Yor fundamental representation theorem** (JS Theorem III.4.29 and Corollary III.4.31,
   pp. 189–190; D&M VIII.57–58). On a raw right-continuous filtration `𝓕₀` with `mΩ = ⨆ t, 𝓕₀ t`
   and `P ∈ 𝒮(ℋ, X | P_H; B, C, ν)`, prove the 4-way equivalence (`jacodYor_representation_tfae`)
   of: (i) `HasRepresentationProperty` on `(𝓕₀.nullAugment P, P.completion)` and `𝓕₀ 0 = ℋ` mod
   `P`; (ii) `P` is extremal in `𝒮(ℋ, X | P_H; B, C, ν)`; (iii) `P` is the unique solution `Q ∈ 𝒮`
   with `Q ≪_loc P`; (iv) `P` is the unique solution `Q ∈ 𝒮` with `Q ≪ P`.

*Route.* Target 2 combines the continuous projection onto `Xᶜ` and the random-measure projection
onto `μ^X` from §4.1 (continuous and purely discontinuous local martingales are orthogonal,
SemimartingaleCharacteristics §1.1); if every bounded orthogonal martingale vanishes, any
orthogonal local martingale `N` is localized to bounded-jump martingales and annihilated via
`stableSubspaceM1_douglasDellacherie_tfae` (§4.1). Target 3: `(i) ⇒ (iii)` uses §2.3: if
`Q ∈ 𝒮` has `Q ≪_loc P` with density `Z`, unchanged characteristics force `⟨Zᶜ, Xᶜ⟩ = 0` and
`M_{μ^X}^P(ΔZ | P̃) = 0`, while `𝓕₀ 0 = ℋ` mod `P` forces `Z_0 = 1`, so `(i)` yields `Z ≡ 1` and
`Q = P`. `(iii) ⇒ (iv) ⇒ (ii)` is immediate from `P = α Q + (1 − α) R ⇒ Q ≪ P, R ≪ P`. For
`(ii) ⇒ (i)`, any nonzero bounded martingale `N` with `|N| ≤ 1/2` that is either orthogonal to
`(Xᶜ, μ^X)` with `N_0 = 0` or an `𝓕₀ 0`-martingale with `E[N_0 | ℋ] = 0` produces distinct
solutions `P^± = (1 ± N_∞) · P ∈ 𝒮` (by §2.3) with `P = ½ P^+ + ½ P^−`, contradicting extremality.

*Needs:* §1.2, §2.1, §2.3, §4.1; SemimartingaleCharacteristics §1.1, §2.1, §3.1;
GeneralTheoryOfProcesses §4.9; Mathlib `MeasureTheory.Measure.withDensity`, `List.TFAE`.

**Checks.**

- Uniqueness of `𝒮(ℋ, X | P_H; B, C, ν)` trivially implies (iii), yielding `HasRepresentationProperty`
  and `𝓕₀ 0 = ℋ` mod `P` as an immediate corollary (JS Corollary III.4.31).
- Negative control for `𝓕₀ 0 = ℋ` mod `P`: if `𝓕₀ 0 = σ(U)` with a fair coin `U` independent of
  Brownian motion `W` and `ℋ = ⊥`, then `P = ½ P(· | U = 0) + ½ P(· | U = 1)` is not extremal in
  `𝒮(⊥, W | δ_0; 0, t, 0)` and the martingale `M_t = U − 1/2` is not representable as `H ● W`.

### 4.3 Representation theorems for conditionally independent increments, Wiener processes, random measures, and multivariate point processes

Specializations of the Jacod–Yor theorem to `ℋ`-PIIs, Lévy and Wiener processes, general
integer-valued random measures, and multivariate point processes (Jacod–Shiryaev §III.4d,
pp. 190–194; Dellacherie–Meyer VIII.62).

**Targets.**

1. **Predictable representation for `ℋ`-PIIs, Lévy processes, and Wiener processes** (JS Theorems
   III.4.33–III.4.34, pp. 190–191; D&M VIII.62). On `(Ω, mΩ, 𝓕₀)` generated by `(ℋ, X)` with
   `Measurable[ℋ] (X 0)` and `ℋ`-measurable admissible characteristics `(B, C, ν)` (`C = c ● A`),
   prove `HasRepresentationProperty` on `(𝓕₀.nullAugment P, P.completion)` (specializing to Itô's
   Brownian martingale representation when `ν = 0`), together with the Blumenthal `0`–`1` law
   (`ℋ` `P`-trivial `→` `𝓕₀ 0` `P`-trivial) (`representation_conditionalPII_and_wiener`).
2. **Random-measure Jacod–Yor theorem and Stieltjes representation for multivariate point
   processes** (JS III.4.35–III.4.38, Theorem III.4.37, pp. 192–194). On `(Ω, mΩ, 𝓕₀)` with
   `mΩ = ⨆ t, 𝓕₀ t`, prove that `HasRMRepresentationProperty` together with `𝓕₀ 0 = ℋ` mod `P` is
   equivalent to extremality of `P` in `𝒮(ℋ, μ | P_H; ν)`; deduce that for a multivariate point
   process `μ` under `IsGeneratedByRM 𝓕₀ ℋ μ`, `HasRMRepresentationProperty` holds and every local
   martingale has locally integrable finite variation of pathwise Stieltjes form
   `M = M_0 + W * μ − W * ν` with `|W| * μ ∈ 𝒜_loc⁺`
   (`representation_randomMeasure_and_multivariatePointProcess`).

*Route.* Target 1 combines the `ℋ`-PII uniqueness theorem (§1.2) with the Jacod–Yor theorem (§4.2):
uniqueness forces extremality, giving both `HasRepresentationProperty` and `𝓕₀ 0 = ℋ` mod `P`
(which yields the Blumenthal `0`–`1` law when `ℋ` is `P`-trivial). Target 2: the random-measure
Jacod–Yor equivalence repeats the perturbation argument of §4.2 using §2.3 (`girsanov_randomMeasure`)
and §4.1 (`localMartingale_projection_on_randomMeasure`); applying it to the uniqueness theorem
for multivariate point processes (§1.1) yields `HasRMRepresentationProperty`, and JS Lemma III.4.38
shows every `W ∈ G_loc(μ)` for a multivariate point process satisfies `|W| * μ ∈ 𝒜_loc⁺`, collapsing
`W * (μ − ν)` to the pathwise Stieltjes difference `W * μ − W * ν`.

*Needs:* §1.1, §1.2, §2.3, §4.1, §4.2; SemimartingaleCharacteristics §1.3, §2.1, §5.4;
Tau Ceti `MeasureTheory.Filtration.nullAugment`.

**Checks.**

- Standard `d`-dimensional Brownian motion (`ℋ = ⊥`, `B = 0`, `C_t = t I_d`, `ν = 0`):
  `representation_conditionalPII_and_wiener` gives `M_t = M_0 + H ● W_t` and `P`-triviality of
  `𝓕₀ 0` (Blumenthal's `0`–`1` law).
- Standard Poisson process `N_t` of rate `λ`: `representation_randomMeasure_and_multivariatePointProcess`
  gives `M_t = M_0 + ∫_0^t W_s dN_s − λ ∫_0^t W_s ds` with `∫_0^t |W_s| dN_s < ∞` a.s.

## Layer 5: Explicit computation of the density process

Explicit Doléans-Dade representation of the density process `Z` on its predictable Hellinger domain
`Δ` both under the martingale representation property and under local uniqueness, with canonical
applications to PIIs, one-dimensional generalized diffusions, and point processes
(Jacod–Shiryaev Chapter III §5, pp. 194–206).

### 5.1 Hellinger domain and density process under the representation property

The predictable compatibility time `σ`, generalized Hellinger process `H` (equal to `∞` for
`t ≥ σ`), domain `Δ`, log-density local martingale `N`, explicit density formula `Z = Z_0 · ℰ(N)`
on `Δ` (`Z = 0` outside `Δ`), and stability of representation and extremality under `P' ≪_loc P`
(Jacod–Shiryaev §§III.5a–III.5b, pp. 194–198).

**Targets.**

1. *Hellinger domain and log-density integrand* (JS eqs. III.5.6–III.5.12, pp. 195–196). Define
   `densityCompatibilityTime` (`σ = inf {t : Ŷ_t > 1 or (a_t = 1 and Ŷ_t < 1)}`),
   `densityHellingerProcess` (equal to
   `(βᵀ c β) ● A + (1 − √Y)² * ν + ∑_{s ≤ t} (√(1 − a_s) − √(1 − Ŷ_s))²` on `{t < σ}` and `∞`
   for `t ≥ σ`), `densityDomain` (`Δ = [[0, σ[[ ∩ ⋃_n [[0, T_n]]`, `T_n = inf {t : H_t ≥ n}`), and
   `densityJumpIntegrand` (`V = (Y − 1 + (Ŷ − a)/(1 − a) 1_{a < 1}) 1_{[[0, σ[[}`).
2. **Construction of the log-density martingale `N` on `Δ`** (JS Proposition III.5.10, p. 195).
   Prove that there exists a process `N`, unique up to `P`-indistinguishability on `Δ`, such that
   `N^S = (β 1_{[[0, S]]}) ● Xᶜ + (V 1_{[[0, S]]}) * (μ^X − ν)` with `Δ(N^S) ≥ −1` for every
   stopping time `S` with `[[0, S]] ⊆ Δ` (`exists_densityLogMartingale_on_domain`).
3. **Explicit density process under the representation property** (JS Lemma III.5.17, Theorem
   III.5.19, Corollary III.5.22, pp. 196–197). Under `P' ≪_loc P` on a raw right-continuous `𝓕₀`
   with density process `Z` and `HasRepresentationProperty` under `P`, prove that
   `Z = Z_0 + (Z₋ β) ● Xᶜ + (Z₋ V) * (μ^X − ν)`, `Z_t = Z_0 · ℰ(N^S)_t` on every `[[0, S]] ⊆ Δ`,
   and `Z = 0` outside `Δ` (`densityProcess_of_representationProperty`).
4. **Stability of representation and extremality under `P' ≪_loc P`** (JS Theorem III.5.24,
   p. 198). Prove that `P' ≪_loc P` transfers `HasRepresentationProperty` from `P` to `P'`, and
   when `mΩ = ⨆ t, 𝓕₀ t` transfers extremality of `P` in `𝒮(ℋ, X | P_H; B, C, ν)` to extremality
   of `P'` in `𝒮(ℋ, X | P'_H; B', C, Y · ν)`
   (`hasRepresentationProperty_and_extremality_of_isLocallyAbsCont`).

*Route.* Target 2: on `[[0, S]] ⊆ Δ`, `H_S < ∞` gives `(βᵀ c β) 1_{[[0, S]]} ● A ∈ 𝒜_loc⁺` (so
`β 1_{[[0, S]]} ∈ L²_loc(Xᶜ)`) and the elementary inequality `(1 − √y)² ≥ c (|y − 1|² ∧ |y − 1|)`
bounds `C'(V 1_{[[0, S]]})` (SemimartingaleCharacteristics §2.2) by a multiple of `H_S`, yielding
`V 1_{[[0, S]]} ∈ G_loc(μ^X)` with `Δ(N^S) = Ṽ ≥ −1`; patching across exhausting stopping times
`S_n` builds `N` uniquely on `Δ`. Target 3: by `HasRepresentationProperty`,
`Z = Z_0 + H ● Xᶜ + W * (μ^X − ν)`. Matching `⟨Zᶜ, X^{i, c}⟩` and `M_{μ^X}^P(ΔZ | P̃)` (§2.3)
against uniqueness of the canonical projection (§4.2) forces `H = Z₋ β` and `W = Z₋ V` on
`{Z₋ > 0}` (and `0` on `{Z₋ = 0}`). Hence `Z` solves `dZ = Z₋ dN^S` on every `[[0, S]] ⊆ Δ`,
yielding `Z = Z_0 · ℰ(N^S)` (SemimartingaleCharacteristics §4.1); stopping at
`R_n = inf {t : Z_t ≤ 1/n}` shows `[[0, R[[ ⊆ Δ` and `Z = 0` outside `Δ` (JS Lemma III.5.17).
Target 4: represent `(M' Z)^{T_n}` under `P` via §2.2 and `HasRepresentationProperty`, substitute
the representation of `Z` from Target 3, and integrate by parts to extract `P'`-integrands
`(H', W')`; extremality transfer then follows directly from Jacod–Yor (§4.2).

*Needs:* §2.1, §2.2, §2.3, §4.1, §4.2; SemimartingaleCharacteristics §2.1, §2.2, §4.1;
GeneralTheoryOfProcesses §1.1; SemimartingaleIntegration §8.2; Mathlib `Real.sqrt`.

**Checks.**

- Pure diffusion (`ν = 0`, `C_t = ∫_0^t c_s ds`): `σ = ⊤`, `H_t = ∫_0^t β_sᵀ c_s β_s ds`,
  `Δ = {t : H_t < ∞}`, `N_t = ∫_0^t β_s dXᶜ_s`, and `Z_t = Z_0 exp(N_t − ½ H_t) 1_Δ(t)`.
- Single deterministic jump at `t = 1` with `a_1 = 1` and `Ŷ_1 < 1`: `σ = 1`, `H_t = ∞` for all
  `t ≥ 1`, `Δ = [[0, 1[[`, and `Z` vanishes identically from `t = 1` onward.

### 5.2 Density process under local uniqueness and canonical examples

Strict domain exhaustion, sufficient conditions for `P' ≪_loc P` and explicit density process under
local uniqueness, and canonical formulas for PIIs, 1D generalized diffusions, and quasi-left-continuous
point processes (Jacod–Shiryaev §§III.5c–III.5d, pp. 198–206; Liptser–Shiryaev 1977).

**Targets.**

1. *Strict exhaustion of `Δ`* (JS Hypothesis III.5.29, p. 199). Define `HasStrictDomainExhaustion`:
   `densityDomain` coincides up to a `P`-evanescent set with `⋃_n [[0, σ_n]]` for strict stopping
   times `σ_n` of `𝓕_raw`.
2. **Explicit density and `P' ≪_loc P` under local uniqueness** (JS Theorems III.5.32 and
   III.5.34, Lemmas III.5.27 and III.5.30, pp. 198–200). When `(B', C, Y · ν)` is given identically
   by the Girsanov formulas from `(B, C, ν)` and `(β, Y)` (with finite integrals),
   `HasStrictDomainExhaustion` holds, and `HasLocalUniqueness` holds for
   `𝒮(ℋ, X | P'_H; B', C, Y · ν)` with solution `P'`, prove that `P'_H ≪ P_H`, `σ = ⊤` `P'`-a.s.,
   and `P'(H_t < ∞) = 1` for all `t` imply `P' ≪_loc P`, with `Z_t = (dP'_H/dP_H) ℰ(N^S)_t` on
   `[[0, S]] ⊆ Δ` and `Z = 0` outside `Δ` (`densityProcess_of_localUniqueness`).
3. **Canonical PII, 1D generalized diffusion, and point-process densities** (JS Theorems III.5.35,
   III.5.38, III.5.43, III.5.45, pp. 200–205).
   - *PIIs* (`densityProcess_pii`): for canonical PIIs related by deterministic `(β, Y)` with
     `P' ≪_loc P`, each stopped log-martingale `N^s` on `Δ` is a `P`-filtered PII and
     `Z_t = Z_0 ℰ(N^s)_t` for `t ≤ s`.
   - *1D generalized diffusions* (`densityProcess_generalizedDiffusion`): for standard Brownian
     motion `P` and `dX = b_t dt + dW` under `P'` (`X_0 = 0`, `∫_0^t |b_s| ds < ∞` everywhere) with
     `T = inf {t : ∫_0^t b_s² ds = ∞}`, prove: (a) `P' ≪_loc P` implies `P'(T = ∞) = 1`,
     `Z_t = exp(∫_0^t b_s dX_s − ½ ∫_0^t b_s² ds)` on `t ≤ S < T`, and `Z_t = 0` for `t ≥ T`;
     (b) `P ≪_loc P' ↔ P(T = ∞) = 1`; (c) `P(T = ∞) = P'(T = ∞) = 1` implies `P ~_loc P'`;
     (d) `∀ ω, T ω = ⊤` implies `HasLocalUniqueness` for `P'`.
   - *Quasi-left-continuous point processes* (`densityProcess_multivariatePointProcess`): for a
     point process `N` under `IsGeneratedByRM 𝓕₀ ℋ (jumpMeasure N)` with continuous `P`-compensator
     `A` and `P'`-compensator `y ● A`, prove that `P' ≪_loc P` yields
     `Z_t = Z_0 exp(−((y − 1) ● A)_t) ∏_{T_n ≤ t} y_{T_n}` for `t < inf {s : y ● A_s = ∞}` and `0`
     thereafter.

*Route.* Target 2: build `Z_n = (dP'_H / dP_H) ℰ(N^{σ_n})` via §5.1 where `σ_n` strictly exhausts
`Δ`. Because `H_{σ_n} ≤ n`, Lépingle–Mémin (§3.1, JS Lemma III.5.27) proves `Z_n` is a uniformly
integrable martingale, defining `Q_n = Z_{n, ∞} · P`. Constructive Girsanov (§3.2) shows `Q_n`
solves the stopped martingale problem for `(B'^{σ_n}, C^{σ_n}, (ν')^{σ_n})`, so `HasLocalUniqueness`
forces `Q_n = P'` on `(𝓕_raw)_{σ_n}`. Because `P'(σ = ⊤) = 1` and `P'(H_t < ∞) = 1` imply
`σ_n ↑ ∞` `P'`-a.s., §2.1 gives `P' ≪_loc P` with density `Z = Z_n` on `[[0, σ_n]]` and `Z = 0`
outside `Δ`. Target 3: `densityProcess_pii` combines §1.3 (`hasLocalUniqueness_pii`), §4.3, and
§5.1 with SemimartingaleCharacteristics §5.2; `densityProcess_generalizedDiffusion` applies Target 2
and §5.1 using Brownian representation (§4.3) and `H_t = ∫_0^t b_s² ds`;
`densityProcess_multivariatePointProcess` applies §4.3 (multivariate point-process representation)
and §5.1 with `a = 0`, `Y = y`, `V = y − 1`, expanding `ℰ((y − 1) ● (N − A))` via
SemimartingaleCharacteristics §4.1.

*Needs:* §1.1, §1.3, §2.1, §3.1, §3.2, §4.3, §5.1; SemimartingaleCharacteristics §4.1, §5.2;
GeneralTheoryOfProcesses §0.2, §4.1; SemimartingaleIntegration §5.3; SkorokhodSpace §1.4;
Mathlib `MeasureTheory.Measure.rnDeriv`, `Real.exp`, `finprod`; Tau Ceti `TauCeti.Cadlag`,
`TauCeti.nnvolume`, `MeasureTheory.Filtration.nullAugment`.

**Checks.**

- Constant-rate Poisson point process (`A_t = λ t`, `y ≡ λ'/λ > 0`): `T = ⊤`, and
  `densityProcess_multivariatePointProcess` gives `Z_t = Z_0 exp(−(λ' − λ) t) (λ'/λ)^{N_t}`.
- Negative control for `σ = ⊤` `P'`-a.s. (and `H_t = ∞` on `t ≥ σ`): for the deterministic jump
  `X_t = 1_{t ≥ 1}` under `P` (`a_1 = 1`), setting `Y ≡ 0` gives `ν' = 0`, `B' = 0`, and `P' = δ_0`
  with `σ ≡ 1` and `P'|_{𝓕₀ 1} ⊥ P|_{𝓕₀ 1}`—confirming that `H_t = ∞` for `t ≥ σ` (equivalently
  `σ = ⊤` `P'`-a.s.) is essential in `densityProcess_of_localUniqueness`.
- Negative control for `P(T = ∞) = 1` in `densityProcess_generalizedDiffusion`: for a 3D Bessel
  drift `b_t(ω) = 1 / ω_t` started at `0`, `P'(T = ∞) = 1` while `P(T < ∞) = 1`, giving
  `P' ≪_loc P` without `P ≪_loc P'`.

## Layer 6: Vector integrals via characteristics, σ-martingale criteria, and Esscher change of measure

Predictable characteristic criteria for `H ∈ L(X)` and the characteristics of `H ● X`,
characteristic criteria and Σ-localization for σ-martingales, and Laplace cumulant processes and
Esscher changes of measure (Jacod–Shiryaev Chapter III §§6–7, pp. 206–226; Kallsen–Shiryaev 2002).

### 6.1 Predictable characteristic criterion for vector integrals and characteristics of stochastic integrals

Good differential factorizations, explicit characterization of the vector stochastic integrability
class `L(X)` in terms of `(A, b, c, K)`, and explicit characteristics of the real semimartingale
`H ● X` (Jacod–Shiryaev §III.6d Theorem III.6.30, Proposition III.6.22a, and §III.7a eq. III.7.13,
pp. 210–214, 219–220).

**Targets.**

1. *Good differential factorizations and integrability functional `v(H)`* (JS Proposition II.2.9,
   Theorem III.6.30, p. 212). Bundle the differential factorization properties of
   `SemimartingaleCharacteristics` §3.1 into `IsGoodFactorization` (`A, b, c, K` with `K({0}) = 0`,
   `∫ (‖x‖² ∧ 1) dK ≤ 1`, `ΔA > 0 → b = ∫ h dK`, `ΔA · K(ℝ^d) ≤ 1`, `B = b ● A`, `C = c ● A`,
   `ν = dA ⊗ K`). Define `vectorIntegralCharVar` in `ℝ≥0∞` with `D_s = {x : |⟪H_s, x⟫| ≤ 1}`:
   `v(H)_s = H_sᵀ c_s H_s + (∫ (1 ∧ |⟪H_s, x⟫|²) K_s(dx) − ΔA_s (∫_{D_s} ⟪H_s, x⟫ K_s(dx))²) + |⟪H_s, b_s⟫ + ∫ (1_{D_s}(x) ⟪H_s, x⟫ − ⟪H_s, h(x)⟫) K_s(dx)|`
   (guarding divergent `driftInt` to `∞`).
2. **Predictable characteristic criterion for `H ∈ L(X)` and continuous-part identity** (JS
   Theorem III.6.30 and Proposition III.6.22a, pp. 210–212). Prove that a predictable `H` satisfies
   `IsSemimartIntegrable (innerSL ℝ) H X 𝓕 P` iff `∫_{(0, t]} v(H)_s dA_s < ∞` a.s. for all `t`,
   and that `H ∈ L(X)` implies `H ∈ L²_loc(Xᶜ)` and `(H ● X)ᶜ ≡ H ● Xᶜ`
   (`isSemimartIntegrable_iff_vectorIntegralCharVar`).
3. **Characteristics of `H ● X`** (JS §III.7a, eq. III.7.13, p. 220). For `H ∈ L(X)` and any 1D
   truncation function `h'`, prove that `Y = H ● X` has characteristics `(B', C', ν')` with
   `B' = b' ● A` a.s. (`b'_s = ⟪H_s, b_s⟫ + ∫ (h'(⟪H_s, x⟫) − ⟪H_s, h(x)⟫) K_s(dx)`),
   `C' = (Hᵀ c H) ● A` a.s., and `ν' = ((s, x) ↦ (s, ⟪H_s, x⟫))_* ν` restricted to `ℝ≥0 × ({0}ᶜ)`
   (`characteristics_vectorSemimartIntegral`).

*Route.* Target 2: combine the canonical representation of `X` (SemimartingaleCharacteristics §3.3)
with the control-integrability characterization of `L(X)` (SemimartingaleIntegration §§7.3–7.5):
`H ∈ L(X)` iff `H ∈ L²_loc(Xᶜ)` (finiteness of `Hᵀ c H ● A`), `⟪H, x⟫ 1_D ∈ G_loc(μ^X)`
(finiteness of `C'(⟪H, x⟫ 1_D)`, matching `jumpVarTerm` since `ΔA_s · K_s(ℝ^d) ≤ 1` ensures
nonnegativity by Cauchy–Schwarz, SemimartingaleCharacteristics §2.2), `∑_{s ≤ t} 1_{|⟪H_s, ΔX_s⟫| > 1} < ∞`
(controlled by `∫ (1 ∧ ⟪H_s, x⟫²) K_s(dx) dA_s < ∞`), and the residual drift has finite variation
(finiteness of `driftTerm ● A`). Target 3: `Δ(H ● X)_s = ⟪H_s, ΔX_s⟫` (SemimartingaleIntegration
§5.4) yields `ν'` (restricting off `{0}` removes zero inner-product jumps), `(H ● X)ᶜ = H ● Xᶜ`
(Target 2 and §4.1) yields `C'`, and truncation comparison yields `B'` via
SemimartingaleCharacteristics §§3.2–3.3.

*Needs:* §4.1; SemimartingaleCharacteristics §1.2, §2.2, §3.1, §3.2, §3.3;
GeneralTheoryOfProcesses §0.3, §4.1, §4.3; SemimartingaleIntegration §5.3, §5.4, §7.3, §7.5,
§8.5; Mathlib `MeasureTheory.Measure.map`, `MeasureTheory.Measure.restrict`.

**Checks.**

- `d = 2` cancelling drift/diffusion integral (`X = (t + W_t, t + W_t)`, `H = (f_t, −f_t)` with
  `∫_0^1 |f_t| dt = ∞`): `Hᵀ c H = 0`, `⟪H, b⟫ = 0`, `K = 0`, so `v(H) = 0` and `H ∈ L(X)` even
  though neither coordinate `f_t` is integrable against `X^1` or `X^2` individually.
- `d = 2` with `H_s = (1, 0)` and `X` jumping along `(0, 1)`: `⟪H_s, (0, 1)⟫ = 0`, so restricting
  the pushforward of `ν` to `ℝ≥0 × ({0}ᶜ)` removes the artificial atom at `0` and preserves
  `ν'(ℝ≥0 × {0}) = 0`.

### 6.2 Characteristic criterion for σ-martingales and Σ-localization

Equivalence of σ-martingales, Σ-localized martingales, and `ℋ¹`-martingale transforms, stability
under Σ-localization and vector stochastic integration, and the characteristic criterion for
σ-martingales and local martingales (Jacod–Shiryaev §III.6e, pp. 214–217; Ansel–Stricker 1994).

**Targets.**

1. *Σ-localized martingales* (JS Definition III.6.33, p. 214). Define `IsSigmaLocalizedMartingale`:
   a semimartingale `X` with increasing predictable sets `E_n ↑ ℝ≥0 × Ω` such that each
   `1_{E_n} ● X` is a uniformly integrable martingale.
2. **Equivalence with `IsSigmaMartingale`, `ℋ¹`-integrator form, and stability** (JS Propositions
   III.6.34 and III.6.42, Theorem III.6.41, pp. 215–217). Consuming `IsSigmaMartingale` from
   SemimartingaleIntegration §5.6, prove the 3-way equivalence of `IsSigmaMartingale X 𝓕 P`,
   `IsSigmaLocalizedMartingale X 𝓕 P`, and representation `X^i − X_0^i ≡ K⁻¹ ● N^i` with
   `ℋ¹`-martingales `N^i` (`E[[N^i]_∞^{1/2}] < ∞`) and `0 < K ≤ 1` predictable; prove closure of
   `IsSigmaMartingale` under Σ-localization and stability under `H ● X` for every `H ∈ L(X)`
   (`isSigmaMartingale_iff_sigmaLocalized_and_stable`).
3. **Characteristic criterion for σ-martingales and local martingales** (JS Proposition III.6.35,
   Remark III.6.39, p. 216; Ansel–Stricker 1994). Under `IsGoodFactorization 𝓕 h B C ν A b c K`,
   prove that `X` is a σ-martingale iff `P(dω) dA_t(ω)`-a.e.: (i) `∫ (‖x‖² ∧ ‖x‖) K_t(dx) < ∞`,
   (ii) `b_t + ∫ (x − h(x)) K_t(dx) = 0`, and (iii) `ΔA_t > 0 → ∫ x K_t(dx) = 0`. Deduce that
   `X − X_0 ∈ ℳ_loc` iff `X` is a special σ-martingale, every real σ-martingale bounded from below
   is a local martingale, and every stationary `PIIS` σ-martingale is a true martingale
   (`isSigmaMartingale_and_isLocalMartingale_iff_characteristics`).

*Route.* Target 2: if `X = φ⁻¹ ● M` (`M ∈ ℳ_loc`, `φ > 0` predictable), taking
`E_n = {φ ≥ 1/n} ∩ [[0, τ_n]]` where `τ_n` reduces `M` to a UI martingale gives
`IsSigmaLocalizedMartingale`; conversely, given `E_n ↑ ℝ≥0 × Ω` with `1_{E_n} ● X` UI martingales,
weighting `K = ∑_n c_n 1_{E_n \ E_{n−1}} ∈ (0, 1]` with rapidly decaying `c_n > 0` makes
`N = K ● X` an `ℋ¹`-martingale (JS Proposition III.6.34). Closure under Σ-localization takes
diagonal predictable sets, and vector-integral stability applies §6.1 (`characteristics_vectorSemimartIntegral`)
with Target 3 (or restricts to `E_n ∩ {‖H‖ ≤ n}`). Target 3: applying SemimartingaleCharacteristics
§3.3 to `1_{E_n} ● X` (characteristics `1_{E_n} (b, c, K) ● A` by §6.1) equates local-martingale
property of `1_{E_n} ● X` with (i)–(iii) `dP dA`-a.e.; `X − X_0 ∈ ℳ_loc ↔ IsSigmaMartingale X ∧ IsSpecialSemimartingale X`
follows from SemimartingaleCharacteristics §3.3; Ansel–Stricker uses Fatou's lemma on
`1_{E_n} ● Y ≥ m`; for stationary `PIIS`, deterministic time-homogeneous `K` makes pointwise
`∫ (‖x‖² ∧ ‖x‖) dK < ∞` automatically integrable on `[0, t]`, so `X` is a true martingale.

*Needs:* §6.1; SemimartingaleCharacteristics §3.1, §3.3, §5.2; GeneralTheoryOfProcesses §1.2,
§2.3, §2.6; SemimartingaleIntegration §3.2, §5.3, §5.4, §5.6, §8.2; Mathlib `Real.sqrt`,
`List.TFAE`.

**Checks.**

- Emery's σ-martingale that is not a local martingale (`X_t = ∑_{n ≥ 1} ξ_n 1_{t ≥ T_n}` with
  independent mean-zero jumps scaled by a non-integrable predictable factor): (i)–(iii) hold
  `dP dA`-a.e. while `(|x|² ∧ |x|) * ν ∉ 𝒜_loc⁺`, so `X` is a σ-martingale that is neither special
  nor a local martingale.
- Lower-bounded σ-martingale `Y ≥ 0`: automatically a local martingale and supermartingale.

### 6.3 Laplace cumulant processes and Esscher change of measure

Laplace cumulant density `κ(θ)`, Laplace cumulant process `K̃^X(θ)`, modified Laplace cumulant
`K^X(θ)`, Doléans-Dade representation and Girsanov characteristics of the Esscher density
`Z^θ = exp(θ ● X − K^X(θ))`, and Esscher martingale criteria for `e^{X^i − X_0^i}` and `X − X_0`
(Jacod–Shiryaev §§III.7a–III.7b, pp. 217–226; Kallsen–Shiryaev 2002).

**Targets.**

1. *Laplace cumulants and Esscher density* (JS Definitions III.7.2a–b, eqs. III.7.3, III.7.6,
   III.7.17, III.7.25; Kallsen–Shiryaev 2002). Define `laplaceCumulantDensity` (`κ(θ)`),
   `IsLaplaceCumulant` (canonical predictable finite-variation drift `K̃^X(θ)` of
   `ℒog(exp(θ ● X))`), `modifiedLaplaceCumulant` (`K^X(θ) = log ℰ(K̃^X(θ))`), `esscherDensity`
   (`Z^θ = exp(θ ● X − K^X(θ))`), and `esscherJumpIntegrand`
   (`W^θ(t, x) = (e^{⟪θ_t, x⟫} − 1) / (1 + ΔK̃^X(θ)_t)`).
2. **Characteristic formula for Laplace cumulants and exponential compensator** (JS Theorem III.7.4
   and Proposition III.7.14, pp. 218–221; Kallsen–Shiryaev 2002, Theorem 2.18). Under
   `IsGoodFactorization 𝓕 h B C ν A b c F`, for `θ ∈ L(X)` with `θ ● X` exponentially special,
   prove that `K̃^X(θ)` exists uniquely as `κ(θ) ● A` (with `∫_{(0, t]} |κ(θ)_s| dA_s < ∞` a.s.),
   has jumps `ΔK̃^X(θ)_t = ∫ (e^{⟪θ_t, x⟫} − 1) ν({t} × dx) > −1`, and
   `K^X(θ) = K̃^X(θ) + ∑ (log(1 + ΔK̃^X(θ)) − ΔK̃^X(θ))` is the exponential compensator of `θ ● X`
   (continuously equal to `K̃^X(θ)` when `X` is quasi-left-continuous)
   (`laplaceCumulant_characteristics_and_expCompensator`).
3. **Doléans-Dade representation and Girsanov characteristics of `Z^θ`** (JS Theorem III.7.23,
   p. 223). Prove `θ ∈ L²_loc(Xᶜ)`, `W^θ ∈ G_loc(μ^X)`, and
   `Z^θ ≡ ℰ(θ ● Xᶜ + W^θ * (μ^X − ν))`; when `Z^θ` is a uniformly integrable martingale with
   positive terminal limit `Z^θ_∞`, prove `P^θ = Z^θ_∞ · P` is an equivalent probability measure on
   `𝓕` under which `X` has characteristics `(B^θ, C, Y^θ · ν)` with
   `Y^θ(t, x) = e^{⟪θ_t, x⟫} / (1 + ΔK̃^X(θ)_t)` and `B^θ = B + (c θ) ● A + h(Y^θ − 1) * ν`
   `P^θ`-a.s. (`esscherDensity_doleansDade_and_characteristics`).
4. **Esscher martingale criteria for `e^{X^i − X_0^i}` and `X − X_0`** (JS Theorems III.7.18 and
   III.7.28, pp. 221–225). Under `P^θ = Z^θ_∞ · P`, prove: (a) `e^{X^i − X_0^i}` is a `P^θ`-local
   martingale iff `(θ + e_i) ● X` is exponentially special with `K^X(θ + e_i) ≡ K^X(θ)`; (b)
   `X − X_0` is a `P^θ`-local martingale iff `e^{⟪θ, x⟫}(‖x‖² ∧ ‖x‖) * ν ∈ 𝒜_loc⁺` and
   `P(dω) dA_t(ω)`-a.e., `b_t + c_t θ_t + ∫ ((e^{⟪θ_t, x⟫} / (1 + ΔK̃^X(θ)_t)) x − h(x)) F_t(dx) = 0`
   and `ΔA_t > 0 → ∫ e^{⟪θ_t, x⟫} x F_t(dx) = 0` (`esscher_martingale_criteria`).

*Route.* Target 2: apply §6.1 (`characteristics_vectorSemimartIntegral`) to `Y = θ ● X`, then apply
SemimartingaleCharacteristics §§6.2–6.3 (`ℒog(e^Y)` characteristics and exponential compensators)
to obtain `K̃^X(θ) = κ(θ) ● A`, `ΔK̃^X(θ) > −1`, and `IsExponentialCompensator Y K^X(θ)`. Target 3:
from the multiplicative decomposition `e^{θ ● X} = Z^θ · ℰ(K̃^X(θ))` (SemimartingaleCharacteristics
§§6.2–6.3) and Yor's stochastic-logarithm formula (SemimartingaleCharacteristics §6.1), compute
`ℒog(Z^θ) = (1 + ΔK̃^X(θ))⁻¹ ● (ℒog(e^{θ ● X}) − K̃^X(θ)) = θ ● Xᶜ + W^θ * (μ^X − ν)`, giving
`Z^θ = ℰ(θ ● Xᶜ + W^θ * (μ^X − ν))`; verify `W^θ` equals the Girsanov jump integrand for `Y^θ` and
apply §3.2 (`girsanov_measure_change_from_ui_exp`). Target 4: for `e^{X^i − X_0^i}`, Bayes transfer
(§2.2) equates `e^{X^i − X_0^i} ∈ ℳ_loc(P^θ)` with
`e^{X^i − X_0^i} Z^θ = exp((θ + e_i) ● X − K^X(θ)) ∈ ℳ_loc(P)`, which by uniqueness of the
exponential compensator (SemimartingaleCharacteristics §6.3) holds iff `(θ + e_i) ● X` is
exponentially special with `K^X(θ + e_i) ≡ K^X(θ)`. For `X − X_0`, substitute the `P^θ`-characteristics
from Target 3 into §6.2 (cancelling `h(x) Y^θ(x)` identically and using predictability of
`1 + ΔK̃^X(θ) > 0` to equate `Y^θ (‖x‖² ∧ ‖x‖) * ν ∈ 𝒜_loc⁺(P^θ)` with
`e^{⟪θ, x⟫} (‖x‖² ∧ ‖x‖) * ν ∈ 𝒜_loc⁺(P)`).

*Needs:* §2.2, §3.2, §4.1, §6.1, §6.2; SemimartingaleCharacteristics §1.1, §2.1, §3.1, §4.1, §6.1,
§6.2, §6.3; GeneralTheoryOfProcesses §0.2, §4.1, §4.2; SemimartingaleIntegration §3.2, §5.3;
Mathlib `MeasureTheory.Measure.withDensity`,
`MeasureTheory.Filtration.IsComplete.of_absolutelyContinuous`, `Real.exp`, `Real.log`.

**Checks.**

- 1D Brownian motion with drift (`b_t = μ`, `c_t = σ²`, `ν = 0`, constant `θ`):
  `K̃^X(θ)_t = K^X(θ)_t = (θ μ + ½ θ² σ²) t`, `Z^θ_t = exp(θ X_t − (θ μ + ½ θ² σ²) t)`; `X − X_0`
  is a `P^θ`-martingale iff `θ = −μ / σ²`, and `e^{X − X_0}` is a `P^θ`-martingale iff
  `μ + (θ + ½) σ² = 0`.
- Standard Poisson process `N_t` of rate `λ` (`b = λ`, `c = 0`, `F = λ δ_1`, `h(1) = 1`, constant
  `θ`): `K^X(θ)_t = λ(e^θ − 1) t`, `Y^θ(1) = e^θ`, `P^θ` makes `N` Poisson of rate `λ e^θ`, and
  `Z^θ_t = exp(θ N_t − λ(e^θ − 1) t)`.
- Negative control for `X_0` in `esscher_martingale_criteria`: if `X_t = X_0 + W_t` with
  `E[e^{X_0}] = ∞`, then `e^{X_t}` is not integrable at `t = 0` and fails to be a local martingale,
  whereas `e^{X_t − X_0} = e^{W_t}` satisfies the Esscher criterion cleanly.

## Downstream consumers

- **Jacod–Shiryaev Chapters IV–V** (Hellinger processes, Hellinger integrals, Kakutani–Hellinger
  absolute-continuity and singularity dichotomies, and contiguity of semimartingale experiments):
  consumes `IsLocallyAbsCont`, `IsLocallyEquivalent`, `IsDensityProcess`, `girsanov_semimartingale`
  (Layer 2), `densityHellingerProcess`, `densityDomain`, `densityProcess_of_localUniqueness`
  (Layer 5), and `laplaceCumulant_characteristics_and_expCompensator` (Layer 6).
- **Jacod–Shiryaev Chapters VI–IX** (functional limit theorems for semimartingales, jump
  diffusions, and stable convergence, paired with [SkorokhodSpace](../SkorokhodSpace/README.md)):
  consumes `IsSemimartingaleProblemSolution`, `jumpDiffusionTriplet`, `HasLocalUniqueness`, and
  `hasLocalUniqueness_of_markov_kernel` (Layer 1).
- **Jump-diffusion stochastic control, nonlinear filtering, and mathematical finance** (equivalent
  martingale measures, Esscher pricing, and martingale representation for hedging with jumps):
  consumes the Lépingle–Mémin, Protter–Shimbo, and Kazamaki UI criteria and constructive Girsanov
  (Layer 3), `HasRepresentationProperty` and Jacod–Yor (Layer 4), and the σ-martingale and Esscher
  martingale criteria (Layer 6).
- **Progressive conditional continuous PIIs** (Jacod–Shiryaev §II.7): consumes the predictable
  characteristic criterion for multidimensional vector stochastic integrals (§6.1).

## Scope and ownership

**Owned here.** General, random-measure, multivariate point-process, and semimartingale martingale
problems, convexity, weak jump-SDE equivalence, strict stopping times, and local uniqueness
(Jacod–Shiryaev §§III.1–III.2); local absolute continuity, local equivalence, the density process
under joint null augmentation, Girsanov–Meyer and Lenglart theorems for local martingales, random
measures, semimartingales, and convex combinations (JS §III.3; Dellacherie–Meyer VII.48–50);
uniformly integrable martingale criteria for Doléans-Dade exponentials with jumps (supermartingale
class-`(D)` characterization, Lépingle–Mémin predictable and optional criteria, Protter–Shimbo,
and jump Kazamaki / Yan–Kazamaki criteria) and constructive equivalent measure change; stable
subspaces of `ℳ²` and `ℳ¹`, Douglas–Dellacherie, multidimensional continuous integrals,
projections onto `(Xᶜ, μ^X)`, the Jacod–Yor extremal-measure theorem, and representation for
`ℋ`-PIIs, Wiener processes, random measures, and multivariate point processes (JS §III.4; D&M
VIII.46–58); explicit Doléans-Dade density computation on the Hellinger domain under representation
and under local uniqueness with PII, 1D generalized diffusion, and point-process specializations
(JS §III.5); predictable characteristic criteria for `H ∈ L(X)`, characteristics of `H ● X`,
Σ-localization and characteristic criteria for σ-martingales, and Laplace cumulant processes and
Esscher changes of measure (JS §§III.6–III.7; Kallsen–Shiryaev 2002).

Disjoint from neighboring roadmaps:

- [GeneralTheoryOfProcesses](../GeneralTheoryOfProcesses/README.md): σ-algebras, random times,
  section theorems, localization, Doob–Meyer, Stieltjes integrals, bounded projections, and
  finite-variation compensators.
- [SemimartingaleIntegration](../SemimartingaleIntegration/README.md): `ℳ²`, predictable and
  optional brackets, semimartingales, abstract vector integration `L(X)` (§5.3, §7.3), abstract
  `IsSigmaMartingale` (§5.6), global `Q ≪ P` stability (§6.5, §7.1), and Itô's formula; this
  roadmap supplies the local-`≪` Girsanov transformation formulas (Layer 2) and explicit
  characteristic criteria for `L(X)` and σ-martingales (Layer 6).
- [SemimartingaleCharacteristics](../SemimartingaleCharacteristics/README.md): random-measure
  compensators, `W * (μ − ν)`, semimartingale characteristics `(B, C, ν)`, Doléans-Dade
  exponentials, stochastic logarithms, multiplicative decompositions, exponential compensators,
  Watanabe characterizations, and PII/`ℋ`-PII theory; this roadmap builds Chapter III directly on
  those objects without re-stating any Chapter II theorem.
- [StochasticCalculus](../StochasticCalculus/README.md): continuous-only Novikov/Kazamaki criteria
  (§5.4) and continuous Brownian Girsanov (§7.4); Layers 2–3 supply the general jump Girsanov
  theory and jump UI criteria.
- [ContinuousTimeHpBMOAndBDG](../ContinuousTimeHpBMOAndBDG/README.md): `BMO` martingales,
  John–Nirenberg inequalities, reverse Hölder `(R_p)` / Muckenhoupt `(A_p)` weights, and the
  Doléans-Dade–Meyer `BMO` exponential UI criterion (§§3.2–3.3); Layer 3 excludes `BMO` and
  reverse Hölder weights completely.
- [PointProcessLikelihood](../PointProcessLikelihood/README.md): spatial Poisson likelihood ratios
  (Layers 1–2) and internal-history finite-intensity likelihood and Girsanov relative to unit-rate
  Poisson `P_0` on `TemporalPointMeasure E` (Layer 4); Layers 1, 2, 4, and 5 treat general
  filtrations, infinite-activity random measures, arbitrary-compensator multivariate point
  processes, and general semimartingale densities.
- [MarkovProcesses](../MarkovProcesses/README.md): deterministic Markov generator martingale
  problems on `Cadlag E` (Ethier–Kurtz); Layer 1 treats general path-dependent random-characteristic
  semimartingale martingale problems and strict-stopping-time local uniqueness.
- [StochasticDifferentialEquationsWithJumps](../StochasticDifferentialEquationsWithJumps/README.md):
  strong existence and uniqueness for jump SDEs; §1.2 establishes the canonical weak-solution
  equivalence with jump-diffusion martingale problems.

Outside this roadmap: Hellinger processes of arbitrary order, Kakutani–Hellinger absolute
continuity and singularity dichotomies, and contiguity (Jacod–Shiryaev Chapters IV–V); functional
limit theorems and tightness for semimartingales (Chapters VI–IX).

## Exact supplier contracts

The [Lake manifest](../../lake-manifest.json) specifies the dependencies used by `Suggested.lean`.

### From SemimartingaleCharacteristics

Integrable and locally integrable `ℝ≥0∞`-valued increasing processes `IsIntegrableIncreasing`,
`IsLocIntegrableIncreasing`, quasi-left-continuity `IsQuasiLeftContinuous`, and purely
discontinuous local martingales (§1.1); optional, predictable, and integer-valued random measures,
`IsPredictableFunction`, `IsPredictablySigmaFinite`, `IsRandomMeasureCompensator`,
`IsIntegerValuedRandomMeasure`, `jumpMeasure`, `integralRandomMeasure`, `lintegralRandomMeasure`,
`IsExtendedPoissonRandomMeasure`, `IsPointProcess` (§§1.2–1.3); slice integrals `sliceIntegral`,
`sliceLintegral`, `atomMass`, `InGloc`, `compensatedRMIntegral`, and predictable variation criteria
`C(W)`, `C̄(W)`, `C'(W)` (§§2.1–2.2); truncation functions `IsTruncationFunction`,
`standardTruncation`, `truncatedProcess`, `IsAdmissibleTriplet`, `IsCharacteristics`,
`modifiedSecondChar`, `IsVanishingNearZero`, good differential factorizations, and canonical
representation (§§3.1–3.3); `doleansDadeExpReal` (§4.1); one-point hazard compensators (§4.3);
Watanabe's characterization (§5.1); `IsFilteredPII`, `IsFilteredPIIS`, and
`IsConditionallyIndependentIncrements` (§§5.2, §5.4); `stochasticLogReal`, Yor's formulas,
multiplicative decompositions, `IsExponentiallySpecial`, and `IsExponentialCompensator`
(§§6.1–6.3); scoped instances `isComplete_nullAugment` and `isFiniteMeasure_completion`.

### From GeneralTheoryOfProcesses

Jumps `Function.jump` (`Δ`), left limits `leftLimProcess`, and Stieltjes measures
`stieltjesMeasureOfMono` (§§0.2–0.3); `stoppedProcess`, `stoppedValue`, `stochIcc`,
`IsStronglyPredictable`, `leftMeasurableSpace`, `IsPredictableTime`, announcing sequences, and
section theorems (§§1.1–1.8); optional sampling, uniform integrability, càdlàg modifications,
`IsLocalizingSequence`, `IsLocalMartingale`, and class `(D)` (§§2.1–2.7); `stieltjesIntegral`,
`HasFiniteVariation`, `HasLocallyIntegrableVariation`, `stieltjesIntegralProcess`, martingales at
predictable times, `IsPredictableCompensator`, `compensator`, and fundamental decomposition of
local martingales (§§4.1–4.9).

### From SemimartingaleIntegration

Hilbert space `SquareIntegrable`, `IsSquareIntegrable`, `IsAESquareIntegrable`,
`IsLocallySquareIntegrable`, `IsStronglyOrthogonal`, `predQuadVariation`, `predQuadCovariation`
(§§2.1–2.3); `IsSemimartingale`, `IsSemimartingaleDecomposition`, `IsSpecialSemimartingale`
(§§3.1–3.2); `IsSemimartIntegrable`, `semimartIntegral`, `IsSigmaMartingale`, and vector
integration (§§5.3–5.6, §§7.3–7.5); `semimartQuadVariation`, `semimartCovariation`,
`semimartContinuousPart`, and brackets of integrals (§§8.1–8.5); Itô's formula (§§9.1–9.2).

### From SkorokhodSpace

Identification of the Borel σ-algebra on `Cadlag` with the evaluation σ-algebra (§1.4), and path
shift, stopping, and concatenation on `Cadlag` (§1.5).

### From Mathlib

Measures, `lintegral`, Bochner `integral`, `Measure.sum`, `Measure.withDensity`,
`withDensity_absolutelyContinuous'`, `Measure.map`, `Measure.restrict`, `Measure.trim`,
`Measure.rnDeriv`, `Measure.completion`, `NullMeasurableSpace`, `eventuallyMeasurableSpace`,
`StandardBorelSpace`, `ProbabilityTheory.Kernel`, `IsMarkovKernel`, `Measure.condKernel`,
`condExp`, `Filtration.const`, `Filtration.natural`, `Filtration.rightCont`,
`Filtration.predictable`, `Filtration.IsComplete.of_absolutelyContinuous`, `IsStoppingTime`,
`MeasureTheory.Martingale`, `Submartingale`, `UniformIntegrable`, `IsGaussianProcess`,
`EuclideanSpace`, `innerSL`, `Matrix.PosSemidef`, `Submodule.orthogonal`, `Lp`, `MemLp`,
`Real.exp`, `Real.log`, `Real.sqrt`, `finprod`, and `List.TFAE`.

### From Tau Ceti

Lebesgue measure on `ℝ≥0` (`TauCeti.nnvolume`, `TauCeti.MeasureTheory.Measure.NNReal`); class `(D)`
martingales (`TauCeti.IsClassD`, `TauCeti.Probability.Martingale.ClassD`); càdlàg paths and
`Cadlag.ofFun` (`TauCeti.Cadlag`, `TauCeti.Probability.Process.SkorokhodSpace.Basic`); natural
filtration lemmas (`TauCeti.Probability.Process.Filtration.Natural`); null augmentation and
right-continuity preservation (`MeasureTheory.Filtration.nullAugment`,
`TauCeti.Probability.Process.Filtration.NullAugmentation`).

## References

- J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition,
  Grundlehren der mathematischen Wissenschaften 288, Springer, 2003, Chapter III (§§1–7),
  pp. 142–226.
- C. Dellacherie and P.-A. Meyer, *Probabilities and Potential, Part B: Theory of Martingales*,
  North-Holland Mathematics Studies 72, 1982, Chapter VII (§§48–50, pp. 235–240) and Chapter VIII
  (§§46–58, pp. 354–367).
- J. Jacod, *Calcul Stochastique et Problèmes de Martingales*, Lecture Notes in Mathematics 714,
  Springer, 1979.
- J. Jacod and M. Yor, Étude des solutions extrémales et représentation intégrale des solutions
  pour certains problèmes de martingales, *Zeitschrift für Wahrscheinlichkeitstheorie und verwandte
  Gebiete* 38, 1977, pp. 83–125.
- D. Lépingle and J. Mémin, Sur l'intégrabilité uniforme des martingales exponentielles,
  *Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete* 42, 1978, pp. 175–203.
- N. Kazamaki, Transformation of `H^p`-martingales by a change of law, *Zeitschrift für
  Wahrscheinlichkeitstheorie und verwandte Gebiete* 46, 1979, pp. 343–349.
- J.-A. Yan, À propos de l'intégrabilité uniforme des martingales exponentielles, *Séminaire de
  Probabilités XVI*, Lecture Notes in Mathematics 920, Springer, 1982, pp. 338–347.
- A. Sokol, An elementary proof of the Novikov and Kazamaki conditions, *Stochastic Processes and
  their Applications* 123, 2013, pp. 3313–3322.
- J. Kallsen and A. N. Shiryaev, The cumulant process and Esscher's change of measure, *Finance
  and Stochastics* 6, 2002, pp. 397–428.
- P. E. Protter and K. Shimbo, No arbitrage and general semimartingales, in *Markov Processes and
  Related Topics: A Festschrift for Thomas G. Kurtz*, IMS Collections Vol. 4, 2008, pp. 267–283.
- R. S. Liptser and A. N. Shiryaev, *Statistics of Random Processes I: General Theory*, Springer,
  1977.
- S. He, J. Wang, and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and
  CRC Press, 1992.
- J. Jacod and J. Mémin, Caractéristiques locales et conditions de continuité absolue pour les
  semi-martingales, *Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete* 35, 1976,
  pp. 1–37.
- J.-P. Ansel and C. Stricker, Couverture des actifs contingents et prix maximum, *Annales de
  l'Institut Henri Poincaré (B)* 30, 1994, pp. 303–315.
