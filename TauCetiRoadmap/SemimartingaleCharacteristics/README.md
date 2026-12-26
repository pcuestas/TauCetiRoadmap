# Roadmap: characteristics of semimartingales and processes with independent increments

**Summary.** This roadmap develops the theory of random measures, their predictable compensators
and compensated stochastic integrals, the predictable characteristics `(B, C, ν)` and canonical
representation of finite-dimensional semimartingales, the Doléans-Dade stochastic exponential and
logarithm for processes with jumps, and the characterization of extended Poisson random measures,
processes with independent increments (PII), Gaussian martingales, conditionally independent
increments (`ℋ`-PII), multiplicative decompositions, and exponential compensators. It follows
Chapter II (sections 1–6 and 8) of Jacod and Shiryaev, *Limit Theorems for Stochastic Processes*
(2nd ed., Springer, 2003), together with the Chapter I bridges on purely discontinuous local
martingales (Theorem I.4.56) and the Doléans-Dade exponential (Theorem I.4.61).

Time is `ℝ≥0`. Mark spaces `(E, mE)` for random measures are nonempty standard Borel spaces,
allowing infinite jump activity on bounded time intervals. State spaces for semimartingale
characteristics and PIIs are `EuclideanSpace ℝ (Fin d)`. Unless stated otherwise, theorems assume
a probability space `(Ω, mΩ, P)` and a filtration `𝓕` satisfying the usual conditions
`[𝓕.IsRightContinuous]` and `[𝓕.IsComplete P]`.

Headline theorems:

- *Random measures and compensated integrals.* Every `P̃`-σ-finite optional random measure `μ` on
  `ℝ≥0 × E` admits a predictable compensator `ν = μ^p`, unique as a measure `P`-almost surely,
  and `ν` disintegrates as `dA_t K_{t, ω}(dx)` (Theorem II.1.8, Proposition II.1.11). An adapted
  càdlàg process `X` is quasi-left-continuous iff `(μ^X)^p({t} × ℝ^d) = 0` identically (Corollary
  II.1.19). For an integer-valued random measure `μ` and a predictable integrand `W ∈ G_loc(μ)`,
  the compensated stochastic integral `W * (μ − ν)` is the unique purely discontinuous local
  martingale with jumps `W̃_t = W(t, β_t) 1_D(t) − Ŵ_t`, characterized in `ℳ²_loc`, `𝒜_loc`, and
  full `G_loc(μ)` by the predictable `ℝ≥0∞`-valued functionals `C(W)`, `C̄(W)`, and `C'(W)`
  (Theorem II.1.33).
- *Characteristics and canonical representation.* Relative to any truncation function `h ∈ 𝒞_t^d`
  (Borel measurable, bounded, equal to `id` near `0`), every `ℝ^d`-valued semimartingale `X`
  admits a triplet of characteristics `(B(h), C, ν)` unique up to indistinguishability of `(B, C)`
  and almost-sure equality of `ν`, together with a good version admitting differential
  characteristics `(A, b, c, K)` (Proposition II.2.9). `X` is special iff `(‖x‖² ∧ ‖x‖) * ν ∈ 𝒜_loc⁺`
  and locally square-integrable iff `‖x‖² * ν ∈ 𝒜_loc⁺` (Proposition II.2.29). Every
  semimartingale has the canonical representation
  `X = X_0 + X^c + h * (μ^X − ν) + (x − h(x)) * μ^X + B(h)` (Theorem II.2.34).
- *Doléans-Dade exponential and martingale characterizations.* For every real or complex
  semimartingale `X` with `X_0 = 0`, the Doléans-Dade exponential `ℰ(X)` is the unique solution of
  `Y = 1 + Y₋ ● X` (Theorem I.4.61). An admissible candidate triplet `(B, C, ν)` gives the
  characteristics of a càdlàg adapted process `X` iff the local-martingale relations for `M(h)`,
  `M(h)^i M(h)^j − C̃^{ij}(h)`, and `g * (μ^X − ν)` hold (Theorem II.2.21), iff the complex Fourier
  processes `e^{i⟪u, X⟫} − e^{i⟪u, X_0⟫} − e^{i⟪u, X₋⟫} ● A(u)` are local martingales, iff the
  bounded-`C²` integro-differential processes are local martingales (Theorem II.2.42), and (when
  `ΔA(u) ≠ −1`) iff `e^{i⟪u, X⟫} / ℰ(A(u))` are local martingales (Theorem II.2.47, Corollary
  II.2.48). Explicit characteristics are computed for time-changed discrete processes, one-point
  processes, and empirical processes (Theorems II.3.11, II.3.26, Proposition II.3.36).
- *Extended Poisson, PII, Gaussian, and conditional PII.* An integer-valued random measure `μ` is
  extended Poisson of deterministic intensity `m` iff `μ^p = m` (Watanabe, Theorems II.4.5 and
  II.4.8). A semimartingale `X` with `X_0 = 0` is a filtered PII iff its characteristics admit a
  deterministic version, yielding the inhomogeneous Lévy–Khintchine formula with fixed
  discontinuities (Theorem II.4.15) and law uniqueness from characteristics (Theorem II.4.25).
  Every general (possibly non-semimartingale) PII decomposes as `Y + A` with `Y` a
  PII-semimartingale and `A` deterministic càdlàg, and is determined by generalized deterministic
  characteristics `(B, C, ν)` and a martingale characterization via the generalized modified
  second characteristic (Theorems II.5.1, II.5.2, II.5.10). Under regular conditional
  probabilities, `ℋ`-PII semimartingales correspond to `ℋ`-measurable characteristics (Theorems
  II.6.5, II.6.6, II.6.11).
- *Stochastic logarithm, multiplicative decomposition, and exponential compensators.* The
  stochastic logarithm `ℒog(Y) = Y₋⁻¹ ● Y` inverts `ℰ` on non-vanishing semimartingales and obeys
  Yor's product identities (Theorem II.8.3, eqs. II.8.19–II.8.20). The transformation
  `X ↦ ℒog(e^X)` maps characteristics explicitly (Theorem II.8.10). A strictly positive
  semimartingale `X` with `X_0 = 1` admits a unique multiplicative decomposition `X = L D` into a
  positive local martingale and a positive predictable finite-variation process iff `X` is special
  (Theorem II.8.21). A real semimartingale `X` admits a unique exponential compensator `V` with
  `e^{X − X_0 − V} ∈ ℳ_loc` iff `e^x 1_{x > 1} * ν ∈ 𝒜_loc⁺` (Propositions II.8.26, II.8.29).

[GeneralTheoryOfProcesses](../GeneralTheoryOfProcesses/README.md) supplies σ-algebras, random
times, section theorems, predictable projections of bounded processes, compensators of finite
variation processes, and the decomposition of local martingales.
[SemimartingaleIntegration](../SemimartingaleIntegration/README.md) supplies semimartingales,
special semimartingales, `semimartIntegral`, `predQuadVariation`, `semimartCovariation`,
`semimartContinuousPart`, and Itô's formula.
[StochasticDifferentialEquationsWithJumps](../StochasticDifferentialEquationsWithJumps/README.md)
treats homogeneous filtered Poisson random measures and their `L²_loc` integral; Layer 2 recovers
that integral as the homogeneous Poisson special case.
[LevyProcesses](../LevyProcesses/README.md) and
[LevyItoDecomposition](../LevyItoDecomposition/README.md) treat one-dimensional stationary Lévy
processes; Layer 5 bridges `d = 1` stationary PIIs to `TauCeti.IsLevyProcess` and
`TauCeti.HasLevyTriplet`.
[SkorokhodSpace](../SkorokhodSpace/README.md) supplies the Borel σ-algebra on `TauCeti.Cadlag`
used for canonical PII laws and regular conditional probabilities in Layer 5.

Layer 1 builds purely discontinuous local martingales, general random measures, compensators,
integer-valued jump measures, and extended Poisson random measures. Layer 2 builds the slice
projection lemma, `G_loc(μ)`, the compensated integral `W * (μ − ν)`, and the `C(W)`/`C̄(W)`/`C'(W)`
criteria. Layer 3 builds truncation functions, semimartingale characteristics, good versions, the
modified second characteristic, the local-martingale criterion, change of truncation,
integrability criteria, and canonical representation. Layer 4 builds the real and complex
Doléans-Dade exponential, the exponential and bounded-`C²` characterizations, and discrete and
point-process examples. Layer 5 proves Watanabe's theorems, PII-semimartingale characterizations,
Gaussian martingale structure, general non-semimartingale PIIs, and `ℋ`-conditional PIIs. Layer 6
develops the stochastic logarithm, Yor's formulas, characteristic transformation of `ℒog(e^X)`,
multiplicative decompositions, and exponential compensators.

## Conventions

The conventions of [GeneralTheoryOfProcesses](../GeneralTheoryOfProcesses/README.md#conventions)
and [SemimartingaleIntegration](../SemimartingaleIntegration/README.md#conventions) apply,
specialized as follows:

- **Time, mark, and state spaces.** Time is `ℝ≥0` (with bottom element `0`, Polish order
  topology, and Lebesgue measure `TauCeti.nnvolume`). Mark spaces `(E, mE)` for random measures
  carry `[MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]`, giving Mathlib's kernel
  disintegration `Measure.condKernel` and countable generation of `mE`. Finite-dimensional state
  spaces for characteristics and PIIs are `EuclideanSpace ℝ (Fin d)` (so `InnerProductSpace ℝ`,
  `CompleteSpace`, `TauCeti.HasRNP`, and `StandardBorelSpace` hold automatically), with
  coordinates `x i` and inner product `⟪u, x⟫`.
- **Product σ-algebras.** Following Mathlib's `Filtration.predictable` and
  GeneralTheoryOfProcesses `Filtration.optional`, time precedes outcome: optional and predictable
  functions `W : ℝ≥0 → Ω → E → β` are tested on `(ℝ≥0 × Ω) × E` for `𝓕.optional.prod mE` (`Õ`)
  and `𝓕.predictable.prod mE` (`P̃`), matching `StochasticDifferentialEquationsWithJumps`.
- **Extended-real integrals vs Bochner integrals.** Because Lean's Bochner integral returns `0`
  on non-integrable functions, every nonnegative integrability or finiteness criterion—including
  `IsIntegrableIncreasing`, `IsLocIntegrableIncreasing`, `lintegralRandomMeasure`, `sliceLintegral`,
  `rmQuadVar`, `rmAbsVar`, `rmHellingerVar`, `(‖x‖² ∧ 1) * ν`, `(‖x‖² ∧ ‖x‖) * ν`, `‖x‖² * ν`,
  and `e^x 1_{x > 1} * ν`—is formulated in `ℝ≥0∞` via `∫⁻`. Real and complex Bochner integrals
  (`integralRandomMeasure`, `sliceIntegral`) are used only once finiteness of the corresponding
  `ℝ≥0∞` norm integral is enforced.
- **Boundary conditions and truncation functions.** Random measures `μ : Ω → Measure (ℝ≥0 × E)`
  satisfy `μ ω ({0} ×ˢ Set.univ) = 0` for every `ω` and are not assumed finite on `[0, t] × E`.
  An admissible triplet `(B, C, ν)` enforces all four boundary conditions: `B 0 = 0`, `C 0 = 0`,
  `ν(ω; {0} × ℝ^d) = 0`, and `ν(ω; ℝ≥0 × {0}) = 0`. A truncation function `h ∈ 𝒞_t^d`
  (`IsTruncationFunction`) is Borel measurable, bounded, and equal to `id` on a neighborhood of
  `0`; continuity is omitted from the base predicate so `standardTruncation d` (`x 1_{‖x‖ ≤ 1}`)
  is a truncation function.
- **Uniqueness modes and two-measure statements.** Arbitrary versions of characteristics
  (`IsCharacteristics`) are distinguished from good versions (`IsAdmissibleTriplet`), where
  increment positivity, `ν({t} × ℝ^d) ≤ 1`, and `ΔB_t = ∫ h(x) ν({t} × dx)` hold for every
  `(ω, t)`. Uniqueness of `(B, C)` is indistinguishability (`∀ᵐ ω ∂P, ∀ t, ...`); uniqueness of
  `ν` is almost-sure equality of measures (`∀ᵐ ω ∂P, ν ω = ν' ω`). Two-measure law-uniqueness
  theorems (Theorems II.4.25 and II.6.11) work on a raw right-continuous filtration `𝒢` and apply
  `IsCharacteristics` separately to the completed bases `(𝒢.nullAugment P, P.completion)` and
  `(𝒢.nullAugment Q, Q.completion)` so `P`- and `Q`-completions never clash on a single raw
  filtration.
- **Suggested Lean file.** `Suggested.lean` imports `Mathlib`, `TauCeti`,
  `TauCetiRoadmap.GeneralTheoryOfProcesses.Suggested`, and
  `TauCetiRoadmap.SemimartingaleIntegration.Suggested`, and provides compiled signatures for the
  definitions and headline theorems of every section below.

## Layer 1: Purely discontinuous local martingales and random measures

This layer closes the Chapter I bridge on purely discontinuous local martingales and develops
sections II.1a–II.1c of Jacod–Shiryaev: general optional and predictable random measures, their
predictable compensators and kernel disintegrations, integer-valued random measures and jump
measures of càdlàg adapted processes, quasi-left-continuity, and extended Poisson random measures.

### 1.1 Purely discontinuous local martingales and jump characterization

SemimartingaleIntegration §2.4 defines `IsPurelyDiscontinuous` only on the Hilbert space `ℳ²` of
square-integrable martingales. Constructing `W * (μ − ν)` for general `W ∈ G_loc(μ)` requires the
localized notion on `ℳ_loc` and Jacod–Shiryaev's jump characterization of local martingales
(Theorem I.4.56, pp. 56–57), together with `ℝ≥0∞`-valued increasing classes `𝒜⁺` and `𝒜_loc⁺`
and quasi-left-continuity (Definition I.2.25, p. 22).

**Targets.**

1. *Extended-real increasing classes and quasi-left-continuity.* Define `IsIntegrableIncreasing`
   (`𝒜⁺` in `ℝ≥0∞`), `IsLocIntegrableIncreasing` (`𝒜_loc⁺` in `ℝ≥0∞`), and
   `IsQuasiLeftContinuous` (`ΔX_T 1_{T < ∞} = 0` a.s. at every predictable time `T`; JS I.2.25,
   p. 22). Define `HasZeroPredProjection` for an optional process `H`: at every predictable time
   `T`, `H_T 1_{T < ∞}` is σ-integrable on `𝓕_{T-}` and has zero integral on every `B ∈ 𝓕_{T-}` on
   which it is integrable.
2. *Purely discontinuous local martingales.* Define `IsPurelyDiscontinuousLocalMartingale` (local
   martingale `M` with `M 0 = 0` a.s. and `semimartContinuousPart M 𝓕 P ≡ 0`; JS I.4.11, p. 41).
   Prove **uniqueness from jumps** (`IsPurelyDiscontinuousLocalMartingale.indistinguishable_of_ae_jump_eq`,
   JS I.4.19, p. 43), **orthogonality to continuous local martingales**
   (`IsPurelyDiscontinuousLocalMartingale.ae_semimartCovariation_eq_zero_of_continuous`,
   JS I.4.18, p. 43), and **stability under stopping and locally bounded predictable integration**
   (`IsPurelyDiscontinuousLocalMartingale.semimartIntegral_isPurelyDiscontinuous`, JS I.4.55d,
   p. 56).
3. **Jump characterization of local martingales** (JS Theorem I.4.56, pp. 56–57). For an optional
   real process `H` with `H 0 = 0`:
   - (a) `H ≡ ΔM` for a purely discontinuous `M ∈ ℳ²_loc` iff `HasZeroPredProjection 𝓕 P H` and
     `t ↦ ∑_{s ≤ t} H_s² ∈ 𝒜_loc⁺` (`exists_isLocallySquareIntegrable_jump_iff`), and for
     `M ∈ ℳ²` iff `HasZeroPredProjection 𝓕 P H` and `t ↦ ∑_{s ≤ t} H_s² ∈ 𝒜⁺`
     (`exists_isSquareIntegrable_jump_iff`).
   - (b) `H ≡ ΔM` for a purely discontinuous `M ∈ ℳ_loc ∩ 𝒜_loc` iff `HasZeroPredProjection 𝓕 P H`
     and `t ↦ ∑_{s ≤ t} |H_s| ∈ 𝒜_loc⁺`
     (`exists_isLocalMartingale_hasLocallyIntegrableVariation_jump_iff`), and for
     `M ∈ ℳ_loc ∩ 𝒜` iff `HasZeroPredProjection 𝓕 P H` and `t ↦ ∑_{s ≤ t} |H_s| ∈ 𝒜⁺`
     (`exists_isLocalMartingale_hasIntegrableVariation_jump_iff`).
   - (c) `H ≡ ΔM` for a purely discontinuous `M ∈ ℳ_loc` iff `HasZeroPredProjection 𝓕 P H` and
     `t ↦ (∑_{s ≤ t} H_s²)^{1/2} ∈ 𝒜_loc⁺`
     (`exists_isPurelyDiscontinuousLocalMartingale_jump_iff`).

*Route.* Target 2: if `M, N` are purely discontinuous local martingales with `ΔM ≡ ΔN`, then
`M − N` is a continuous local martingale vanishing at `0` whose continuous martingale part is `0`,
hence `[M − N] = ⟨(M − N)ᶜ⟩ = 0` by SemimartingaleIntegration §8.3, so `M ≡ N`. Orthogonality
follows from `[M, N] = ⟨Mᶜ, Nᶜ⟩ + ∑ ΔM ΔN = 0` (SemimartingaleIntegration §8.2, §8.3). Stability
under locally bounded predictable integration follows from `(H ● M)ᶜ = H ● Mᶜ = 0`
(SemimartingaleIntegration §8.5). Target 3(a): if `∑ H_s² ∈ 𝒜⁺`, exhaust `{H ≠ 0}` by disjoint
predictable times `S_n` and totally inaccessible times `T_n` (GeneralTheoryOfProcesses §§1.10–1.11),
build `J_n = singleJump (S_n) (H_{S_n})` (`ℳ²` by SemimartingaleIntegration §2.5 since
`HasZeroPredProjection` centers `H_{S_n}` given `𝓕_{S_n−}`) and compensated single jumps
`C_n = singleJump (T_n) (H_{T_n}) − (singleJump (T_n) (H_{T_n}))^p` (orthogonal in `ℳ²` with
`‖J_n‖² = E[H_{S_n}²]` and `‖C_n‖² = E[H_{T_n}²]`), and sum in the Hilbert space `ℳ²`; localize
for `ℳ²_loc`. Target 3(b): set `A_t = ∑_{s ≤ t} H_s ∈ 𝒜_loc` and `M = A − A^p`
(GeneralTheoryOfProcesses §4.6, §4.8); `ΔA^p = 0` by `HasZeroPredProjection`. Target 3(c): set
`K = H 1_{|H| > 1}` and `B_t = ∑_{s ≤ t} |K_s|`. Since `ΔB_t = |K_t| ≤ (∑_{s ≤ t} H_s²)^{1/2} ∈ 𝒜_loc⁺`,
`B ∈ 𝒜_loc⁺`, so `C_t = ∑_{s ≤ t} K_s ∈ 𝒜_loc` has a compensator `C^p` with `ΔC^p` equal to
`-{}^p(H 1_{|H| ≤ 1})` (bounded predictable projection of GeneralTheoryOfProcesses §4.4, avoiding
any unbounded predictable projection). Put `H'' = K − ΔC^p` (`∑ |H''| ∈ 𝒜_loc⁺`, giving `M''` by
(b)) and `H' = H − H''` (`|H'| ≤ 2`, `∑ (H')² ∈ 𝒜_loc⁺`, giving `M'` by (a)); then `M = M' + M''`.
Conversely, for any `M ∈ ℳ_loc`, GeneralTheoryOfProcesses §4.9 decomposes `M = N + A` with
`|ΔN| ≤ 1` and `A ∈ 𝒜_loc`, proving both σ-integrability of `ΔM_T` on `𝓕_{T-}` (via
`{Δ(Var(A)^p)_T ≤ n} ∈ 𝓕_{T-}`) and `(∑ (ΔM_s)²)^{1/2} ≤ [M]^{1/2} ∈ 𝒜_loc⁺`.

*Needs:* GeneralTheoryOfProcesses §1.3, §1.4, §1.10, §1.11, §2.5, §2.6, §4.4, §4.5, §4.6, §4.8,
§4.9; SemimartingaleIntegration §2.1, §2.4, §2.5, §4.7, §8.2, §8.3, §8.5; Mathlib
`MeasureTheory.lintegral`, `ENNReal.rpow`.

**Checks.**

- Standard Brownian motion `W`: `Wᶜ = W ≠ 0`, so `W` is not purely discontinuous, and `W` is
  quasi-left-continuous (`ΔW = 0`).
- Compensated Poisson process `M_t = N_t − λt`: `Mᶜ = 0`, `ΔM_t = ΔN_t ∈ {0, 1}`, and `M` is a
  quasi-left-continuous purely discontinuous martingale.
- Negative control for `HasZeroPredProjection`: a deterministic unit jump `H_t = 1_{t = 1}` has
  `∑ H_s² = 1_{t ≥ 1} ∈ 𝒜⁺` but `∫_Ω H_1 dP = 1 ≠ 0` at the predictable time `T ≡ 1`, so no local
  martingale has jump process `H`.
- Negative control for `IsLocIntegrableIncreasing` in `ℝ≥0∞`: if `A_t = ∞` for all `t > 0`, every
  localizing sequence `τ_n ↑ ∞` satisfies `P(τ_n > 0) > 0` for large `n`, hence
  `∫⁻ ω, ⨆_{t ≤ τ_n ω} A t ω ∂P = ∞`, so `A ∉ 𝒜_loc⁺`.

### 1.2 Optional and predictable random measures and compensators

General random measures on `ℝ≥0 × E` generalize finite-activity point processes by allowing
infinite mass on `[0, t] × E` while remaining `P̃`-σ-finite. This section establishes existence,
almost-sure measure uniqueness, the local-martingale characterization, and kernel disintegration
of the predictable compensator `ν = μ^p` (Jacod–Shiryaev §§II.1a–II.1b, pp. 65–68).

**Targets.**

1. *Definitions.* Define `IsRandomMeasure` (`μ ω ({0} ×ˢ univ) = 0`), `lintegralRandomMeasure`
   (`ℝ≥0∞`-valued `W * μ`), `integralRandomMeasure` (normed-space-valued Bochner `W * μ`),
   `IsOptionalFunction` (`Õ`-measurability), `IsPredictableFunction` (`P̃`-measurability),
   `IsOptionalRandomMeasure`, `IsPredictableRandomMeasure`, `IsPredictablySigmaFinite`, and
   `IsRandomMeasureCompensator` (JS II.1.3–II.1.8, pp. 65–67).
2. **Existence and uniqueness of the predictable compensator** (JS Theorem II.1.8, p. 66). For a
   nonempty standard Borel mark space `E` and a `P̃`-σ-finite optional random measure `μ`:
   - there exists a predictable compensator `ν` (`exists_isRandomMeasureCompensator`);
   - any two compensators satisfy `∀ᵐ ω ∂P, ν ω = ν' ω` (`IsRandomMeasureCompensator.ae_eq`);
   - a predictable random measure `ν` is a compensator of `μ` iff `(W * μ) − (W * ν)` is a local
     martingale whenever `W` is `P̃`-measurable with `|W| * μ ∈ 𝒜_loc⁺`
     (`isRandomMeasureCompensator_iff_isLocalMartingale_sub`).
3. **Kernel disintegration of predictable random measures** (JS Lemma II.1.10, Proposition II.1.11,
   pp. 67–68). Every `P̃`-σ-finite predictable random measure `ν` on a nonempty standard Borel mark
   space admits a predictable increasing right-continuous finite-valued process `A` with `A 0 = 0`
   and a predictable transition kernel `K : @Kernel (ℝ≥0 × Ω) E 𝓕.predictable mE` such that
   `ν(ω; dt, dx) = dA_t(ω) K(t, ω; dx)` almost surely
   (`exists_disintegration_of_isPredictableRandomMeasure`).

*Route.* Target 2 & Target 3 (following JS pp. 66–68 via Mathlib's `Measure.condKernel`): let
`(A_n)` be a `P̃`-measurable partition with finite Doléans measure `M_μ^P(A_n) < ∞` where
`M_μ^P(C) = E[∫ 1_C((t, ω), x) μ(ω; dt, dx)]`. On each piece `A_n`, restrict `M_μ^P` to the
predictable σ-algebra `𝓕.predictable.prod mE` and push forward to `(ℝ≥0 × Ω, 𝓕.predictable)` to
obtain a finite measure `λ_n` charging no evanescent set (since `μ` is optional). By Mathlib's
disintegration on the nonempty standard Borel space `E` (`MeasureTheory.Measure.condKernel`, which
requires no countable generation on `(ℝ≥0 × Ω, 𝓕.predictable)`), factor
`M_μ^P|_{A_n}(dt, dω, dx) = λ_n(dt, dω) K_n(t, ω; dx)` for a `𝓕.predictable`-measurable Markov
kernel `K_n`. The increasing adapted integrable process `B_t^n = (1_{A_n} * μ)_t` has a
predictable compensator `A^n = (B^n)^p` (GeneralTheoryOfProcesses §4.6) whose Doléans measure on
`𝓕.predictable` equals `λ_n`; setting `ν_n(ω; dt, dx) = dA^n_t(ω) K_n(t, ω; dx)` and summing
`ν = ∑_n ν_n` produces a predictable random measure satisfying `E[W * μ_∞] = E[W * ν_∞]` for all
nonnegative `P̃`-measurable `W`. Reweighting `A = ∑_n c_n A^n` with `c_n > 0` chosen so `A_t < ∞`
and combining kernels gives Proposition II.1.11. Uniqueness `∀ᵐ ω ∂P, ν ω = ν' ω` holds on any filtration (without usual conditions): since `E` is
standard Borel, `mE` is countably generated by a π-system `𝒞`, and on each `P̃`-σ-finite piece and
`C ∈ 𝒞`, the difference `M_t = ν((0, t] × (C ∩ B_k)) − ν'((0, t] × (C ∩ B_k))` is a bounded
right-continuous `𝓕.predictable`-measurable martingale with `M_0 = 0`; pathwise Stieltjes
integration by parts `M_t² = ∫_{(0, t]} (M_s + M_{s−}) dM_s` gives `E[M_t²] = 0` for all
`t ∈ ℚ≥0` (as `M_s + M_{s−}` is `𝓕.predictable`-measurable), hence `M ≡ 0` a.s. by
right-continuity, and a countable union of null sets plus π-λ uniqueness give `ν ω = ν' ω` a.s. The local-martingale equivalence follows
from GeneralTheoryOfProcesses §4.6 on `|W| * μ ∈ 𝒜_loc⁺`.

*Needs:* §1.1; GeneralTheoryOfProcesses §1.2, §1.4, §3.3, §4.6; Mathlib
`MeasureTheory.Measure.condKernel`, `StandardBorelSpace`, `ProbabilityTheory.Kernel`.

**Checks.**

- Deterministic measure `μ(ω; ·) = m` (σ-finite, `m({0} × E) = 0`): `μ` is already predictable and
  its own compensator `ν = μ`.
- Infinite-activity Lévy jump measure `μ` with `m(dt, dx) = dt ⊗ x⁻² 1_{0 < |x| ≤ 1} dx`: `μ` is
  `P̃`-σ-finite via `A_n = [0, n] × Ω × {|x| ≥ 1/n}` even though `μ([0, t] × ℝ) = ∞` for every
  `t > 0`.
- Negative control for `P̃`-σ-finiteness: `μ(ω; ·) = ∞ · δ_{(1, x_0)}` has no σ-finite compensator
  and fails uniqueness if non-σ-finite measures are permitted.

### 1.3 Integer-valued random measures, jump measures, and extended Poisson measures

An integer-valued random measure counts isolated marked events occurring at most once at any time
`t > 0`. This section proves the thin-set representation, constructs the jump measure `μ^X` of a
càdlàg adapted process, constructs good versions of `μ^p` with `ν({t} × E) ≤ 1`, characterizes
quasi-left-continuity via `ν({t} × ℝ^d) = 0`, and computes the compensator of an extended Poisson
random measure (Jacod–Shiryaev §§II.1b–II.1c, pp. 68–71).

**Targets.**

1. *Integer-valued random measures and thin-set representation* (JS Definition II.1.13, Proposition
   II.1.14, pp. 68–69). Define `IsIntegerValuedRandomMeasure`, `jumpMeasure`, and `atomMass`
   (`a_t(ω) = ν(ω; {t} × E)`). Prove that every integer-valued random measure `μ` on a nonempty
   standard Borel mark space satisfies `μ(ω) = ∑_{T_n ω < ∞} δ_{(T_n ω, β_{T_n ω}(ω))}` almost
   surely for disjoint positive stopping times `(T_n)` and an optional `E`-valued process `β`
   (`IsIntegerValuedRandomMeasure.exists_thin_representation`).
2. *Jump measure of a càdlàg adapted process* (JS Proposition II.1.16, p. 69). For every càdlàg
   adapted process `X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)`, `jumpMeasure X` is an integer-valued
   random measure satisfying `jumpMeasure X ω (Set.univ ×ˢ {0}) = 0`
   (`isIntegerValuedRandomMeasure_jumpMeasure`).
3. *Good version of `μ^p` and quasi-left-continuity* (JS Proposition II.1.17, Corollary II.1.19,
   p. 70). Every integer-valued random measure `μ` admits a version `ν` of its compensator with
   `atomMass ν t ω ≤ 1` identically and predictable support `{(t, ω) | 0 < atomMass ν t ω}`
   exhausted by disjoint predictable times (`IsIntegerValuedRandomMeasure.exists_good_compensator`).
   A càdlàg adapted `ℝ^d`-valued process `X` is quasi-left-continuous iff `(jumpMeasure X)^p`
   admits a version with `atomMass ν t ω = 0` identically
   (`isQuasiLeftContinuous_iff_exists_compensator_atom_eq_zero`).
4. *Extended Poisson random measures* (JS Definition II.1.20, Proposition II.1.21, pp. 70–71).
   Define `IsExtendedPoissonRandomMeasure` (integer-valued `μ` with σ-finite mean measure
   `m` whose future counts `μ(·, A)` on `A ⊆ (s, ∞) × E` with `m A < ∞` are independent of
   `𝓕 s`). Prove that `fun _ ↦ m` is the compensator of `μ`
   (`IsExtendedPoissonRandomMeasure.isRandomMeasureCompensator`).

*Route.* Target 1: cover `(ℝ≥0 × Ω) × E` by `P̃`-measurable `A_k` of finite Doléans measure; on
the full-measure event where `μ(ω; ·)` is finite on every `A_k`, `t ↦ μ(ω; (0, t] × ·)` restricted
to `A_k` is an adapted increasing integer-valued càdlàg process with jumps `≤ 1`, so its jump set
is exhausted by stopping times (GeneralTheoryOfProcesses §1.11). Extracting disjoint stopping
times `(T_n)` covering `D = {(t, ω) | μ(ω; {t} × E) = 1}` and reading the unique atom of
`μ(ω; {T_n} × ·)` via a Borel isomorphism `E ≃ ℝ` (or `StandardBorelSpace` measurable selection)
gives the optional process `β` representing `μ ω` almost surely. Target 2: `D = {ΔX ≠ 0}` is exhausted by stopping times (GeneralTheoryOfProcesses
§1.11), `t ↦ (X_t − X_{t−})` is optional, and `A_k = {(t, ω, x) | t ≤ k, ‖x‖ ≥ 1/k}` witnesses
`P̃`-σ-finiteness after localizing `τ_m = inf {t | μ^X((0, t] × {‖x‖ ≥ 1/k}) ≥ m}` since càdlàg
paths have finitely many jumps of size `≥ 1/k` on `[0, t]`. Target 3: from Proposition II.1.11 and
GeneralTheoryOfProcesses §4.8, `a_T = E[1_D(T) | 𝓕_{T-}] ≤ 1` a.s. at every predictable time `T`;
exhausting `J = {a > 0}` by predictable times `S_n` and zeroing `ν` on the evanescent set
`{a > 1}` gives the good version. Corollary II.1.19 follows because `X` is quasi-left-continuous
iff `P(T ∈ D, T < ∞) = 0` for all predictable `T` iff `a_T 1_{T < ∞} = 0` a.s. for all predictable
`T` iff `J` is evanescent (by the predictable section theorem, GeneralTheoryOfProcesses §1.8).
Target 4: test `W = 1_A · 1_{B × (s, t] × C}` with `B ∈ 𝓕_s`, `m(A) < ∞`, using independence of
`1_B` and `μ(A ∩ ((s, t] × C))`, and conclude by monotone class.

*Needs:* §1.1, §1.2; GeneralTheoryOfProcesses §1.8, §1.11, §4.6, §4.8; Mathlib
`StandardBorelSpace`, `MeasureTheory.Measure.sum`, `ProbabilityTheory.Indep`.

**Checks.**

- Deterministic jump `X_t = 1_{t ≥ 1}`: `μ^X = δ_{(1, 1)}` is predictable, `ν = δ_{(1, 1)}`,
  `a_1 = 1 > 0`, and `X` is not quasi-left-continuous.
- Homogeneous Poisson process `N` of rate `λ`: `μ^N = ∑_{ΔN_s = 1} δ_{(s, 1)}` is an extended
  Poisson random measure with intensity `m = λ dt ⊗ δ_1`, `a_t = 0` everywhere, and `N` is
  quasi-left-continuous.
- Negative control for `μ ω ({t} × E) ≤ 1`: a compound process jumping simultaneously at two
  distinct marks at `t = 1` violates `IsIntegerValuedRandomMeasure` and does not admit a single
  `E`-valued process `β_t`.

## Layer 2: Stochastic integrals with respect to compensated random measures

This layer develops Jacod–Shiryaev §II.1d (pp. 71–75): the slice integral `Ŵ` and predictable
projection lemma (Lemma II.1.25), the maximal integrand class `G_loc(μ)` and compensated
stochastic integral `W * (μ − ν)` (Definition II.1.27), agreement with `(W * μ) − (W * ν)` and
associativity (Propositions II.1.28 and II.1.30), the predictable variation criteria `C(W)`,
`C̄(W)`, and `C'(W)` (Theorem II.1.33), and the homogeneous Poisson specialization bridging to
`StochasticDifferentialEquationsWithJumps`.

### 2.1 Slice integrals, predictable projection lemma, and `G_loc(μ)`

For an integer-valued random measure `μ` with good compensator `ν`, the slice restriction
`(μ ω).restrict ({t} ×ˢ univ)` is either `0` or `δ_{(t, β_t(ω))}`, so `sliceIntegral μ W t ω`
equals `W(t, ω, β_t(ω)) 1_D(t, ω)` directly without choosing a representation `(D, β)`. To avoid
Bochner-integral junk values when a slice integral diverges, Lemma II.1.25 is stated first in
`ℝ≥0∞` and then in `ℝ` under explicit slice-integrability, and `InGloc` requires almost-sure slice
integrability `IsSliceIntegrable P ν W`.

**Targets.**

1. *Slice integrals and jump candidate.* Define `sliceLintegral`, `sliceIntegral` (`Ŵ`),
   `IsSliceIntegrable`, and `compensatedJump` (`W̃_t = sliceIntegral μ W t − sliceIntegral ν W t`;
   JS II.1.24, II.1.26, pp. 71–72).
2. **Slice predictable projection lemma** (JS Lemma II.1.25, p. 72). For every nonnegative
   `P̃`-measurable `W`, predictable time `T`, and `B ∈ 𝓕_{T-}`,
   `∫⁻_{B} 1_{T < ∞} sliceLintegral μ W T dP = ∫⁻_{B} 1_{T < ∞} sliceLintegral ν W T dP`
   (`lintegral_sliceLintegral_eq`). For real `P̃`-measurable `W`, whenever
   `∫⁻_{B} 1_{T < ∞} sliceLintegral ν (‖W‖ₑ) T dP < ∞`, the real set integral satisfies
   `∫_{B} 1_{T < ∞} W̃_T dP = 0` (`setIntegral_compensatedJump_eq_zero`).
3. **Class `G_loc(μ)` and compensated integral `W * (μ − ν)`** (JS Definition II.1.27, p. 72).
   Define `InGloc`, `IsCompensatedRMIntegral`, and `compensatedRMIntegral`. Prove that every
   `W ∈ G_loc(μ)` admits a compensated integral `X` (a purely discontinuous local martingale with
   `ΔX ≡ W̃`, `InGloc.exists_isCompensatedRMIntegral`), unique up to indistinguishability
   (`IsCompensatedRMIntegral.indistinguishable`).

*Route.* Target 2: for a predictable time `T` and `B ∈ 𝓕_{T-}`, the indicator `1_{[[T]] ∩ (ℝ≥0 × B)}`
is `𝓕.predictable`-measurable (GeneralTheoryOfProcesses §1.3), so applying the compensator
defining identity of §1.2 to `(s, ω, x) ↦ 1_{B}(ω) 1_{s = T(ω) < ∞} W(s, ω, x)` yields the `ℝ≥0∞`
equality immediately. Splitting real `W = W⁺ − W⁻` under the finite-integral hypothesis yields
`setIntegral_compensatedJump_eq_zero`. Target 3: if `W ∈ G_loc(μ)`, then `W̃` is optional with
`W̃_0 = 0`, `(∑_{s ≤ t} W̃_s²)^{1/2} ∈ 𝒜_loc⁺`, and at every predictable time `T`, the sets
`B_n = {sliceLintegral ν (‖W‖ₑ) T ≤ n} ∈ 𝓕_{T-}` exhaust `Ω` a.s. (by `IsSliceIntegrable`) and
satisfy `∫_B 1_{T < ∞} W̃_T dP = 0` by Target 2, so `HasZeroPredProjection 𝓕 P W̃` holds.
Theorem I.4.56c (§1.1) therefore produces a purely discontinuous local martingale `X` with
`ΔX ≡ W̃`, and §1.1 gives uniqueness up to indistinguishability.

*Needs:* §1.1, §1.2, §1.3; GeneralTheoryOfProcesses §1.3; Mathlib `MeasureTheory.lintegral`,
`MeasureTheory.integral`.

**Checks.**

- When `ν({t} × E) = 0` identically (quasi-left-continuous case), `Ŵ ≡ 0` and `W̃_t = W(t, β_t) 1_D(t)`.
- Slice-integrability negative control: let `T ≡ 1`, `U ~ Unif(0, 1)` be `𝓕_0`-measurable, and
  `β_1 | U ~ N(U⁻², 1)`. For every `ω`, `sliceIntegral ν (fun _ _ x ↦ x) 1 ω = U(ω)⁻² < ∞`,
  whereas globally `E|β_1| = ∞`, so unconditional Bochner `P[β_1 | 𝓕_{1-}]` returns `0 ≠ U⁻²`.
  Localizing on `B_n = {U ≥ 1/n} ∈ 𝓕_{1-}` recovers `∫_{B_n} W̃_1 dP = 0`.

### 2.2 Properties and predictable variation criteria (`C(W)`, `C̄(W)`, `C'(W)`)

This section develops the calculus of `W * (μ − ν)`—agreement with `(W * μ) − (W * ν)` when
`|W| * μ ∈ 𝒜_loc⁺`, stopping and associativity with predictable integrands, the exact
predictable criteria characterizing `ℳ²_loc`, `𝒜_loc`, and `G_loc(μ)` (Jacod–Shiryaev Propositions
II.1.28, II.1.30, Theorem II.1.33, pp. 72–75)—and bridges the homogeneous Poisson case to
`StochasticDifferentialEquationsWithJumps`.

**Targets.**

1. *Agreement and associativity* (JS Propositions II.1.28 and II.1.30, pp. 72–73). If `W` is
   `P̃`-measurable and `|W| * μ ∈ 𝒜_loc⁺`, then `W ∈ G_loc(μ)` and
   `W * (μ − ν) ≡ (W * μ) − (W * ν)` (`compensatedRMIntegral_eq_sub_of_locIntegrable`). If
   `W ∈ G_loc(μ)` and `H` is predictable with locally bounded paths, then `H · W ∈ G_loc(μ)` and
   `(H W) * (μ − ν) ≡ H ● (W * (μ − ν))` (`InGloc.mul_predictable`), in particular stopping
   `(W 1_{[[0, T]]}) * (μ − ν) ≡ (W * (μ − ν))^T`.
2. *Predictable variation functionals.* Define `rmQuadVar` (`C(W)`, JS II.1.31), `rmAbsVar`
   (`C̄(W)`, JS II.1.32), `rmSmallPart` (`W'`, JS II.1.35), `rmLargePart` (`W''`, JS II.1.35), and
   `rmHellingerVar` (`C'(W)`, JS II.1.36) in `ℝ≥0∞`.
3. **Predictable criteria for `G_loc(μ)`** (JS Theorem II.1.33a–d, pp. 73–74). For `P̃`-measurable
   `W` and good compensator `ν`:
   - (a) `W ∈ G_loc(μ)` and `W * (μ − ν) ∈ ℳ²_loc` iff `IsSliceIntegrable P ν W` and
     `C(W) ∈ 𝒜_loc⁺` (`inGloc_and_isLocallySquareIntegrable_iff`), in which case
     `⟨W * (μ − ν)⟩ = C(W)` (`predQuadVariation_compensatedRMIntegral_eq`, JS II.1.34);
   - (b) `W ∈ G_loc(μ)` and `W * (μ − ν) ∈ 𝒜_loc` iff `IsSliceIntegrable P ν W` and
     `C̄(W) ∈ 𝒜_loc⁺` (`inGloc_and_hasLocallyIntegrableVariation_iff`);
   - (c) `W ∈ G_loc(μ)` iff `IsSliceIntegrable P ν W` and `C(W') + C̄(W'') ∈ 𝒜_loc⁺`
     (`inGloc_iff`);
   - (d) if `W̃ ≥ −1` identically (and `IsSliceIntegrable P ν W`), then `Ŵ ≤ 1` on `{a < 1}` up to
     evanescence and `W ∈ G_loc(μ)` iff `C'(W) ∈ 𝒜_loc⁺` (`inGloc_iff_rmHellingerVar`).
4. **Homogeneous Poisson bridge** (`compensatedRMIntegral_of_homogeneous_poisson`). Every
   integer-valued filtered Poisson random measure of StochasticDifferentialEquationsWithJumps §1.1
   with intensity `nnvolume.prod F` is an `IsExtendedPoissonRandomMeasure` of intensity
   `nnvolume.prod F` (the converse is Watanabe's theorem in §5.1). For any extended Poisson random
   measure `μ` of intensity `nnvolume.prod F` and predictable `W` with almost surely finite energy
   `∫_{(0, t] × E} W² ds dF < ∞` for every `t`, `compensatedRMIntegral_of_homogeneous_poisson`
   proves `W ∈ G_loc(μ)`, `W * (μ − ν) ∈ ℳ²_loc`, and
   `⟨W * (μ − ν)⟩_t = ∫_{(0, t] × E} W² ds dF`. By `L²` elementary approximation in `ℳ²` and
   localization, `W * (μ − ν)` then coincides up to indistinguishability with
   `IsCompensatedPoissonIntegral` of StochasticDifferentialEquationsWithJumps §§1.2–1.3.

*Route.* Target 1: when `|W| * μ ∈ 𝒜_loc⁺`, `(W * μ) − (W * ν)` is a local martingale of locally
integrable variation (§1.2), hence purely discontinuous (§1.1), with jump `W̃`; uniqueness from
jumps (§1.1) gives agreement. For associativity, `(HW)~ = H W̃`, so `HW ∈ G_loc(μ)`, and both
`(HW) * (μ − ν)` and `H ● (W * (μ − ν))` are purely discontinuous local martingales (§1.1) with
jump `H W̃` (SemimartingaleIntegration §5.4). Target 3(a): exhaust `J = {a > 0}` by disjoint
predictable times `(S_n)` (§1.3); then `A_t = ∑_{s ≤ t} W̃_s² = (W − Ŵ)² * μ_t + ∑_n 1_{D^c}(S_n) Ŵ_{S_n}² 1_{S_n ≤ t}`.
Since `1 − a` is the predictable projection of `1_{D^c}` (§2.1), `E[A_S] = E[C(W)_S]` for every
stopping time `S`, so `A ∈ 𝒜_loc⁺ ↔ C(W) ∈ 𝒜_loc⁺`, and Theorem I.4.56a (§1.1) plus
`⟨X⟩ = [X]^p = A^p = C(W)` conclude. Target 3(b) is identical with `|W̃_s|` and Theorem I.4.56b.
Target 3(c) splits `W = W' + W''`, applying (a) to `W'` (`|W̃'| ≤ 2`) and (b) to `W''` via
`A = ∑_{s ≤ ·} ΔM_s 1_{|ΔM_s| > 1} ∈ 𝒜_loc`. Target 3(d) uses `W̃ ≥ −1` to deduce
`Ŵ_{S_n} 1_{D^c}(S_n) ≤ 1_{D^c}(S_n)`, hence `Ŵ ≤ 1` on `{a < 1}`, and uses the elementary
two-sided inequality `(1 − √(1 + y))² ≤ y² 1_{|y| ≤ 1} + |y| 1_{|y| > 1} ≤ (1 − √2)⁻² (1 − √(1 + y))²`
for `y ≥ −1`. Target 4: since `(nnvolume.prod F)({t} × E) = 0`, `a ≡ 0`, `Ŵ ≡ 0`, and
`C(W)_t = ∫_{(0, t] × E} W² ds dF` is continuous and finite a.s., hence locally bounded (`∈ 𝒜_loc⁺`);
agreement with `IsCompensatedPoissonIntegral` follows by checking the `L²` elementary
approximation in `ℳ²` and localizing.

*Needs:* §1.1, §1.2, §1.3, §2.1; SemimartingaleIntegration §2.2, §5.4, §8.3;
StochasticDifferentialEquationsWithJumps §1.1, §1.2, §1.3; Mathlib `Real.sqrt`.

**Checks.**

- Homogeneous Poisson measure `ν = ds ⊗ F(dx)`: `a_s = 0` and `Ŵ_s = 0`, so `C(W)_t = W² * ν_t`,
  `C̄(W)_t = |W| * ν_t`, and `C'(W)_t = (1 − √(1 + W))² * ν_t`.
- Discrete single jump at `t = 1` with `ν({1} × dx) = p δ_1(dx)` (`0 < p < 1`) and `W(1, x) = 1`:
  `a_1 = p`, `Ŵ_1 = p`, `W̃_1 = 1_{D}(1) − p`, and `C(W)_1 = (1 − p)² p + (1 − p) p² = p(1 − p) = Var(W̃_1)`.
- Negative control for `W̃ ≥ −1` vs `W ≥ −1` in Theorem II.1.33d: take `ν({1} × dx) = (1/2) δ_1(dx)`
  and `W(1, 1) = 5 ≥ −1`. Then `a_1 = 1/2 < 1` and `Ŵ_1 = 5/2 > 1`, so `1 − Ŵ_1 < 0` and
  `W̃_1 = −5/2 < −1` on `D^c`, violating `W̃ ≥ −1`.

## Layer 3: Characteristics and canonical representation of semimartingales

This layer develops Jacod–Shiryaev §§II.2a–II.2c (pp. 75–85): truncation functions `𝒞_t^d`, the
triplet of characteristics `(B(h), C, ν)`, good versions and differential characteristics
`(A, b, c, K)`, the modified second characteristic `C̃(h)`, the local-martingale criterion
(Theorem II.2.21), change of truncation (Proposition II.2.24), special and locally
square-integrable criteria (Proposition II.2.29), characteristics of `X − B` (Proposition
II.2.32), and the canonical representation (Theorem II.2.34, Corollary II.2.38).

### 3.1 Truncation functions and the triplet of characteristics

A general semimartingale may have non-integrable large jumps, so it has no unique predictable
drift without first cutting off large jumps via a truncation function `h ∈ 𝒞_t^d`. This section
defines `IsTruncationFunction`, `IsAdmissibleTriplet`, and `IsCharacteristics`, proves that the
truncated process `X(h)` is special, establishes existence of a good version with differential
characteristics `(A, b, c, K)`, and proves uniqueness of `(B, C, ν)` (Jacod–Shiryaev II.2.3–II.2.15,
pp. 75–78).

**Targets.**

1. *Truncation functions and truncated process* (JS Definitions II.2.3–II.2.4, Lemma II.2.5,
   pp. 75–76). Define `IsTruncationFunction`, `standardTruncation`, `largeJumpProcess` (`X̌(h)`),
   and `truncatedProcess` (`X(h) = X − X̌(h)`). Prove `isTruncationFunction_standardTruncation`
   and that `X(h)` has bounded jumps and is a special semimartingale
   (`IsSemimartingale.isSpecialSemimartingale_truncatedProcess`).
2. *Admissible triplets and characteristics* (JS Definitions II.2.6, II.2.9, II.2.12–II.2.15,
   pp. 76–78). Define `IsAdmissibleTriplet` (all four boundary conditions `B 0 = 0`, `C 0 = 0`,
   `ν({0} × ℝ^d) = 0`, `ν(ℝ≥0 × {0}) = 0`, positive-semidefinite increments of `C`,
   `ν({t} × ℝ^d) ≤ 1`, `(‖x‖² ∧ 1) * ν_t < ∞`, and `ΔB_t = ∫ h(x) ν({t} × dx)`) and
   `IsCharacteristics`.
3. **Good version and differential characteristics** (JS Proposition II.2.9, eqs. 2.10–2.11,
   pp. 77–78). Every `ℝ^d`-valued semimartingale `X` admits an admissible version `(B, C, ν)` of
   its characteristics together with a predictable increasing right-continuous process `A` (`A 0 = 0`),
   predictable densities `b`, `c` (`c` positive semidefinite), and a predictable kernel `K`
   satisfying the fiberwise bounds `K(s, ω)({0}) = 0`, `∫ (‖x‖² ∧ 1) dK(s, ω) ≤ 1`,
   `ΔA_s(ω) > 0 ⇒ b_s(ω) = ∫ h(x) K(s, ω)(dx)`, and `ΔA_s(ω) K(s, ω)(ℝ^d) ≤ 1`, together with
   `B = b ● A`, `C = c ● A`, `ν(dt, dx) = dA_t K_t(dx)`
   (`IsSemimartingale.exists_good_characteristics`).
4. **Uniqueness of characteristics** (JS Remark II.2.8, p. 77). Any two versions `(B, C, ν)` and
   `(B', C', ν')` of the characteristics of `X` relative to `h` satisfy `B ≡ B'`, `C ≡ C'`, and
   `∀ᵐ ω ∂P, ν ω = ν' ω` (`IsCharacteristics.unique`).

*Route.* Target 1: `X̌(h)` has finite variation because `h = id` near `0` and càdlàg paths have
only finitely many jumps outside any neighborhood of `0` on `[0, t]`; hence `X(h) = X − X̌(h)` is
a semimartingale with `‖ΔX(h)‖ = ‖h(ΔX)‖ ≤ M`, so its supremum is locally integrable and `X(h)` is
special by SemimartingaleIntegration §3.2. Target 3: take the canonical decomposition
`X(h) = X_0 + M(h) + B` (SemimartingaleIntegration §3.2), `C^{ij} = ⟨X^{c, i}, X^{c, j}⟩`, and a
good compensator `ν` of `jumpMeasure X` (§1.3). By SemimartingaleIntegration §8.3,
`∑_{s ≤ t} (‖ΔX_s‖² ∧ 1) ≤ [X]_t + ∑_{s ≤ t} 1_{‖ΔX_s‖ > 1}` has locally integrable jumps, hence
lies in `𝒜_loc⁺`, giving `(‖x‖² ∧ 1) * ν_t < ∞` a.s. At every predictable time `T`,
`ΔB_T = E[ΔX(h)_T | 𝓕_{T-}] = E[h(ΔX_T) | 𝓕_{T-}] = ∫ h(x) ν({T} × dx)` a.s. (§2.1 and
GeneralTheoryOfProcesses §4.8). Set `A = Var(B) + ∑_i C^{ii} + ((‖x‖² ∧ 1) * ν)` (adjusted on an
evanescent set to be finite-valued everywhere), read predictable densities `b, c` by
GeneralTheoryOfProcesses §4.7 and the kernel `K` by §1.2, and adjust on a single null set so
`(c t ω).PosSemidef` and `IsAdmissibleTriplet` hold identically. Target 4 follows from uniqueness
of the canonical decomposition (SemimartingaleIntegration §3.2), uniqueness of `⟨X^{c, i}, X^{c, j}⟩`
(SemimartingaleIntegration §2.2), and uniqueness of the random-measure compensator (§1.2).

*Needs:* §1.2, §1.3, §2.1; GeneralTheoryOfProcesses §4.2, §4.7, §4.8; SemimartingaleIntegration
§2.2, §3.1, §3.2, §8.3; Mathlib `Matrix.PosSemidef`, `EuclideanSpace`.

**Checks.**

- Standard `d`-dimensional Brownian motion `W`: `B = 0`, `C^{ij}_t = δ_{ij} t`, `ν = 0` for every
  truncation function `h`.
- Standard Poisson process `N` of rate `λ` (`d = 1`): `C = 0`, `ν(dt, dx) = λ dt ⊗ δ_1(dx)`, and
  `B(h)_t = λ h(1) t`; for `standardTruncation 1`, `h(1) = 1` so `B_t = λ t`, whereas for
  `h'(x) = x 1_{|x| < 1}`, `h'(1) = 0` so `B'_t = 0`.
- Negative control for `Measurable h`: a non-measurable bounded function equal to `id` on `B(0, 1)`
  fails measurability of `X̌(h)` and `h * ν`.

### 3.2 Modified second characteristic and local-martingale characterization

For limit theorems and martingale problems, it is convenient to replace `C` by the modified second
characteristic `C̃(h) = ⟨M(h)⟩`, which absorbs the small-jump quadratic variation. This section
proves the formula for `C̃(h)` with its jump-subtraction term `−∑ ΔB^i ΔB^j` and proves the
local-martingale characterization of characteristics (Jacod–Shiryaev II.2.16–II.2.21, pp. 79–81).

**Targets.**

1. *Modified second characteristic* (JS Definition II.2.16, Proposition II.2.17, eq. 2.18, p. 79).
   Define `modifiedSecondChar` (`C̃^{ij}(h)_t = C^{ij}_t + (h^i h^j) * ν_t − ∑_{s ≤ t} ΔB^i_s ΔB^j_s`)
   and `IsVanishingNearZero` (`𝒞_0^+(ℝ^d)`, JS II.2.20, p. 80). Prove that
   `M(h) = X(h) − X_0 − B ∈ ℳ²_loc` with `⟨M(h)^i, M(h)^j⟩ = C̃^{ij}(h)`
   (`IsCharacteristics.predQuadCovariation_truncated`).
2. **Local-martingale characterization of characteristics** (JS Theorem II.2.21, pp. 80–81). For
   an adapted càdlàg `X` and an admissible candidate triplet `(B, C, ν)` relative to `h`, `X` is a
   semimartingale with characteristics `(B, C, ν)` iff (i) `M(h) = X(h) − X_0 − B ∈ ℳ_loc`,
   (ii) `M(h)^i M(h)^j − C̃^{ij}(h) ∈ ℳ_loc` for all `i, j`, and (iii) `g * μ^X − g * ν ∈ ℳ_loc`
   for all `g ∈ 𝒞_0^+(ℝ^d)` (`isCharacteristics_iff_isLocalMartingale`).

*Route.* Target 1: `M(h)` has bounded jumps `|ΔM(h)| ≤ 2 sup ‖h‖`, so `M(h) ∈ ℳ²_loc`. Writing
`[M^i, M^j] = [X(h)^i, X(h)^j] − [B^i, B^j] − [M^i, B^j] − [M^j, B^i]`, the cross terms `[M, B]`
are local martingales (GeneralTheoryOfProcesses §4.5 and SemimartingaleIntegration §8.2 since `B`
is predictable of finite variation), `[B^i, B^j]_t = ∑_{s ≤ t} ΔB^i_s ΔB^j_s` is predictable, and
`[X(h)^i, X(h)^j] = C^{ij} + (h^i h^j) * μ^X` has compensator `C^{ij} + (h^i h^j) * ν` (§1.2).
Target 2: `(⇒)` follows from Definition II.2.6, Target 1, and §1.2. `(⇐)`: condition (i) shows
`X = X_0 + X̌(h) + M(h) + B` is a semimartingale with first characteristic `B`; condition (iii)
with localization and monotone class identifies `E[W * μ^X_∞] = E[W * ν_∞]` for all nonnegative
`P̃`-measurable `W` supported away from `{x = 0}`, and since BOTH `μ^X` and `ν` assign mass `0` to
`ℝ≥0 × {0}` (by `IsAdmissibleTriplet.ν_no_zero_jump`), `ν` is the compensator of `μ^X`; condition
(ii) identifies `⟨M(h)^i, M(h)^j⟩ = C̃^{ij}(h)`, which by Target 1 forces
`⟨X^{c, i}, X^{c, j}⟩ = C^{ij}`.

*Needs:* §1.2, §1.3, §3.1; GeneralTheoryOfProcesses §4.5, §4.6; SemimartingaleIntegration §2.2,
§8.2, §8.3.

**Checks.**

- Deterministic jump `X_t = 1_{t ≥ 1}` with `standardTruncation 1`: `B_t = 1_{t ≥ 1}`, `C = 0`,
  `ν = δ_{(1, 1)}`, `M(h) ≡ 0`, and `C̃(h)_1 = 0 + 1 − 1² = 0 = ⟨M(h)⟩_1`. Dropping `−∑ (ΔB_s)²`
  would wrongly yield `C̃_1 = 1 ≠ 0`.
- Negative control for `ν(ω; ℝ≥0 × {0}) = 0`: replacing `ν` by `ν' = ν + nnvolume ⊗ δ_0` leaves
  `B`, `C`, `C̃(h)`, and every `g * ν` (`g ∈ 𝒞_0^+`) unchanged, so omitting `ν_no_zero_jump` makes
  Theorem II.2.21 false.

### 3.3 Change of truncation, special/`ℳ²_loc` criteria, and canonical representation

This section proves how characteristics transform under changing the truncation function `h`,
reads off special and locally square-integrable semimartingales directly from `ν`, computes the
characteristics of `X − B`, and establishes the canonical representation of every semimartingale
(Jacod–Shiryaev II.2.24–II.2.38, pp. 81–85).

**Targets.**

1. *Change of truncation* (JS Proposition II.2.24, p. 81). For `h, h' ∈ 𝒞_t^d`,
   `‖h' − h‖ * ν ∈ 𝒜_loc⁺` and `B(h') − B(h) ≡ (h' − h) * ν` (`IsCharacteristics.change_truncation`).
2. **Special and locally square-integrable criteria** (JS Proposition II.2.29, pp. 82–83).
   - `X` is a special semimartingale iff `(‖x‖² ∧ ‖x‖) * ν ∈ 𝒜_loc⁺` (in `ℝ≥0∞`,
     `IsCharacteristics.isSpecialSemimartingale_iff`), in which case its canonical predictable
     drift is `A ≡ B(h) + (x − h(x)) * ν` (`IsCharacteristics.canonical_drift_eq`).
   - `X` is special with locally square-integrable martingale part `N` iff `‖x‖² * ν ∈ 𝒜_loc⁺`
     (in `ℝ≥0∞`, `IsCharacteristics.exists_locallySquareIntegrable_canonical_iff`).
3. *Characteristics of `X − B`* (JS Proposition II.2.32, p. 83). Subtracting `B` preserves `C` and
   shifts `ν` by `−ΔB_s` with atoms `(1 − a_s) δ_{−ΔB_s}` on `{ΔB_s ≠ 0}`
   (`IsCharacteristics.sub_firstCharacteristic`).
4. **Canonical representation of a semimartingale** (JS Theorem II.2.34, Corollary II.2.38,
   pp. 84–85). For every coordinate `i`, `h^i ∈ G_loc(μ^X)` and
   `X^i ≡ X_0^i + (X^c)^i + h^i * (μ^X − ν) + (x^i − h^i(x)) * μ^X + B(h)^i`
   (`IsCharacteristics.canonical_representation`). When `X` is special with canonical drift `A`,
   `x^i ∈ G_loc(μ^X)` and `X^i ≡ X_0^i + (X^c)^i + x^i * (μ^X − ν) + A^i`
   (`IsCharacteristics.canonical_representation_special`).

*Route.* Target 1: `X(h') − X(h) = (h' − h) * μ^X` has finite variation and bounded jumps, hence
lies in `𝒜_loc`, so its compensator is `(h' − h) * ν` (§1.2) and uniqueness of canonical
decomposition gives `B(h') − B(h) ≡ (h' − h) * ν`. Target 2: `X` is special iff `X̌(h) = (x − h(x)) * μ^X`
is special iff `‖x − h(x)‖ * μ^X ∈ 𝒜_loc⁺` iff `‖x − h(x)‖ * ν ∈ 𝒜_loc⁺` iff
`(‖x‖² ∧ ‖x‖) * ν ∈ 𝒜_loc⁺` (since `(‖x‖² ∧ 1) * ν ∈ 𝒜_loc⁺` and `‖x‖² ∧ ‖x‖` is comparable to
`‖x − h(x)‖ + (‖x‖² ∧ 1)`). For locally square-integrable `N`, use `[N^i] = C^{ii} + (x^i)² * μ^X − [A^i] − 2[A^i, N^i]`
as in §3.2. Target 3: compute `W * μ^{X − B}` directly from `Δ(X − B) = ΔX − ΔB` and take
compensators using §1.3 and §2.1. Target 4: in the canonical decomposition `X(h) = X_0 + M(h) + B`,
`M(h) = M(h)^c + M(h)^d` with `M(h)^c = X^c` and `ΔM(h)^d = ΔM(h) = h(ΔX) − ΔB = (h)~` (by
`IsAdmissibleTriplet.jump_B_eq`), so `h^i ∈ G_loc(μ^X)` and `M(h)^{d, i} ≡ h^i * (μ^X − ν)` by
uniqueness from jumps (§1.1, §2.1); adding `X̌(h) = (x − h(x)) * μ^X` yields Theorem II.2.34, and
combining with Target 2 yields Corollary II.2.38.

*Needs:* §1.1, §1.2, §1.3, §2.1, §2.2, §3.1, §3.2; SemimartingaleIntegration §3.2, §8.3.

**Checks.**

- Symmetric Cauchy process (`d = 1`, `B = 0`, `C = 0`, `ν(dt, dx) = π⁻¹ x⁻² dt dx`):
  `(x² ∧ 1) * ν_t < ∞`, but `(x² ∧ |x|) * ν_t = ∞` for every `t > 0`, so the Cauchy process is a
  semimartingale that is not special.
- Compound Poisson process with jump law having finite first moment and infinite second moment:
  `(|x|² ∧ |x|) * ν ∈ 𝒜_loc⁺` (special), while `|x|² * ν_t = ∞` (not locally square-integrable).

## Layer 4: Doléans-Dade exponential, exponential characterization, and discrete examples

This layer provides the Chapter I bridge on the Doléans-Dade stochastic exponential for general
real and complex semimartingales with jumps (Theorem I.4.61), establishes the Fourier exponential
and bounded-`C²` characterizations of characteristics (Jacod–Shiryaev §II.2d), and computes
characteristics for discrete time-changed, one-point, and empirical processes (Jacod–Shiryaev §II.3).

### 4.1 The Doléans-Dade stochastic exponential

The stochastic exponential `ℰ(X)` solves the linear stochastic differential equation
`Y = 1 + Y₋ ● X` for any real or complex semimartingale `X` with `X 0 = 0` (Jacod–Shiryaev
Theorems I.4.61 and I.4.63, pp. 58–60). Because `Complex.log` has a branch cut on `(−∞, 0]` and a
pole at `0`, the jump product is split at `‖ΔX_s‖ > 1/2`: a finite product `finprod` handles all
large jumps (including `ΔX_s = −1`, where `ℰ(X)` vanishes and stays `0`), while the small jumps
stay inside the disk `B(1, 1/2)` where `Complex.log (1 + z) − z = O(‖z‖²)` is unconditionally
summable. Guarding the closed-form product pathwise on local square-summability of jumps ensures
càdlàg (and, under `HasFiniteVariation X`, finite-variation) paths for every `ω` while holding
almost surely for every semimartingale.

**Targets.**

1. *Complex semimartingale calculus.* Define `IsComplexSemimartingale`, `IsComplexLocalMartingale`,
   `complexSemimartIntegral`, bilinear continuous quadratic variation `complexContQuadVar`
   (`⟨Uᶜ⟩ − ⟨Vᶜ⟩ + 2 i ⟨Uᶜ, Vᶜ⟩` for `X = U + i V`), and bilinear `complexCovariation`.
2. **Real and complex Doléans-Dade exponential** (JS Theorems I.4.61 and I.4.63, pp. 58–60).
   Define `doleansDadeExpReal` and `doleansDadeExpComplex`. Prove for both real
   (`doleansDadeExpReal_spec`) and complex (`doleansDadeExpComplex_spec`) semimartingales `X` with
   `X 0 = 0` that `ℰ(X)` is the unique semimartingale solving `Y = 1 + Y₋ ● X`, preserves finite
   variation (I.4.61a) and local martingales (I.4.61b), and for `T = inf {t | ΔX_t = −1}`
   satisfies `ℰ(X) ≠ 0` on `[[0, T[[`, `ℰ(X)₋ ≠ 0` on `[[0, T]]`, and `ℰ(X) = 0` on `[[T, ∞[[`
   a.s. (I.4.61c); in the real case, `ΔX > −1` everywhere gives `ℰ(X) > 0` and `ℰ(X)₋ > 0` a.s.

*Route.* On a càdlàg semimartingale path, `∑_{s ≤ t} ‖ΔX_s‖² ≤ [X]_t < ∞`
(SemimartingaleIntegration §8.3), so `∑_{‖ΔX_s‖ ≤ 1/2} ‖log(1 + ΔX_s) − ΔX_s‖ < ∞`, and only
finitely many jumps satisfy `‖ΔX_s‖ > 1/2` on `[0, t]`. Thus the product factor `V_t` is an
adapted càdlàg finite-variation process with `V_0 = 1` and `ΔV_s = V_{s−}((1 + ΔX_s) e^{−ΔX_s} − 1)`.
Applying Itô's formula (SemimartingaleIntegration §9.2) to `U_t = exp(X_t − ½ ⟨Xᶜ, Xᶜ⟩_t)` and
the product rule to `Y = U V` yields `Y = 1 + Y₋ ● X`. Uniqueness: if `Z` also solves
`Z = 1 + Z₋ ● X`, first stop before `τ = inf {t | ΔX_t = −1}` (where `Y` and `Y₋` stay bounded
away from `0` locally) and apply Itô's formula to `Z / Y`, finding `d(Z / Y) = 0`, hence `Z = Y`
on `[[0, τ[[`; at `τ`, `Z_τ = Z_{τ−}(1 + ΔX_τ) = 0 = Y_τ`, and after `τ` repeat inductively on
the finitely many times on `[0, t]` with `ΔX_s = −1`. Local-martingale preservation follows from
`Y = 1 + Y₋ ● X` because `Y₋` is locally bounded predictable (SemimartingaleIntegration §4.7).

*Needs:* GeneralTheoryOfProcesses §0.2, §4.2; SemimartingaleIntegration §4.7, §5.4, §8.2, §8.3,
§9.1, §9.2; Mathlib `Complex.exp`, `Complex.log`, `finprod`.

**Checks.**

- Pure imaginary Brownian motion `X = i W`: `U = 0`, `V = W`, bilinear `⟨Xᶜ, Xᶜ⟩_t = −t`, so
  `ℰ(i W)_t = exp(i W_t + t/2)`, a complex martingale. (Sesquilinear `⟨Xᶜ, Xᶜ⟩_t = +t` would give
  `exp(i W_t − t/2)`, which is not a martingale.)
- Real Poisson process `X_t = c N_t` (`c = −1`): `ℰ(−N)_t = 1_{t < T_1}` vanishes identically from
  the first jump `T_1` onward, confirming that the `finprod` split handles `ΔX = −1` without
  taking `log 0`.

### 4.2 Exponential and bounded-`C²` characterizations of characteristics

This section proves the Fourier exponential and bounded-`C²` martingale-problem characterizations
of semimartingale characteristics, the `d`-dimensional Lévy–Khintchine uniqueness lemma, the
quotient characterization via `e^{i⟪u, X⟫} / ℰ(A(u))`, and the conditional characteristic function
of jumps at predictable times (Jacod–Shiryaev §II.2d, pp. 85–91).

**Targets.**

1. **`d`-dimensional Lévy–Khintchine uniqueness** (JS Lemma II.2.44, p. 86). Define
   `levyKhintchineExponent` and prove that `(b, c, F)` with `c.PosSemidef`, `F {0} = 0`, and
   `∫⁻ (‖x‖² ∧ 1) dF < ∞` is uniquely determined by `u ↦ levyKhintchineExponent h b c F u`
   (`levyKhintchineExponent_injective`).
2. **Exponential and bounded-`C²` characterization** (JS Theorem II.2.42, p. 86). Define the
   complex predictable finite-variation Fourier cumulant `characteristicCumulant` (`A(u)`, JS eq.
   2.40) and `characteristicOperatorProcess` (JS eq. 2.43). For an adapted càdlàg `X` and an
   admissible candidate triplet `(B, C, ν)`, prove the equivalence (`isCharacteristics_tfae`) of:
   - (a) `IsCharacteristics 𝓕 P h X B C ν`;
   - (b) for every `u ∈ ℝ^d`, `e^{i⟪u, X⟫} − e^{i⟪u, X_0⟫} − e^{i⟪u, X₋⟫} ● A(u)` is a complex
     local martingale;
   - (c) for every bounded `C²` function `f : ℝ^d → ℝ` with bounded first and second derivatives,
     `f(X) − f(X_0) − characteristicOperatorProcess h B C ν X f` is a local martingale.
3. **Quotient exponential characterization and predictable-jump Fourier formula** (JS Definition
   II.2.46, Theorem II.2.47, Corollary II.2.48, Lemma II.2.54, pp. 88–91). Define
   `IsLocalMartingaleOnIco`. With `G(u) = ℰ(A(u))` and `T(u) = inf {t | ΔA(u)_t = −1}`, prove that
   characteristics `(B, C, ν)` imply `e^{i⟪u, X⟫} / G(u)` is a local martingale on `[[0, T(u)[[`,
   and when `ΔA(u) ≠ −1` identically for all `u`, `e^{i⟪u, X⟫} / G(u) ∈ ℳ_loc` for all `u` is
   equivalent to `IsCharacteristics 𝓕 P h X B C ν` (`isCharacteristics_exponential_quotient`).
   Prove `E[e^{i⟪u, ΔX_T⟫} | 𝓕_{T-}] = 1 + ΔA(u)_T` on `{T < ∞}` for every predictable time `T`
   (`IsCharacteristics.condExp_exp_jumpAt`).

*Route.* Target 1: for `w ≠ 0`, `½ ∫_{-1}^1 ψ(u + s w) ds` carries quadratic term
`−½ uᵀ c u − (1/6) wᵀ c w`, so `φ_w(u) = ψ(u) − ½ ∫_{-1}^1 ψ(u + s w) ds` equals
`+(1/6) (wᵀ c w) + ∫ (1 − sin(⟪w, x⟫) / ⟪w, x⟫) e^{i⟪u, x⟫} F(dx)`, which is the Fourier transform
of the finite measure `(1/6)(wᵀ c w) δ_0 + (1 − sin(⟪w, x⟫) / ⟪w, x⟫) F(dx)` (since
`1 − sin y / y > 0` for `y ≠ 0` and behaves like `y²/6` near `0`). Uniqueness of Fourier
transforms of finite measures on `ℝ^d` (`Measure.ext_of_charFun`) recovers `wᵀ c w` and `F` for
all `w ≠ 0`, hence `c`, `F`, and finally `b`. Target 2: `(a) ⇒ (c)` applies Itô's formula
(SemimartingaleIntegration §9.2) to `f(X)` and inserts the canonical representation (§3.3);
`(c) ⇒ (b)` applies `(c)` to the real and imaginary parts of `x ↦ e^{i⟪u, x⟫}`; `(b) ⇒ (a)`:
first deduce `X` is a semimartingale by testing `e^{i⟪u, X⟫}` near `u = 0` and taking a local
smooth inverse of `(cos(u_k x), sin(u_k x))` (JS pp. 87–88), then denote the true characteristics
of `X` by `(B', C', ν')` with cumulant `A'(u)`; uniqueness of canonical decomposition of the
bounded special semimartingale `e^{i⟪u, X⟫}` forces `A(u) ≡ A'(u)` for all `u ∈ ℚ^d`, hence
`(B, C, ν) = (B', C', ν')` by Target 1. Target 3: for Theorem II.2.47, `|G(u)|` is decreasing
(`|1 + ΔA(u)| ≤ 1`), so `R_n = inf {t | |G(u)_t| ≤ 1/n}` is announced by stopping times `T_n ↑ T(u)`
on which `|G(u)| ≥ 1/n`; applying Itô's formula to `e^{i⟪u, X⟫} / G(u)` on `[[0, T_n]]` gives
`e^{i⟪u, X⟫}/G(u) = 1 + G(u)₋⁻¹ ● N − (G(u)₋(1 + ΔA(u)))⁻¹ ● ∑ ΔN ΔA(u) ∈ ℳ_loc`. Corollary
II.2.48 reverses this by writing `e^{i⟪u, X⟫} = G(u) M(u)` and applying the product rule. Lemma
II.2.54 follows from §2.1 (`W(x) = e^{i⟪u, x⟫} − 1`) and `ΔB_T = ∫ h(x) ν({T} × dx)`.

*Needs:* §2.1, §3.1, §3.2, §3.3, §4.1; GeneralTheoryOfProcesses §1.5, §4.5;
SemimartingaleIntegration §3.2, §9.2, §9.4; Mathlib `MeasureTheory.Measure.ext_of_charFun`,
`ContDiff`.

**Checks.**

- Deterministic jump `X_t = π 1_{t ≥ 1}` (`d = 1`) at frequency `u = 1`: `1 + ΔA(1)_1 = e^{iπ} = −1`
  is nonzero, whereas a symmetric Rademacher jump `±π/2` at `t = 1` gives
  `1 + ΔA(1)_1 = cos(π/2) = 0`, so `ΔA(1)_1 = −1`, `G(1)_1 = 0`, and `T(1) = 1 < ∞`—showing why
  Theorem II.2.47 restricts to `[[0, T(u)[[`.
- Negative control for `ν(ω; ℝ≥0 × {0}) = 0`: `ν + nnvolume ⊗ δ_0` leaves `A(u)` and
  `characteristicOperatorProcess` unchanged since `e^{i⟪u, 0⟫} − 1 − i⟪u, h(0)⟫ = 0`.

### 4.3 Time-changed discrete semimartingales, one-point, and empirical processes

This section computes explicit characteristics for the canonical discrete-time and point-process
families used in functional limit theorems: time-changed discrete partial sums, one-point
processes, and normalized empirical processes (Jacod–Shiryaev §§II.3a–II.3d, pp. 91–101). Unlike
[PointProcessLikelihood](../PointProcessLikelihood/README.md) §3.4 (which states the hazard
compensator in prose on the canonical `TemporalPointMeasure` carrier), the results here establish
compiled Lean formulas on `ℝ≥0`-indexed processes and extract the full semimartingale
characteristics `(B^n, 0, ν^n)` of the normalized empirical process.

**Targets.**

1. *Time-changed discrete semimartingales* (JS Definition II.3.5, Lemma II.3.8, Theorem II.3.11,
   pp. 93–96). Define `IsTimeChange`, `timeChangedFiltration` (`𝓕_t = 𝓖_{σ_t}`), and
   `timeChangedPartialSum` (`Y_t = ∑_{1 ≤ k ≤ σ_t} U_k`). Prove that when `𝓕` is
   right-continuous, `Y` is a semimartingale on `(𝓕.nullAugment P, P.completion)` with `C = 0`,
   `B_t = ∑_{1 ≤ k ≤ σ_t} E[h(U_k) | 𝓖_{k−1}]`, and
   `ν([0, t] × g) = ∑_{1 ≤ k ≤ σ_t} E[g(U_k) 1_{U_k ≠ 0} | 𝓖_{k−1}]`
   (`timeChangedPartialSum_characteristics`).
2. *One-point processes* (JS Theorem II.3.26, pp. 97–99). Define `onePointProcess` (`N_t = 1_{T ≤ t}`)
   and `cumulativeHazard` (`α(t) = ∫_{(0, t]} F([s, ∞])⁻¹ F(ds)`). Prove that in its completed
   natural filtration, `N` admits a predictable compensator `A` agreeing almost surely for all `t`
   with the finite-valued cumulative hazard `α(t ∧ T)` (`onePointProcess_compensator`).
3. *Empirical processes* (JS Propositions II.3.32 and II.3.36, pp. 99–101). For i.i.d. positive
   random variables `Z_1, …, Z_n` with continuous law `G = g · nnvolume`, prove that
   `Y^n_t = ∑_i 1_{Z_i ≤ t}` admits a compensator `A^n` agreeing almost surely with
   `∫_{(0, t]} (n − Y^n_{s−}) g(s) / G([s, ∞)) ds` and that the centered normalized empirical
   process `V^n_t = n^{−1/2}(Y^n_t − n G((0, t]))` has characteristics `(B^n, 0, ν^n)` agreeing
   almost surely with `B^n_t = −∫_{(0, t]} V^n_{s−} g(s) / G([s, ∞)) ds` and
   `ν^n(dt, dx) = (n − Y^n_{t−}) (g(t) / G([t, ∞))) dt ⊗ δ_{n^{−1/2}}(dx)` for any `h ∈ 𝒞_t^1`
   with `h(x) = x` on `[−1, 1]` (`empiricalProcess_characteristics`).

*Route.* Target 1: `τ_k = inf {t | σ_t ≥ k}` is a predictable time on `𝓕` whose traces satisfy
`𝓖_{k−1} = 𝓕_{τ_k−}` and `𝓖_k = 𝓕_{τ_k}` on `{τ_k < ∞}` (JS Lemma II.3.8). Since `Y` is a pure
finite-variation jump process jumping only at `(τ_k)` with `ΔY_{τ_k} = U_k`, `C = 0` and computing
the compensators of `h(ΔY)` and `g * μ^Y` at the predictable times `τ_k` via
GeneralTheoryOfProcesses §4.8 gives `(B, 0, ν)`. Target 2: describe the natural filtration `𝓕^N_t`
explicitly (sets `{T ∈ B}` with either `(t, ∞] ⊆ B` or `(t, ∞] ∩ B = ∅`, JS Lemma II.3.24) and
verify `E[1_{T > s}(N_t − N_s − (α(t ∧ T) − α(s)))] = 0` by Tonelli's theorem. Target 3: sum the
individual one-point martingales `1_{Z_i ≤ t} − ∫_0^{t ∧ Z_i} g(s) / G([s, ∞)) ds` in the joint
independent filtration, project down to `𝓕^{Y^n}`, and rescale `Y^n` to `V^n` using `|ΔV^n| = n^{−1/2} ≤ 1`
so `h(ΔV^n) = ΔV^n`.

*Needs:* §1.2, §3.1, §3.2; GeneralTheoryOfProcesses §1.3, §4.6, §4.8; Tau Ceti
`MeasureTheory.Filtration.natural`, `MeasureTheory.Filtration.nullAugment`, `TauCeti.nnvolume`.

**Checks.**

- Deterministic clock `σ_t = ⌊t⌋` and i.i.d. Rademacher `U_k = ±1` (`h = standardTruncation 1`):
  `B = 0`, `C = 0`, `ν(dt, dx) = ∑_{k ≥ 1} δ_k(dt) ⊗ (½ δ_1 + ½ δ_{−1})(dx)`.
- One-point process with `T ~ Exp(1)`: `F([s, ∞]) = e^{−s}`, `α(t) = t`, so `A_t = t ∧ T`.
- One-point process with `T ~ Unif(0, 1]`: `α(t) = −log(1 − t)` for `t < 1` and `A_t = −log(1 − t ∧ T)`.

## Layer 5: PII, extended Poisson, Gaussian, and conditional PII

This layer develops Jacod–Shiryaev §§II.4–II.6 (pp. 101–127): Watanabe's characterizations of
extended Poisson random measures and point processes, PII-semimartingales and the inhomogeneous
Lévy–Khintchine formula, stationary PIIS and the 1D bridge to `TauCeti.IsLevyProcess`, Gaussian
martingales with and without fixed discontinuities, law uniqueness from deterministic
characteristics, general non-semimartingale PIIs, and `ℋ`-conditional PIIs.

### 5.1 Watanabe's characterization of extended Poisson random measures and processes

Proposition II.1.21 showed that an extended Poisson random measure has deterministic compensator
`m`. Watanabe's theorems establish the converse for both random measures and point processes with
arbitrary (possibly discontinuous) deterministic intensities in general filtrations (Jacod–Shiryaev
Theorems II.4.5 and II.4.8, pp. 103–106), contrasting with
[PointProcessLikelihood](../PointProcessLikelihood/README.md) §4.4 (which proves canonical-space
law uniqueness for unit-rate internal intensity `1` on `TemporalPointMeasure E`).

**Targets.**

1. *Point processes and extended Poisson processes.* Define `IsPointProcess` and
   `IsExtendedPoissonProcess` (including `integrable : ∀ t, Integrable (N t) P` alongside
   `mean_eq : ∀ t, ∫ ω, N t ω ∂P = A t`).
2. **Watanabe's theorem for extended Poisson random measures** (JS Theorem II.4.8, p. 104). An
   integer-valued random measure `μ` on `ℝ≥0 × E` is extended Poisson with σ-finite deterministic
   intensity `m` iff `fun _ ↦ m` is the compensator of `μ`; moreover, if `m({t} × E) = 0` for
   all `t`, then `μ` is a Poisson random measure (`TauCeti.Probability.IsPoissonRandomMeasure`)
   of intensity `m` (`watanabe_randomMeasure`).
3. **Watanabe's theorem for point processes** (JS Theorem II.4.5, p. 103). A point process `N` is
   an extended Poisson process with deterministic intensity `A` iff `N − A` is a local martingale;
   when `A t = α t`, `N` is a homogeneous filtered Poisson process
   (`TauCeti.Probability.IsFilteredPoissonProcess 𝓕 α N P`, `watanabe_pointProcess`).

*Route.* Target 2: `(⇒)` is §1.3 (Proposition II.1.21). `(⇐)`: fix `s ≥ 0`, `B ∈ 𝓕_s` with
`P(B) > 0`, disjoint measurable `A_1, …, A_k ⊆ (s, ∞) × E` with `m(A_j) < ∞`, and `u ∈ ℝ^k`. Set
`W(r, x) = ∑_j u_j 1_{A_j}(r, x)` and `Y_t = exp(i (W * μ)_t)`. By Itô's formula for finite
variation processes, `Y_t = 1 + ∫_0^t Y_{r−} (e^{i W} − 1) * dμ` and compensating via `ν = m`
gives a martingale `M` with `Y_t = 1 + M_t + ∫_0^t Y_{r−} (e^{i W} − 1) dm`. Multiplying by `1_B`,
taking expectations, and setting `f(t) = E[1_B Y_t] / P(B)` yields the deterministic linear
Stieltjes equation `f(t) = 1 + ∫_s^t f(r−) da(r)` with `a(t) = ∫_{(s, t] × E} (e^{i W} − 1) dm`,
whose unique solution (§4.1) is `f(t) = ℰ(a)_t`, independent of `B`. This yields both
independence from `𝓕_s` and the joint Poisson characteristic function when `m({t} × E) = 0`.
Target 3 is the `E = {1}` special case of Target 2 applied to `jumpMeasure N`.

*Needs:* §1.2, §1.3, §4.1; GeneralTheoryOfProcesses §4.2, §4.6; SemimartingaleIntegration §9.1;
Tau Ceti `TauCeti.Probability.IsPoissonRandomMeasure`,
`TauCeti.Probability.IsFilteredPoissonProcess`; Mathlib `MeasureTheory.Measure.ext_of_charFun`.

**Checks.**

- Standard Poisson process of rate `α`: `A_t = α t` is continuous deterministic, recovering
  `IsFilteredPoissonProcess 𝓕 α N P`.
- Fixed jump at `t = 1` with Bernoulli(`p`) size (`0 < p < 1`): `A_t = p 1_{t ≥ 1}` has
  `ΔA_1 = p ≤ 1`, `N` is an extended Poisson process, and `N_1 ~ Bernoulli(p)` (not Poisson,
  confirming why `m({t} × E) = 0` is required for `IsPoissonRandomMeasure`).

### 5.2 PII-semimartingales, inhomogeneous Lévy–Khintchine formula, and law uniqueness

This section proves the central characterization of semimartingales with independent increments
(Jacod–Shiryaev §§II.4c–II.4d, Theorems II.4.4, II.4.14, II.4.15, II.4.25, II.4.36, Corollary
II.4.19, Proposition II.4.26, pp. 102–113) and bridges 1D stationary PIIs to `TauCeti.IsLevyProcess`.

**Targets.**

1. *Filtered PII and PIIS.* Define `IsFilteredPII`, `IsFilteredPIIS`, and the inhomogeneous
   Lévy–Khintchine formula `piiCharFunFormula` (JS eq. II.4.16, p. 107, keeping `1_{J^c}(r)`
   inside `exp` and `e^{−i⟪u, ΔB_r⟫}` inside `∏'_{s < r ≤ t, r ∈ J}`).
2. **Semimartingale criterion and characterization of PII-semimartingales** (JS Theorems II.4.14
   and II.4.15, pp. 106–110). A filtered PII `X` is a semimartingale iff
   `t ↦ E[e^{i⟪u, X_t⟫}]` has locally bounded variation on `ℝ≥0` for every `u ∈ ℝ^d`
   (`IsFilteredPII.isSemimartingale_iff`). A semimartingale `X` with `X 0 = 0` a.s. is a filtered
   PII iff its characteristics admit a deterministic admissible version `(B, C, ν)`, in which
   case `E[e^{i⟪u, X_t − X_s⟫}] = piiCharFunFormula h B C ν u s t` for all `s ≤ t`, `u`
   (`isFilteredPII_iff_exists_deterministic_characteristics`).
3. **Stationary PIIS and 1D Lévy bridge** (JS Corollary II.4.19, p. 107). A càdlàg adapted `X`
   with `X 0 = 0` a.s. is a filtered PIIS iff it is a semimartingale with deterministic linear
   characteristics `(t • b, t • c, nnvolume.prod F)`, yielding the stationary Lévy–Khintchine
   formula `E[e^{i⟪u, X_t⟫}] = exp(t · ψ(u))` (`isFilteredPIIS_iff_linear_characteristics`). At
   `d = 1` with `standardTruncation 1`, the scalar coordinate is a `TauCeti.IsLevyProcess` whose
   time-`1` law has `TauCeti.HasLevyTriplet` `(b 0, c 0 0, F.map (· 0))`
   (`isFilteredPIIS_bridge_isLevyProcess`).
4. **Gaussian martingales** (JS Theorems II.4.4 and II.4.36, pp. 102, 112–113). A continuous
   adapted process `X` with `X 0 = 0` a.s. is a continuous filtered Gaussian PII-martingale iff
   `X ∈ ℳ_loc` with deterministic continuous `⟨X^i, X^j⟩ = C^{ij}`
   (`continuous_gaussianMartingale_iff`). Every càdlàg `d`-dimensional Gaussian martingale `X`
   (`IsGaussianProcess X P ∧ Martingale X 𝓕 P`) with covariance function `c(t)` is a PII on its
   completed right-continuous natural filtration `𝒢` with characteristics (4.37), and its paths
   are continuous outside `J = {t > 0 | Δc(t) ≠ 0}` (`gaussianMartingale_structure`).
5. **Law uniqueness and jump-sum Laplace transform** (JS Theorem II.4.25, Proposition II.4.26,
   pp. 110–111). On an ambient measurable space `(Ω, mΩ)` with `ℋ ≤ mΩ`, if `P` and `Q` agree on
   `ℋ`, satisfy `X 0 = 0` a.s., and give `X` the same deterministic characteristics on the
   completed canonical bases `(𝒢.nullAugment P, P.completion)` and `(𝒢.nullAugment Q, Q.completion)`,
   then `P = Q` on `⨆ t, 𝒢 t` (`piiSemimartingale_law_unique`). For `g ∈ 𝒞_0^+(ℝ^d)`, `g * μ^X` is
   a filtered PII with explicit Laplace transform (`IsFilteredPII.laplace_jumpSum`).

*Route.* Target 2: `(⇐)` of II.4.15: when `(B, C, ν)` is deterministic, `A(u)` is deterministic;
using Theorem II.2.42 (§4.2) on `M(u) = e^{i⟪u, X⟫} − e^{i⟪u, X_0⟫} − e^{i⟪u, X₋⟫} ● A(u)`,
multiplying `e^{i⟪u, X_t − X_s⟫}` by `1_F` (`F ∈ 𝓕_s`), and taking expectations yields the
deterministic integral equation `f(t) = 1 + ∫_s^t f(r−) d(A(u) − A(u)^s)_r`, solved by
`ℰ(A(u) − A(u)^s)_t = piiCharFunFormula h B C ν u s t` (§4.1), establishing independence from
`𝓕_s` and formula (4.16). `(⇒)` of II.4.14 and II.4.15: let `g(u)_t = E[e^{i⟪u, X_t⟫}]` and
`S(u) = inf {t | g(u)_t = 0}`; `t ↦ |g(u)_t|` is nonincreasing with `g(u)_{S(u)−} ≠ 0`, so
`Z(u)_t = e^{i⟪u, X_t⟫} / g(u)_t` on `t < S(u)` stopped at `S(u)−` is a bounded martingale; when
`g(u)` has locally finite variation, `e^{i⟪u, X⟫}` is a complex semimartingale on `[0, S(u))`,
and iterating across the finitely many jumps where `|g(u)_t / g(u)_{t−}| < 1/2` proves `X` is a
semimartingale whose cumulant `A(u)` is deterministic (`dA(u) = dg(u) / g(u)₋` on `[0, S(u))`),
so Lemma II.2.44 (§4.2) yields deterministic `(B, C, ν)`. Target 3: for a PIIS, `g(u)_{s+t} = g(u)_s g(u)_t`
gives `g(u)_t = e^{t ψ(u)}` of finite variation, so II.4.14–II.4.15 and Lemma II.2.44 yield linear
characteristics; at `d = 1`, `standardTruncation 1` matches `TauCeti.levyIntegrand`. Target 4:
Theorem II.4.4 is Theorem II.4.15 with `B = 0, ν = 0`. For Theorem II.4.36, martingale
orthogonality plus joint Gaussianity make `X_t − X_s` independent of `𝒢_s`, and matching
`exp(−½ uᵀ(c(t) − c(s))u)` with (4.16) via Lemma II.2.44 gives (4.37). Target 5: Theorem II.4.15
forces all finite-dimensional joint characteristic functions with `1_F` (`F ∈ ℋ`) to match under
`P` and `Q`; Proposition II.4.26 applies Itô's formula to `exp(−g * μ^X)` and solves the
deterministic Doléans-Dade equation.

*Needs:* §1.3, §3.1, §4.1, §4.2; LevyProcesses §1.2; LevyItoDecomposition §4.1; Tau Ceti
`TauCeti.IsLevyProcess`, `TauCeti.HasLevyTriplet`, `TauCeti.LevyTriplet`,
`ProbabilityTheory.IsGaussianProcess`, `MeasureTheory.Filtration.natural`,
`MeasureTheory.Filtration.nullAugment`; Mathlib `MeasureTheory.Measure.ext_of_charFun`, `tprod`.

**Checks.**

- Negative control for larger filtration in Gaussian martingales (JS p. 112): let `ξ ~ N(0, 1)`,
  let `m > 0` be the median of `|ξ|`, set `X_t = ξ · 1_{t ≥ 1}`, and define
  `𝓕_t = σ(1_{|ξ| > m}) ∨ σ(X_r : r ≤ t)` (completed). Then `X` is a Gaussian process and an
  `𝓕`-martingale (by symmetry of `ξ` given `{|ξ| > m}`), but `X_1 − X_0 = ξ` is not independent
  of `𝓕_0` (`Var(ξ | |ξ| > m) > m² > Var(ξ | |ξ| ≤ m)`), so `X` is not an `𝓕`-PII; Theorem
  II.4.36 therefore passes to the natural filtration `𝒢`.
- Negative control for finite variation of `g(u)` in Theorem II.4.14: a deterministic continuous
  function `X_t` of unbounded variation (e.g. `t sin(1/t)`) is a PII with `g(u)_t = e^{iu X_t}`
  of unbounded variation, and is not a semimartingale.
- Fixed jump in formula (4.16): `X_t = ξ 1_{t ≥ 1}` with `P(ξ = ±1) = 1/2` (`h = standardTruncation 1`)
  has `B = 0`, `C = 0`, `ν = δ_1 ⊗ (½ δ_1 + ½ δ_{−1})`, `J = {1}`, and (4.16) yields
  `E[e^{iu X_1}] = 1 + ½(e^{iu} − 1) + ½(e^{−iu} − 1) = cos u`, whereas omitting `1_{J^c}` would
  wrongly give `exp(cos u − 1)`.

### 5.3 General (non-semimartingale) PIIs and generalized characteristics

Every PII differs from a PII-semimartingale by a deterministic càdlàg drift `A` (possibly of
unbounded variation). This section builds generalized deterministic characteristics `(B, C, ν)`
where `B` is merely càdlàg, the generalized modified second characteristic `C̃(h)` (well defined
even when `|h|² * ν_t = ∞`), canonical path-space existence and uniqueness on `TauCeti.Cadlag`,
and the martingale characterization of all PIIs (Jacod–Shiryaev §II.5, Theorems II.5.1, II.5.2,
II.5.10, Corollary II.5.11, pp. 114–124).

**Targets.**

1. *Generalized PII characteristics and modified second characteristic* (JS II.5.3–II.5.7,
   pp. 114–115). Define `IsGeneralizedPIICharacteristics` (with conditions 5.5(i–v) in `ℝ≥0∞`)
   and `generalizedModifiedSecondChar`
   (`C̃^{ij}_t = C^{ij}_t + ∫_{[0, t] × ℝ^d} (h^i(x) − ΔB^i_s)(h^j(x) − ΔB^j_s) ν(ds, dx) + ∑_{s ≤ t} (1 − ν({s} × ℝ^d)) ΔB^i_s ΔB^j_s`,
   JS eq. II.5.7).
2. **Decomposition into PII-semimartingale plus deterministic càdlàg function** (JS Theorem
   II.5.1, p. 114): a càdlàg adapted `X` with `X 0 = 0` a.s. is a filtered PII iff `X = Y + A`
   for a filtered PII-semimartingale `Y` and a deterministic càdlàg `A` with `A 0 = 0`
   (`isFilteredPII_iff_exists_piiSemimartingale_add_deterministic`).
3. **Generalized characteristics and canonical path-space law** (JS Theorem II.5.2, pp. 114–115).
   Every filtered PII admits a unique generalized triplet `(B, C, ν)` satisfying formula (4.16);
   conversely, every generalized triplet `(B, C, ν)` determines a unique probability law `Q` on
   `TauCeti.Cadlag (EuclideanSpace ℝ (Fin d))` (with the coordinate σ-algebra, equal to the
   Skorokhod Borel σ-algebra by SkorokhodSpace §1.4) under which the coordinate process is a PII
   satisfying (4.16) (`generalPII_characteristics_and_canonical_law`).
4. **Martingale characterization and semimartingale criterion** (JS Theorem II.5.10, Corollary
   II.5.11, pp. 115–116). For a generalized triplet `(B, C, ν)`, `X` is a filtered PII with
   characteristics `(B, C, ν)` iff `M(h) = X(h) − B`, `M(h)^i M(h)^j − C̃^{ij}`, and
   `g * μ^X − g * ν` (`g ∈ 𝒞_0^+`) are local martingales; such a PII is a semimartingale iff `B`
   has locally bounded variation (`isFilteredPII_iff_martingales`).

*Route.* Target 2 & Target 3(a): for a filtered PII `X`, pick `ε > 0` with `h(x) = x` on
`‖x‖ ≤ 2ε`. Removing the finitely many large-jump times on `[0, t]` where `P(‖ΔX_s‖ > ε) > 1/2`
and subtracting the deterministic càdlàg medians/truncated expectations `A_t` of `X(h)` leaves a
centered process `Y = X − A` whose characteristic function `t ↦ E[e^{i⟪u, Y_t⟫}]` has locally
bounded variation (JS Lemmas II.5.17–II.5.20), so `Y` is a PII-semimartingale by §5.2; shifting
its characteristics by `A` (via Proposition II.2.32, §3.3) yields `(B, C, ν)` satisfying
(5.3)–(5.5) and (4.16). Target 3(b): given `(B, C, ν)` satisfying (5.3)–(5.5), construct a
PII-semimartingale `Y` with finite-variation characteristics `(B', C, ν')` shifted by `−ΔB` on
canonical path space (Kolmogorov extension from the multiplicative transition family (4.16) and
càdlàg regularization of supermartingales, using SkorokhodSpace §1.4 for measurability on
`Cadlag`), and set `X = Y + B`. Target 4: `(⇒)` reduces to §3.2 applied to the semimartingale
`Y = X − B` (whose `C̃` equals eq. 5.7); `(⇐)` applies Theorem II.2.21 (§3.2) to `X − B` (with
deterministic characteristics `(B', C, ν')`), making `X − B` a PII-semimartingale by §5.2, hence
`X = (X − B) + B` is a PII. Corollary II.5.11 follows because `X − B` is a semimartingale, so `X`
is a semimartingale iff `B` is one iff `B` has locally bounded variation.

*Needs:* §3.1, §3.2, §3.3, §4.2, §5.2; SkorokhodSpace §1.4; Tau Ceti `TauCeti.Cadlag`.

**Checks.**

- Non-semimartingale PII with `|h|² * ν_t = ∞` and `∑ |ΔB_s|² = ∞`: let `X_t` be the deterministic
  càdlàg step function with jumps `ΔX_{1 − 1/k} = (−1)^k k^{−1/2}` (`k ≥ 2`) and constant for
  `t ≥ 1` (`h = standardTruncation 1`). Then `B = X` has unbounded variation (`∑ k^{−1/2} = ∞`),
  `C = 0`, `ν = ∑_{k ≥ 2} δ_{(1 − 1/k, (−1)^k k^{−1/2})}`, `|h|² * ν_1 = ∑_{k ≥ 2} k^{−1} = ∞`, and
  `∑ (ΔB_s)² = ∞`, so eq. (2.18) is `∞ − ∞`, while eq. (5.7) (`generalizedModifiedSecondChar`)
  gives `C̃_t = 0 + 0 + 0 = 0 < ∞` directly because `a_s = 1` and `h(x) − ΔB_s = 0` on `supp ν`.
- When `B` has locally bounded variation and `(‖x‖² ∧ 1) * ν_t < ∞`, eq. (5.7) reduces algebraically
  to eq. (2.18) via `ΔB_s = ∫ h(x) ν({s} × dx)`.

### 5.4 Conditionally independent increments (`ℋ`-PII)

Processes with increments conditionally independent of the past given an initial σ-algebra
`ℋ ≤ 𝓕_0` arise as weak limits of semimartingales under stable convergence (mixed Gaussian,
Cox, and mixed PII limits). Under regular conditional probabilities (Hypothesis II.6.4), every
result of §5.2 lifts verbatim with "deterministic" replaced by "`ℋ`-measurable" (Jacod–Shiryaev
§II.6, Theorems II.6.5, II.6.6, II.6.11, pp. 124–129).

**Targets.**

1. *`ℋ`-PII and regular conditional probability basis* (JS Definitions II.6.2, Hypothesis II.6.4,
   pp. 124–125). Define `IsConditionallyIndependentIncrements` and `HasRegularCondProbBasis`.
2. **Semimartingale criterion for an `ℋ`-PII** (JS Theorem II.6.5, p. 125). Under Hypothesis
   II.6.4, an `ℋ`-PII `X` is a semimartingale iff for every `u ∈ ℝ^d` there exists an
   `ℋ`-measurable finite-variation version of `t ↦ E[e^{i⟪u, X_t⟫} | ℋ]`
   (`IsConditionallyIndependentIncrements.isSemimartingale_iff`).
3. **Characterization of `ℋ`-PII-semimartingales** (JS Theorem II.6.6, p. 125). Under Hypothesis
   II.6.4, a semimartingale `X` with `X 0 = 0` a.s. is an `ℋ`-PII iff it admits an `ℋ`-measurable
   admissible version `(B, C, ν)` of its characteristics, in which case
   `E[e^{i⟪u, X_t − X_s⟫} | ℋ] = piiCharFunFormula h (B · ω) (C · ω) (ν ω) u s t` a.s.
   (`isConditionallyIndependentIncrements_iff_measurable_characteristics`).
4. **Uniqueness of the `ℋ`-conditional law** (JS Theorem II.6.11, p. 126). On an ambient
   measurable space `(Ω, mΩ)` with `ℋ ≤ mΩ`, if `P` and `Q` agree on `ℋ`, satisfy `X 0 = 0` a.s.,
   and give `X` the same `ℋ`-measurable characteristics on the completed canonical bases
   `(𝒢.nullAugment P, P.completion)` and `(𝒢.nullAugment Q, Q.completion)`, then `P = Q` on
   `⨆ t, 𝒢 t` (`conditionalPIISemimartingale_law_unique`).

*Route.* Using the regular conditional probability kernel `R(ω, dω')` of `HasRegularCondProbBasis`
and the countably generated filtration decomposition `𝓕_t = ⋂_{s > t} (ℋ ⊔ 𝒢_s)`, prove that for
`P`-a.e. `ω`, `X` is a semimartingale (resp. PII, resp. has characteristics `(B(ω), C(ω), ν(ω))`)
under the disintegrated probability measure `R(ω, ·)` on the filtration `𝒢`, and conversely
(Jacod–Shiryaev Lemma II.6.13–II.6.15, pp. 127–128). Applying Theorems II.4.14 and II.4.15 (§5.2)
fiberwise under `R(ω, ·)` and selecting `ℋ`-measurable versions yields Theorems II.6.5 and II.6.6.
For Theorem II.6.11, note that the canonical path space `Cadlag (EuclideanSpace ℝ (Fin d))` is
standard Borel (SkorokhodSpace §1.4), verifying Hypothesis II.6.4 automatically (JS Lemma II.6.10,
p. 126), so Theorem II.6.6 determines all joint expectations `E[1_F exp(i ∑ u_j · (X_{t_j} − X_{t_{j−1}}))]`
(`F ∈ ℋ`) identically under `P` and `Q`, forcing `P = Q` on `⨆ t, 𝒢 t`.

*Needs:* §3.1, §4.2, §5.2; SkorokhodSpace §1.4; Mathlib `ProbabilityTheory.Kernel`,
`MeasureTheory.condExp`; Tau Ceti `MeasureTheory.Filtration.natural`,
`MeasureTheory.Filtration.nullAugment`.

**Checks.**

- Cox process (JS Example II.6.12, p. 126): a point process `N` with continuous `ℋ`-measurable
  compensator `A_t = ∫_0^t Λ_s ds` (`ℋ = σ(Λ) ≤ 𝓕_0`) is a quasi-left-continuous `ℋ`-PII whose
  `ℋ`-conditional law is inhomogeneous Poisson of intensity `A`.
- Mixed Gaussian martingale `X_t = σ W_t` with `σ` positive `ℋ`-measurable and `W` a Brownian
  motion independent of `ℋ`: `X` is an `ℋ`-PII with `ℋ`-measurable characteristics `(0, σ² t, 0)`.

## Layer 6: Stochastic logarithm, multiplicative decomposition, and exponential compensators

This layer develops Jacod–Shiryaev §II.8 (pp. 134–141): the stochastic logarithm `ℒog` and its
inverse relation with `ℰ`, Yor's product formulas, the characteristic transformation of
`X ↦ ℒog(e^X)`, the multiplicative decomposition of strictly positive special semimartingales,
and exponentially special semimartingales with their exponential compensators.

### 6.1 The stochastic logarithm and Yor's formulas

The stochastic logarithm `ℒog(Y) = Y₋⁻¹ ● Y` provides the exact inverse to `ℰ` on semimartingales
that never touch `0` together with their left limits, and Yor's formulas express products of
stochastic exponentials and logarithms through covariations (Jacod–Shiryaev §II.8a, Theorem II.8.3,
Corollary II.8.7, eqs. II.8.19–II.8.20, pp. 134–138).

**Targets.**

1. *Stochastic logarithm.* Define `stochasticLogReal` (`Y₋⁻¹ ● Y`) and `stochasticLogComplex`.
2. **Inverse relationship between `ℰ` and `ℒog`** (JS Theorem II.8.3, Corollary II.8.7,
   pp. 135–136). For any real (resp. complex) semimartingale `Y` with `Y_t ≠ 0` and `Y_{t−} ≠ 0`
   everywhere, `X = ℒog(Y)` is the unique semimartingale with `X 0 = 0` satisfying
   `Y = Y_0 · ℰ(X)`, satisfies `ΔX = ΔY / Y₋ ≠ −1`, and is a local martingale iff `Y` is;
   conversely, for any real (resp. complex) semimartingale `X` with `ΔX ≠ −1` everywhere,
   `ℒog(ℰ(X)) ≡ X − X_0` (`stochasticLogReal_doleansDadeExpReal_inv`,
   `stochasticLogComplex_doleansDadeExpComplex_inv`).
3. **Yor's formulas** (JS eqs. II.8.19–II.8.20, pp. 137–138). For real (resp. complex)
   semimartingales `X, X'` vanishing at `0`, `ℰ(X) · ℰ(X') ≡ ℰ(X + X' + [X, X'])`; for
   non-vanishing `Y, Y'`, `ℒog(Y · Y') ≡ ℒog(Y) + ℒog(Y') + [ℒog(Y), ℒog(Y')]`
   (`yor_formulas`, `yor_formulas_complex`).

*Route.* Target 2: since `Y` and `Y₋` never vanish on compact intervals `[0, t]`, `inf_{s ≤ t} |Y_{s−}| > 0`,
so `Y₋⁻¹` is locally bounded predictable and `X = Y₋⁻¹ ● Y` is a well-defined semimartingale
(SemimartingaleIntegration §4.7) with `ΔX = ΔY / Y₋ ≠ −1` (as `Y = Y₋ + ΔY ≠ 0`). By
associativity (SemimartingaleIntegration §5.4), `1 + (Y / Y_0)₋ ● X = 1 + Y_0⁻¹ ● (Y − Y_0) = Y / Y_0`,
so `Y = Y_0 · ℰ(X)` by uniqueness of the Doléans-Dade equation (§4.1). Local-martingale
equivalence follows from `X = Y₋⁻¹ ● Y` and `Y = Y_0 + Y₋ ● X` with locally bounded integrands.
Conversely, for `Y = ℰ(X)` with `ΔX ≠ −1`, `Y` and `Y₋` never vanish (§4.1) and
`ℒog(Y) = Y₋⁻¹ ● (Y₋ ● (X − X_0)) = X − X_0`. Target 3: apply integration by parts
`ℰ(X) ℰ(X') = 1 + ℰ(X)₋ ● ℰ(X') + ℰ(X')₋ ● ℰ(X) + [ℰ(X), ℰ(X')]`, substitute `dℰ(X) = ℰ(X)₋ dX`
and `[ℰ(X), ℰ(X')] = (ℰ(X)₋ ℰ(X')₋) ● [X, X']` (SemimartingaleIntegration §8.5), and invoke
uniqueness of `ℰ` (§4.1); invert via `ℒog` for eq. (8.20).

*Needs:* §4.1; SemimartingaleIntegration §4.7, §5.4, §8.2, §8.5.

**Checks.**

- Negative control for `Y₋ ≠ 0`: `Y_t = 1_{t < 1}` is a semimartingale vanishing from `t = 1`
  onward (`Y_1 = 0`, `Y_{1−} = 1`, `Y_{2−} = 0`); `ℒog(Y)` does not exist past `t = 1`.
- Brownian case `X = W`, `X' = W'`: `[W, W']_t = ρ t`, so Yor's formula recovers
  `exp(W_t − t/2) exp(W'_t − t/2) = exp(W_t + W'_t − t) = ℰ(W + W' + ρ t)_t`.

### 6.2 Characteristics of `ℒog(e^X)` and multiplicative decomposition

This section translates between the ordinary exponential `e^X` and the stochastic exponential
`ℰ(X̃)` at the level of characteristics, and proves the multiplicative decomposition of strictly
positive special semimartingales (Jacod–Shiryaev Theorem II.8.10, Corollary II.8.16, Theorem
II.8.21, pp. 136–140).

**Targets.**

1. **Characteristics of `ℒog(e^X)`** (JS Theorem II.8.10, Corollary II.8.16, pp. 136–137). For a
   real semimartingale `X` with `X 0 = 0` and characteristics `(B, C, ν)` relative to `h`,
   `X̃ = ℒog(e^X)` satisfies `e^X = ℰ(X̃)`, `ΔX̃ = e^{ΔX} − 1 > −1`, and has characteristics
   relative to `h'` given by `B̃ = B + ½ C + (h'(e^x − 1) − h(x)) * ν`, `C̃ = C`, and
   `ν̃ = (x ↦ e^x − 1)_* ν` (`characteristics_stochasticLog_exp`). In particular, `X` is a PIIS
   iff `X̃` is a PIIS with `ΔX̃ > −1` (Corollary II.8.16).
2. **Multiplicative decomposition of positive special semimartingales** (JS Theorem II.8.21,
   pp. 138–140). Define `IsMultiplicativeDecomposition` (`X ≡ L · D` with `L` a strictly positive
   càdlàg adapted local martingale, `D` a strictly positive predictable finite-variation process,
   and `L 0 = D 0 = 1`). Prove that a strictly positive semimartingale `X` (`X 0 = 1`, `X > 0`,
   `X₋ > 0`) admits a multiplicative decomposition iff `X` is a special semimartingale, in which
   case `(L, D)` is unique up to indistinguishability and in terms of any canonical additive
   decomposition `X = 1 + M + A` satisfies `X₋ + ΔA > 0` a.s., `L ≡ ℰ((X₋ + ΔA)⁻¹ ● M)`, and
   `D ≡ (ℰ(−(X₋ + ΔA)⁻¹ ● A))⁻¹` (`multiplicative_decomposition_iff`).

*Route.* Target 1: `Y = e^X` is strictly positive with `Y_0 = 1`, so `X̃ = ℒog(e^X)` satisfies
`e^X = ℰ(X̃)` and `ΔX̃ = e^{ΔX} − 1` (§6.1). By Itô's formula for `e^X`,
`X̃ = X + ½ ⟨Xᶜ, Xᶜ⟩ + (e^x − 1 − x) * μ^X`, giving `X̃ᶜ = Xᶜ` (`C̃ = C`) and
`μ^{X̃} = (x ↦ e^x − 1)_* μ^X`, which passes to compensators `ν̃ = (x ↦ e^x − 1)_* ν`. Comparing the
canonical representations (§3.3) of `X` and `X̃` leaves the predictable finite-variation local
martingale `B̃ − B − ½ C − (h'(e^x − 1) − h(x)) * ν = 0` (GeneralTheoryOfProcesses §4.6), since
`h'(e^x − 1) − h(x) = O(x²)` near `0` and is bounded. Target 2: `(⇒)` if `X = L D`, integration by
parts gives `X = 1 + D ● L + L₋ ● D`, where `D ● L ∈ ℳ_loc` and `L₋ ● D` is predictable of finite
variation, so `X` is special; uniqueness of the canonical additive decomposition forces
`L₋ ● D = L'₋ ● D'`, hence `D₋⁻¹ ● D = D'₋⁻¹ ● D'`, so `D = D'` by §6.1. `(⇐)` if `X = 1 + M + A`
is the canonical decomposition, at every predictable time `T`, `X_{T−} + ΔA_T = E[X_T | 𝓕_{T-}] > 0`
a.s., and `X₋ + ΔA` is predictable and bounded away from `0` locally (JS p. 139). Putting
`H = (X₋ + ΔA)⁻¹`, define `L = ℰ(H ● M)` and `D = (ℰ(−H ● A))⁻¹`. Then `1 + Δ(H ● M) = X / (X₋ + ΔA) > 0`
and `1 − Δ(H ● A) = X₋ / (X₋ + ΔA) > 0`, so `L > 0`, `D > 0`, and Yor's formula (§6.1) verifies
`L = X · D⁻¹`, i.e., `X = L D`.

*Needs:* §1.2, §3.1, §3.3, §4.1, §6.1; GeneralTheoryOfProcesses §4.6, §4.8;
SemimartingaleIntegration §3.2, §8.5, §9.1.

**Checks.**

- Geometric Brownian motion `Y_t = exp(σ W_t + μ t)` (`X_t = σ W_t + μ t`):
  `X̃_t = σ W_t + (μ + ½ σ²) t`, `L_t = exp(σ W_t − ½ σ² t)`, `D_t = exp((μ + ½ σ²) t)`.
- Negative control for speciality: let `X_t = 1 + ∑_{k = 1}^{N_t} ξ_k` where `N` is a rate-`1`
  Poisson process and `(ξ_k)` are i.i.d. Pareto(`1`) random variables (`P(ξ_k > u) = (1 + u)^{−1}`
  for `u ≥ 0`, so `E[ξ_k] = ∞`). Then `X_0 = 1`, `X ≥ 1`, `X₋ ≥ 1`, and
  `(|x|² ∧ |x|) * ν_t = t · E[ξ_1] = ∞`, so `X` fails `IsSpecialSemimartingale` (§3.3) and admits
  no multiplicative decomposition.

### 6.3 Exponentially special semimartingales and exponential compensators

A real semimartingale `X` is exponentially special when `exp(X − X_0)` is special, enabling
exponential tilting (Esscher transforms) and Laplace-cumulant compensators. This section
characterizes exponential speciality through `ν` and proves existence, uniqueness, and the
explicit characteristic formula for the exponential compensator (Jacod–Shiryaev §II.8b,
Definitions II.8.25, II.8.28, Propositions II.8.26, II.8.29, pp. 140–141).

**Targets.**

1. *Exponentially special semimartingales and exponential compensators.* Define
   `IsExponentiallySpecial` (JS Definition II.8.25) and `IsExponentialCompensator` (JS Definition
   II.8.28: predictable finite-variation `V` with `V 0 = 0` and `exp(X − X_0 − V) ∈ ℳ_loc`).
2. **Characteristic criteria for exponential speciality** (JS Proposition II.8.26, p. 140). For a
   real semimartingale `X` with characteristics `(B, C, ν)` relative to `h`, the following are
   equivalent (`isExponentiallySpecial_tfae`):
   - `IsExponentiallySpecial X 𝓕 P`;
   - `|e^x − 1 − h(x)| * ν ∈ 𝒜_loc⁺` (in `ℝ≥0∞`);
   - `e^x 1_{x > 1} * ν ∈ 𝒜_loc⁺` (in `ℝ≥0∞`).
3. **Existence, uniqueness, and characteristic formula for the exponential compensator** (JS
   Proposition II.8.29, p. 141). A real semimartingale `X` admits an exponential compensator `V`
   iff `X` is exponentially special, and `V` is unique up to indistinguishability
   (`exists_isExponentialCompensator_iff`). In that case, `K = B + ½ C + (e^x − 1 − h(x)) * ν`
   satisfies `ΔK > −1` and `e^V ≡ ℰ(K)` (`exponentialCompensator_exp_eq_doleansDadeExp`).

*Route.* Target 2: set `Y = exp(X − X_0)` and `X̃ = ℒog(Y)`. Since `X̃ = Y₋⁻¹ ● Y` and
`Y = 1 + Y₋ ● X̃` with locally bounded positive integrands, `Y` is special iff `X̃` is special. By
Proposition II.2.29a (§3.3) and Theorem II.8.10 (§6.2), `X̃` is special iff
`(|y|² ∧ |y|) * ν^{X̃} ∈ 𝒜_loc⁺` iff `(|e^x − 1|² ∧ |e^x − 1|) * ν ∈ 𝒜_loc⁺` iff
`e^x 1_{x > 1} * ν ∈ 𝒜_loc⁺` iff `|e^x − 1 − h(x)| * ν ∈ 𝒜_loc⁺` (using the two-sided comparison
bounds of JS p. 140 together with `(x² ∧ 1) * ν ∈ 𝒜_loc⁺`). Target 3: by Theorem II.8.21 (§6.2),
`Y = exp(X − X_0)` is special iff `Y = L D` uniquely with `L > 0` a local martingale and `D > 0`
predictable of finite variation; setting `V = log D` gives `exp(X − X_0 − V) = L ∈ ℳ_loc` and
conversely `D = e^V`. Comparing the canonical additive drift `K` of `X̃ = ℒog(Y)` (from §3.3 and
§6.2: `K = B + ½ C + (e^x − 1 − h(x)) * ν`) with `D = e^V` via `Y = L · D` yields `D = ℰ(K)` and
`ΔK > −1`.

*Needs:* §3.1, §3.3, §4.1, §6.1, §6.2; GeneralTheoryOfProcesses §4.2; SemimartingaleIntegration
§3.2.

**Checks.**

- Standard Poisson process `X_t = N_t` of rate `λ` (`h = standardTruncation 1`): `B_t = λ t`,
  `C = 0`, `ν = λ dt ⊗ δ_1`, `K_t = λ t + λ (e − 1 − 1) t = λ(e − 1) t` is continuous, so
  `V_t = K_t = λ(e − 1) t`, and `exp(N_t − λ(e − 1) t)` is a martingale.
- Deterministic unit jump `X_t = c 1_{t ≥ 1}`: `K_t = (e^c − 1) 1_{t ≥ 1}` has `ΔK_1 = e^c − 1 > −1`,
  `ℰ(K)_t = e^{c 1_{t ≥ 1}}`, and `V_t = c 1_{t ≥ 1} = log ℰ(K)_t`, showing `V ≠ K` in the
  presence of predictable jumps.
- Negative control: a compound Poisson process with heavy positive-tail jumps (`P(ΔX > u) ~ u^{−2}`)
  is special (`E|ΔX| < ∞`), but `E[e^{ΔX} 1_{ΔX > 1}] = ∞`, so it is not exponentially special and
  has no exponential compensator.

## Downstream consumers

- **Jacod–Shiryaev Chapter III** (martingale problems for semimartingales, Girsanov's theorem for
  general semimartingales with jumps, martingale representation, and progressive conditional
  continuous PIIs of §II.7 via the matrix-against-vector martingale integral `III.6`): consumes
  random-measure compensators and `W * (μ − ν)` (Layers 1–2), characteristics and the exponential
  / bounded-`C²` martingale characterizations (Layers 3–4), Doléans-Dade exponentials and
  stochastic logarithms (Layers 4 and 6), and exponential compensators (Layer 6).
- **Jacod–Shiryaev Chapters VI–IX** (functional limit theorems for triangular arrays, PIIs, and
  semimartingales, paired with [SkorokhodSpace](../SkorokhodSpace/README.md)): consumes the
  modified second characteristic `C̃(h)` (§3.2), time-changed discrete semimartingale
  characteristics (§4.3), empirical process characteristics (§4.3), general PII characteristics
  and martingale criteria (§§5.2–5.3), and `ℋ`-conditional PIIs for stable convergence to mixed
  limits (§5.4).
- **[StochasticDifferentialEquationsWithJumps](../StochasticDifferentialEquationsWithJumps/README.md)**
  and jump-SDE roadmaps with state-dependent or non-homogeneous random-measure noise:
  consumes general random-measure compensators and `W * (μ − ν)` (Layers 1–2).

## Scope and ownership

Owned here: purely discontinuous local martingales and the Chapter I jump characterization
(Theorem I.4.56); quasi-left-continuity; general optional and predictable random measures on
`ℝ≥0 × E` (permitting infinite activity), predictable compensators, and kernel disintegration;
integer-valued random measures, jump measures `μ^X`, and extended Poisson random measures;
slice projections, `G_loc(μ)`, compensated stochastic integrals `W * (μ − ν)`, and the `C(W)`,
`C̄(W)`, and `C'(W)` criteria; truncation functions, semimartingale characteristics `(B, C, ν)`,
good versions and differential characteristics, modified second characteristics `C̃(h)`,
local-martingale and exponential/bounded-`C²` characterizations, change of truncation, special and
locally square-integrable criteria, and canonical representation; real and complex Doléans-Dade
exponentials (Theorem I.4.61); time-changed discrete, one-point, and empirical process
characteristics; Watanabe's theorems; PII-semimartingales, `d`-dimensional PIIS, Gaussian
martingales, general non-semimartingale PIIs, and `ℋ`-conditional PIIs; stochastic logarithms,
Yor's formulas, characteristic transformation of `ℒog(e^X)`, multiplicative decompositions, and
exponential compensators.

Disjoint from neighboring roadmaps:

- [GeneralTheoryOfProcesses](../GeneralTheoryOfProcesses/README.md) owns σ-algebras, random times,
  section theorems, bounded optional/predictable projections, finite-variation compensators, and
  the local martingale decomposition; it does not treat random measures or characteristics.
- [SemimartingaleIntegration](../SemimartingaleIntegration/README.md) owns semimartingale
  integration, brackets, continuous martingale parts, and Itô's formula; it excludes stochastic
  exponentials, random measures, and characteristics.
- [StochasticDifferentialEquationsWithJumps](../StochasticDifferentialEquationsWithJumps/README.md)
  owns homogeneous filtered Poisson random measures (`ds ⊗ F(dx)`), their `L²_loc` integral, and
  jump SDEs; §2.2 identifies that integral as the homogeneous Poisson special case of `W * (μ − ν)`.
- [PointProcessLikelihood](../PointProcessLikelihood/README.md) and
  [SpatialPointProcessFoundations](../SpatialPointProcessFoundations/README.md) restrict to
  locally finite (finite-activity) point measures on canonical point-measure carriers:
  PointProcessLikelihood owns internal-history hazard compensators in prose (§3.4), Jacod's
  likelihood and point-process Girsanov (Layer 4), and canonical-space law-uniqueness Watanabe for
  unit-rate internal intensity `1` (§4.4), excluding general random-measure compensator existence
  and arbitrary filtrations. This roadmap owns general (possibly infinite-activity) `P̃`-σ-finite
  random measures and compensators in arbitrary filtrations (Layers 1–2), Lean-formalized one-point
  and normalized empirical process semimartingale characteristics (§4.3), and Watanabe's
  characterization of extended Poisson random measures and point processes with arbitrary
  (possibly discontinuous) deterministic intensities in general filtrations (§5.1).
- [LevyProcesses](../LevyProcesses/README.md),
  [LevyItoDecomposition](../LevyItoDecomposition/README.md), and
  [InfinitelyDivisibleLawsAndTriangularArrays](../InfinitelyDivisibleLawsAndTriangularArrays/README.md)
  treat one-dimensional stationary Lévy processes and infinitely divisible laws without filtration
  characteristics; §5.2 bridges `d = 1` stationary PIIS to `TauCeti.IsLevyProcess` and
  `TauCeti.HasLevyTriplet`.
- [StochasticCalculus](../StochasticCalculus/README.md) owns continuous Brownian exponentials
  and the standard Brownian Lévy characterization; §4.1 provides the general jump Doléans-Dade
  exponential and §5.2 derives inhomogeneous Wiener and Gaussian martingales from Theorem II.4.15.
- [MarkovProcesses](../MarkovProcesses/README.md) owns time-homogeneous operator martingale
  problems on path space; §4.2 owns the general semimartingale characteristic martingale
  characterization.

Outside this roadmap: progressive conditional continuous PIIs (Jacod–Shiryaev §II.7, in
particular `M`-biased processes II.7.8–II.7.12, which depend on the Chapter III matrix-against-vector
martingale integral `III.6`), Chapter III martingale problems, Girsanov's theorem with jumps, and
martingale representation, Chapters VI–IX functional limit theorems, and semimartingale local
times and Tanaka's formula.

## Exact supplier contracts

The [Lake manifest](../../lake-manifest.json) specifies the dependencies used by `Suggested.lean`.

### From GeneralTheoryOfProcesses

Jumps and left limits `Function.jump` (`Δ`), `leftLimProcess` (§0.2, §1.2); Stieltjes measures
`stieltjesMeasureOfMono`, `stieltjesMeasureIic`, `stieltjesIntegral`, `stieltjesIntegralProcess`
(§0.3, §4.1, §4.3); stochastic intervals, predictable and optional σ-algebras, `leftMeasurableSpace`,
predictable/accessible/totally inaccessible times, announcing sequences, section theorems, and
jump exhaustion (§§1.1–1.11); localization and local martingales (§§2.5–2.6); finite-variation
classes `HasFiniteVariation`, `HasLocallyIntegrableVariation`, `variationProcess` (§4.2); bounded
predictable projections (§4.4); single jumps `singleJump`, `jumpAt` and martingales at predictable
times (§4.5); compensators `IsPredictableCompensator`, `compensator`, predictable densities, jumps
of compensators, and fundamental decomposition of local martingales (§§4.6–4.9).

### From SemimartingaleIntegration

Hilbert space `ℳ²` and predictable brackets `predQuadVariation`, `predQuadCovariation` (§§2.1–2.2);
continuous and purely discontinuous square-integrable martingales and centered single jumps
(§§2.4–2.5); semimartingales `IsSemimartingale`, `IsSemimartingaleDecomposition`, and special
semimartingales `IsSpecialSemimartingale` (§§3.1–3.2); stochastic integral `semimartIntegral` for
locally bounded predictable integrands, stopping, jumps, and associativity (§4.7, §§5.3–5.4);
quadratic variation `semimartQuadVariation`, covariation `semimartCovariation`, continuous
martingale part `semimartContinuousPart`, and brackets/continuous parts of integrals (§§8.2–8.3,
§8.5); Itô's formula in `ℝ` and finite dimensions and stability under `C²` maps (§§9.1–9.2, §9.4).

### From Mathlib

Measures, Lebesgue integrals (`lintegral`), Bochner integrals (`integral`), `Measure.sum`,
`Measure.completion`, `NullMeasurableSpace`, `StandardBorelSpace`, kernel disintegration
`MeasureTheory.Measure.condKernel`, `ProbabilityTheory.Kernel`, conditional expectations
`condExp`, independence `ProbabilityTheory.Indep`, `HasIndepIncrements`, characteristic function
uniqueness `MeasureTheory.Measure.ext_of_charFun`, `EuclideanSpace`, `Matrix.PosSemidef`,
`ContDiff`, `fderiv`, `Complex.exp`, `Complex.log`, `Real.sqrt`, `finprod`, and `tprod`.

### From Tau Ceti

Lebesgue measure on `ℝ≥0` (`TauCeti.nnvolume`, `TauCeti.MeasureTheory.Measure.NNReal`); càdlàg
paths (`TauCeti.Cadlag`, `TauCeti.Probability.Process.SkorokhodSpace.Basic`); Gaussian processes
(`ProbabilityTheory.IsGaussianProcess`, `TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess`);
1D Lévy processes and Lévy–Khintchine triplets (`TauCeti.IsLevyProcess`, `TauCeti.LevyTriplet`,
`TauCeti.HasLevyTriplet`, `TauCeti.Probability.LevyProcesses.Basic`,
`TauCeti.Probability.InfinitelyDivisible.Exponent`); Poisson random measures and filtered Poisson
processes (`TauCeti.Probability.IsPoissonRandomMeasure`,
`TauCeti.Probability.IsFilteredPoissonProcess`, `TauCeti.Probability.PointProcess.Poisson.Basic`,
`TauCeti.Probability.Process.Poisson.Filtered`); natural filtrations and null augmentation
(`MeasureTheory.Filtration.natural`, `MeasureTheory.Filtration.nullAugment`,
`MeasureTheory.Filtration.ambientNullAugmentation`, `TauCeti.Probability.Process.Filtration.Natural`,
`TauCeti.Probability.Process.Filtration.Completion`,
`TauCeti.Probability.Process.Filtration.AmbientNullAugmentation`).

### From SkorokhodSpace, LevyProcesses, LevyItoDecomposition, and StochasticDifferentialEquationsWithJumps

- [SkorokhodSpace](../SkorokhodSpace/README.md) §1.4: identification of the Borel σ-algebra on
  `Cadlag` with the evaluation σ-algebra (used in §§5.3–5.4).
- [LevyProcesses](../LevyProcesses/README.md) §1.2 and
  [LevyItoDecomposition](../LevyItoDecomposition/README.md) §4.1: 1D Lévy–Khintchine law at time
  `t` and Lévy–Itô decomposition (bridged in §5.2).
- [StochasticDifferentialEquationsWithJumps](../StochasticDifferentialEquationsWithJumps/README.md)
  §§1.1–1.3: homogeneous filtered Poisson random measures and compensated Poisson integrals
  (bridged in §2.2).

## References

- J. Jacod and A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition,
  Grundlehren der mathematischen Wissenschaften 288, Springer, 2003, Chapter I (§§4e–4f) and
  Chapter II (§§1–6, §8), pp. 56–60, 64–129, 134–141.
- J. Jacod, *Calcul Stochastique et Problèmes de Martingales*, Lecture Notes in Mathematics 714,
  Springer, 1979.
- S. He, J. Wang, and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and
  CRC Press, 1992.
- C. Doléans-Dade, Quelques applications de la formule de changement de variables pour les
  semimartingales, *Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete* 16, 1970,
  pp. 181–194.
- S. Watanabe, On discontinuous additive functionals and Lévy measures of a Markov process,
  *Japanese Journal of Mathematics* 34, 1964, pp. 53–70.
- B. Grigelionis, Random point processes and martingales, *Lithuanian Mathematical Journal* 15,
  1975, pp. 101–114.
- J. Jacod, Multivariate point processes: predictable projection, Radon–Nikodym derivatives,
  representation of martingales, *Zeitschrift für Wahrscheinlichkeitstheorie und verwandte
  Gebiete* 31, 1975, pp. 235–253.
- J. Jacod and J. Mémin, Caractéristiques locales et conditions de continuité absolue pour les
  semi-martingales, *Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete* 35, 1976,
  pp. 1–37.
- M. Yor, Sur les intégrales stochastiques optionnelles et une suite remarquable de formules
  exponentielles, *Séminaire de Probabilités X*, Lecture Notes in Mathematics 511, Springer, 1976,
  pp. 481–500.
- J. Kallsen and A. N. Shiryaev, The cumulant process and Esscher's change of measure, *Finance
  and Stochastics* 6, 2002, pp. 397–428.
- B. V. Gnedenko and A. N. Kolmogorov, *Limit Distributions for Sums of Independent Random
  Variables*, Addison-Wesley, 1954.
