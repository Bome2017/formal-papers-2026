module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Javaherian, "A
   Reciprocity-Law-Compliant Photoacoustic Forward-Adjoint Operator", arXiv:2604.04022,
   https://arxiv.org/abs/2604.04022. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04022.DiscretePML

/-!
# Discretized PAT Forward/Adjoint Operators, Receiver Arrays, and Reciprocity (`arXiv:2604.04022`)

Formalizes the finite-element receiver array geometry (`DiscreteReceiverArray`), a concrete
non-degenerate 2D line-segment receiver array (`sampleLineReceiverArray2D`) built from the
thresholded regularized spatial Dirac distribution (`threshRegDiracSpace`), the discretized PAT
forward mass source (`forwardMassSource`) and reception operator (`discreteReception`), the
discretized PAT adjoint emission force (`adjointEmissionForce`) and readout
(`discretePATAdjointOutput`), multi-step discrete forward–adjoint reciprocity theorems connecting
`runAlg1` with the adjoint readout, and the benchmark setups of Section 4.

## Main declarations

- `Papers.arxiv_2604_04022.DiscreteReceiverArray`, `sampleLineReceiverArray2D`,
  `sampleLineReceiverArray2D_card_eq_two`: finite-element receiver geometry and concrete 2D
  line-segment instantiation.
- `Papers.arxiv_2604_04022.forwardMassSource`, `discreteReception`,
  `adjointEmissionForce`, `discretePATAdjointOutput`: discretized forward/adjoint PAT operators
  (Section 3.5.1–3.5.2, Eqs. 26–29).
- `Papers.arxiv_2604_04022.discrete_source_adjoint_pairing`,
  `discrete_reception_emission_pairing`, `runAlg1_forward_pat_terminal_pairing`,
  `discrete_emission_reception_trajectory_pairing`,
  `discretePATAdjointOutput_eq_smoothed_sum`: exact discrete single-slice and multi-step
  trajectory forward–adjoint reciprocity identities.
- `Papers.arxiv_2604_04022.BenchmarkDims`, `onGridBenchmarkSetup`, `offGridBenchmarkSetup`,
  `reconSimBenchmarkSetup`, `reconInvBenchmarkSetup`, `benchmark_line_segment_relation`:
  benchmark grid and receiver configurations of Section 4.

## Source correspondence

- `main.tex`, Section 3.5.1 & Section 3.5.2
  (`\label{eq:forward-reception-dis}`, lines 472–543): `DiscreteReceiverArray`,
  `forwardMassSource`, `discreteReception`, `adjointEmissionForce`, `discretePATAdjointOutput`,
  `discrete_source_adjoint_pairing`, `discrete_reception_emission_pairing`,
  `runAlg1_forward_pat_terminal_pairing`, `discrete_emission_reception_trajectory_pairing`.
- `main.tex`, Section 4.1 & Section 4.2 (lines 558–628):
  `BenchmarkDims`, `onGridBenchmarkSetup`, `offGridBenchmarkSetup`, `reconSimBenchmarkSetup`,
  `reconInvBenchmarkSetup`, `benchmark_line_segment_relation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04022

open scoped Matrix

/-! ### Helper Identity for Symmetric Smoothing Matrix -/

private lemma sum_mulVec_mul_symm' {N_i : ℕ} {S : Matrix (Fin N_i) (Fin N_i) ℝ}
    (hS : Sᵀ = S) (x y : Fin N_i → ℝ) :
    ∑ i : Fin N_i, (S *ᵥ x) i * y i = ∑ i : Fin N_i, x i * (S *ᵥ y) i := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : S i j = S j i := by
    have h := congrFun (congrFun hS j) i
    simpa using h
  rw [hij]
  ring

/-! ### Discretized Receiver Array and Concrete 2D Instantiation -/

/-- Discretized receiver finite-element geometry and symmetric Dirac coupling weights
(Section 3.5, lines 472–475, Eqs. 27–28). -/
structure DiscreteReceiverArray (d N_i N_j N_K : ℕ) where
  /-- Area or length $s_K$ of receiver finite element $K$. -/
  elemMeasure : Fin N_K → ℝ
  /-- Local set of vertex indices $l(K) \subseteq \{1, \dots, N_j\}$ of element $K$. -/
  elemNodes : Fin N_K → Finset (Fin N_j)
  /-- Outward unit normal $\bn_{K,+}$ to receiver element $K$. -/
  normalOut : Fin N_K → Fin d → ℝ
  /-- Inward unit normal $\bn_{K,-} = -\bn_{K,+}$ to receiver element $K$. -/
  normalIn : Fin N_K → Fin d → ℝ
  /-- Opposition of inward and outward normals: $\bn_{K,-} = -\bn_{K,+}$. -/
  normal_opp : ∀ K ζ, normalIn K ζ = -normalOut K ζ
  /-- Symmetric thresholded spatial Dirac weights
  $W_{i,j} = \bar{\delta}_{b,\varepsilon}(\bX_i - \bx_j)$. -/
  diracWeight : Fin N_i → Fin N_j → ℝ

/-- Non-degenerate 2D line-segment receiver array ($d = 2$, $N_i = 4$ grid nodes, $N_j = 3$
receiver nodes, $N_K = 2$ line-segment elements) with opposite unit normals and thresholded
regularized spatial Dirac weights `threshRegDiracSpace`. -/
noncomputable def sampleLineReceiverArray2D : DiscreteReceiverArray 2 4 3 2 where
  elemMeasure _ := 0.4
  elemNodes K := if K = 0 then {0, 1} else {1, 2}
  normalOut _ := ![1, 0]
  normalIn _ := ![-1, 0]
  normal_opp _ ζ := by fin_cases ζ <;> simp
  diracWeight i j :=
    threshRegDiracSpace 0.8 0.01
      ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(i.val : ℝ) * 0.4, 0])
      ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1.6, (j.val : ℝ) * 0.4])

/-- Every line-segment element in `sampleLineReceiverArray2D` contains $N_{l(K)} = 2$ nodes. -/
theorem sampleLineReceiverArray2D_card_eq_two :
    ∀ K : Fin 2, (sampleLineReceiverArray2D.elemNodes K).card = 2 := by
  intro K
  fin_cases K <;> decide

/-! ### Discretized PAT Forward and Adjoint Operators (Eqs. 26–29) -/

/-- Discretized forward PAT split mass source $\bar{\mathcal{S}}_m^\zeta(\bX_i, t)$
supported on the first two time steps $t \in \{0, 1\}$ ($\mathfrak{t} \in \{-1, 0\}$,
Section 3.5.1, Eq. 26):
$$\bar{\mathcal{S}}_m^\zeta(\bX_i, t) = \begin{cases}
\dfrac{1}{2\,\bar{c}(\bX_i)^2\,d\,\Delta t}\,(\mathfrak{S}\bar{p}_0)(\bX_i), & t \in \{0, 1\}, \\
0, & \text{otherwise.}
\end{cases}$$ -/
noncomputable def forwardMassSource {d N_i : ℕ} (G : DiscretePATGrid d N_i)
    (p₀Bar : Fin N_i → ℝ) (t : ℕ) (_ζ : Fin d) (i : Fin N_i) : ℝ :=
  if t ≤ 1 then
    (1 / (2 * G.cBar i ^ 2 * (d : ℝ) * G.dt)) * (G.S *ᵥ p₀Bar) i
  else
    0

/-- Discretized reception operator $\frac{1}{a_R}\bar{\mathcal{A}}^D \circ \bar{\mathcal{Q}}$
at receiver node $j$ (Section 3.5.1, Eq. `\label{eq:forward-reception-dis}`):
$$\frac{1}{a_R}\bar{y}^D(\bx_j, t) = \frac{1}{2}\sum_{i=1}^{N_i}
W_{i,j}\,\overline{\frac{\partial p}{\partial \bn_+}}(\bX_i, t).$$ -/
noncomputable def discreteReception {N_i N_j : ℕ} (W : Fin N_i → Fin N_j → ℝ)
    (normalDeriv : Fin N_i → ℝ) (j : Fin N_j) : ℝ :=
  (1 / 2) * ∑ i : Fin N_i, W i j * normalDeriv i

/-- Discretized adjoint emission force source $\bar{\mathcal{S}}_f^\zeta(\bX_i, t)$
driven by time-reversed boundary data $\bar{y}_j(N_t - 1 - t)$
(Section 3.5.2, Eq. `\label{eq:adjoint-emission-dis}`):
$$\bar{\mathcal{S}}_f^\zeta(\bX_i, t) = -\frac{1}{2\,\bar{\rho}_0(\bX_i)}
\sum_{K=1}^{N_K} \frac{s_K}{N_{l(K)}} \sum_{j \in l(K)}
W_{i,j}\,\bar{y}_j(N_t - 1 - t)\,n_{K,-}^\zeta.$$ -/
noncomputable def adjointEmissionForce {d N_i N_j N_K : ℕ}
    (G : DiscretePATGrid d N_i) (R : DiscreteReceiverArray d N_i N_j N_K)
    (N_t : ℕ) (yBar : Fin N_j → ℕ → ℝ) (t : ℕ)
    (ζ : Fin d) (i : Fin N_i) : ℝ :=
  -(1 / (2 * G.ρ₀Bar i)) *
    ∑ K : Fin N_K, (R.elemMeasure K / ((R.elemNodes K).card : ℝ)) *
      ∑ j ∈ R.elemNodes K, R.diracWeight i j * yBar j (N_t - 1 - t) * R.normalIn K ζ

/-- Discretized composite PAT adjoint readout (Section 3.5.2, Eq. `\label{eq:source-adjoint-dis}`):
$$\bar{\mathcal{Q}}^* \circ \left(\frac{1}{a_R}\bar{\mathcal{A}}^D\right)^*[\bar{y}^D](\bX_i)
= \left(\mathfrak{S}\left[\frac{1}{2\,\bar{c}^2}\,
\frac{\bar{p}(\cdot, N_t) - \bar{p}(\cdot, N_t - 2)}{(\Delta t)^2}\right]\right)_i.$$ -/
noncomputable def discretePATAdjointOutput {d N_i : ℕ} (G : DiscretePATGrid d N_i)
    (N_t : ℕ) (pAdj : ℕ → Fin N_i → ℝ) : Fin N_i → ℝ :=
  G.S *ᵥ fun i ↦
    (1 / (2 * G.cBar i ^ 2)) * ((pAdj N_t i - pAdj (N_t - 2) i) / G.dt ^ 2)

/-! ### Single-Slice and Multi-Step Discrete Forward–Adjoint Reciprocity -/

/-- Exact discrete inner-product identity coupling the forward mass source
`forwardMassSource` (supported on $t \in \{0, 1\}$) with the self-adjoint smoothing matrix
$\mathfrak{S}$ on any dual pressure pair $(q_0, q_1)$:
$$\sum_{t=0}^{1} \sum_{\zeta=1}^d \sum_{i=1}^{N_i} \Delta t\,
\mathrm{forwardMassSource}(G, \bar{p}_0, t, \zeta, i)\,q_{t,i} =
\sum_{i=1}^{N_i} \bar{p}_{0,i}\,
\left(\mathfrak{S}\left[\frac{q_0 + q_1}{2\,\bar{c}^2}\right]\right)_i$$
for $d \ge 1$. -/
theorem discrete_source_adjoint_pairing {d N_i : ℕ} (hd : 0 < d)
    (G : DiscretePATGrid d N_i) (p₀Bar q₀ q₁ : Fin N_i → ℝ) :
    (∑ t ∈ ({0, 1} : Finset ℕ), ∑ ζ : Fin d, ∑ i : Fin N_i,
      G.dt * forwardMassSource G p₀Bar t ζ i * (if t = 0 then q₀ i else q₁ i)) =
    ∑ i : Fin N_i, p₀Bar i *
      (G.S *ᵥ fun k ↦ (q₀ k + q₁ k) / (2 * G.cBar k ^ 2)) i := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdt_ne : G.dt ≠ 0 := G.dt_pos.ne'
  have h01 : ({0, 1} : Finset ℕ) = insert 0 ({1} : Finset ℕ) := rfl
  rw [h01, Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [forwardMassSource, le_refl, zero_le_one, ↓reduceIte, one_ne_zero]
  have hsum_ζ : ∀ (q : Fin N_i → ℝ),
      (∑ _ζ : Fin d, ∑ i : Fin N_i,
        G.dt * ((1 / (2 * G.cBar i ^ 2 * (d : ℝ) * G.dt)) * (G.S *ᵥ p₀Bar) i) * q i) =
      ∑ i : Fin N_i, (G.S *ᵥ p₀Bar) i * (q i / (2 * G.cBar i ^ 2)) := by
    intro q
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc : G.cBar i ≠ 0 := (G.cBar_pos i).ne'
    field_simp [hd_ne, hdt_ne, hc]
  rw [hsum_ζ q₀, hsum_ζ q₁, ← Finset.sum_add_distrib]
  have hmerge :
      (∑ i : Fin N_i, ((G.S *ᵥ p₀Bar) i * (q₀ i / (2 * G.cBar i ^ 2)) +
        (G.S *ᵥ p₀Bar) i * (q₁ i / (2 * G.cBar i ^ 2)))) =
      ∑ i : Fin N_i, (G.S *ᵥ p₀Bar) i * ((q₀ i + q₁ i) / (2 * G.cBar i ^ 2)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hmerge]
  exact sum_mulVec_mul_symm' G.S_symm p₀Bar (fun k ↦ (q₀ k + q₁ k) / (2 * G.cBar k ^ 2))

/-- Exact transpose identity between `discreteReception` and element-quadrature-weighted
nodal emission:
$$\sum_{K=1}^{N_K} \frac{s_K}{N_{l(K)}} \sum_{j \in l(K)}
y_j\,\mathrm{discreteReception}(W, \partial_{\bn_+} p)_j =
\sum_{i=1}^{N_i} (\partial_{\bn_+} p)_i \left(\frac{1}{2}\sum_{K=1}^{N_K}\frac{s_K}{N_{l(K)}}
\sum_{j \in l(K)} W_{i,j}\,y_j\right).$$ -/
theorem discrete_reception_emission_pairing {d N_i N_j N_K : ℕ}
    (R : DiscreteReceiverArray d N_i N_j N_K)
    (normalDeriv : Fin N_i → ℝ) (y : Fin N_j → ℝ) :
    (∑ K : Fin N_K, (R.elemMeasure K / ((R.elemNodes K).card : ℝ)) *
      ∑ j ∈ R.elemNodes K, y j * discreteReception R.diracWeight normalDeriv j) =
    ∑ i : Fin N_i, normalDeriv i *
      ((1 / 2) * ∑ K : Fin N_K, (R.elemMeasure K / ((R.elemNodes K).card : ℝ)) *
        ∑ j ∈ R.elemNodes K, R.diracWeight i j * y j) := by
  unfold discreteReception
  have hswap : ∀ K : Fin N_K,
      (R.elemMeasure K / ((R.elemNodes K).card : ℝ)) *
        ∑ j ∈ R.elemNodes K, y j * ((1 / 2) * ∑ i : Fin N_i, R.diracWeight i j * normalDeriv i) =
      ∑ i : Fin N_i, normalDeriv i *
        ((1 / 2) * ((R.elemMeasure K / ((R.elemNodes K).card : ℝ)) *
          ∑ j ∈ R.elemNodes K, R.diracWeight i j * y j)) := by
    intro K
    rw [Finset.mul_sum]
    have hinner : ∀ j ∈ R.elemNodes K,
        (R.elemMeasure K / ((R.elemNodes K).card : ℝ)) *
          (y j * ((1 / 2) * ∑ i : Fin N_i, R.diracWeight i j * normalDeriv i)) =
        ∑ i : Fin N_i, normalDeriv i *
          ((1 / 2) * ((R.elemMeasure K / ((R.elemNodes K).card : ℝ)) *
            (R.diracWeight i j * y j))) := by
      intro j _
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.mul_sum]
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finset.mul_sum]

/-- Energy-weighted dual pressure field
$w_{\mathrm{dual}}(G, b)_i = \bar{\rho}_{0,i}^{-1}
\left(\frac{1}{d}\sum_{\zeta=1}^d b_{\rho,\zeta,i} + b_{p,i}\right)$
extracted from a staggered adjoint state `b`. -/
noncomputable def dualPressureWeight {d N_i : ℕ} (G : DiscretePATGrid d N_i)
    (b : StaggeredState d N_i) (i : Fin N_i) : ℝ :=
  (((1 / (d : ℝ)) * ∑ ζ : Fin d, b.ρ ζ i) + b.p i) / G.ρ₀Bar i

/-- Multi-step pairing of the forward PAT trajectory
`runAlg1 G (fun _ _ _ ↦ 0) (forwardMassSource G p₀Bar) N_t` ($N_t \ge 2$, $d \ge 1$) with any
terminal dual state `b_T`, expressing the terminal energy inner product directly via the
self-adjoint smoothing operator $\mathfrak{S}$ acting on the reverse-time dual pressure weights
at steps $N_t - 1$ and $N_t - 2$. -/
theorem runAlg1_forward_pat_terminal_pairing {d N_i : ℕ} (hd : 0 < d)
    (G : DiscretePATGrid d N_i) (p₀Bar : Fin N_i → ℝ)
    (b_T : StaggeredState d N_i) {N_t : ℕ} (hNt : 2 ≤ N_t) :
    energyInner G (runAlg1 G (fun _ _ _ ↦ 0) (forwardMassSource G p₀Bar) N_t) b_T =
      ∑ i : Fin N_i, p₀Bar i *
        (G.S *ᵥ fun k ↦
          (dualPressureWeight G (runAlg1AdjHom G b_T (N_t - 1)) k +
           dualPressureWeight G (runAlg1AdjHom G b_T (N_t - 2)) k) /
          (2 * G.cBar k ^ 2)) i := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [energyInner_runAlg1]
  simp only [mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range N_t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub]
  · rw [← discrete_source_adjoint_pairing hd G p₀Bar
      (dualPressureWeight G (runAlg1AdjHom G b_T (N_t - 1)))
      (dualPressureWeight G (runAlg1AdjHom G b_T (N_t - 2)))]
    have hslice : ∀ (t : ℕ) (b : StaggeredState d N_i),
        (G.dt * ∑ ζ : Fin d, ∑ i : Fin N_i,
          (1 / G.ρ₀Bar i) * forwardMassSource G p₀Bar t ζ i * (b.ρ ζ i + b.p i)) =
        ∑ ζ : Fin d, ∑ i : Fin N_i,
          G.dt * forwardMassSource G p₀Bar t ζ i * dualPressureWeight G b i := by
      intro t b
      rw [Finset.sum_comm, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hρ : G.ρ₀Bar i ≠ 0 := (G.ρ₀Bar_pos i).ne'
      simp only [forwardMassSource, dualPressureWeight, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      field_simp [hd_ne, hρ]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · simp only [Nat.sub_zero, ↓reduceIte]
      exact hslice 0 (runAlg1AdjHom G b_T (N_t - 1))
    · simp only [one_ne_zero, ↓reduceIte]
      have hidx : N_t - 1 - 1 = N_t - 2 := by omega
      rw [hidx]
      exact hslice 1 (runAlg1AdjHom G b_T (N_t - 2))
  · intro t _ ht_not
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht_not
    have hgt : ¬(t ≤ 1) := by omega
    simp [forwardMassSource, hgt]

/-- Multi-step space-time duality pairing between the adjoint emission force
`adjointEmissionForce` and the discretized reception operator `discreteReception` over all
$N_t$ time steps:
$$\sum_{t=0}^{N_t - 1} \Delta t \sum_{\zeta=1}^d \sum_{i=1}^{N_i}
  \bar{\rho}_{0,i}\,\mathrm{adjointEmissionForce}(G, R, N_t, \bar{y}, t, \zeta, i)\,v_{t,\zeta,i}
= \sum_{t=0}^{N_t - 1} \Delta t \sum_{K=1}^{N_K} \frac{s_K}{N_{l(K)}} \sum_{j \in l(K)}
  \bar{y}_j(N_t - 1 - t)\,\mathrm{discreteReception}\!\left(R.\mathrm{diracWeight},\,
    \sum_\zeta n_{K,+}^\zeta v_{t,\zeta,\cdot}\right)_j.$$ -/
theorem discrete_emission_reception_trajectory_pairing {d N_i N_j N_K : ℕ}
    (G : DiscretePATGrid d N_i) (R : DiscreteReceiverArray d N_i N_j N_K)
    (N_t : ℕ) (yBar : Fin N_j → ℕ → ℝ) (v : ℕ → Fin d → Fin N_i → ℝ) :
    (∑ t ∈ Finset.range N_t, G.dt * ∑ ζ : Fin d, ∑ i : Fin N_i,
      G.ρ₀Bar i * adjointEmissionForce G R N_t yBar t ζ i * v t ζ i) =
    ∑ t ∈ Finset.range N_t, G.dt * ∑ K : Fin N_K,
      (R.elemMeasure K / ((R.elemNodes K).card : ℝ)) *
        ∑ j ∈ R.elemNodes K, yBar j (N_t - 1 - t) *
          discreteReception R.diracWeight
            (fun i ↦ ∑ ζ : Fin d, R.normalOut K ζ * v t ζ i) j := by
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  unfold adjointEmissionForce discreteReception
  have hcancel : ∀ ζ : Fin d, ∀ i : Fin N_i,
      G.ρ₀Bar i * (-(1 / (2 * G.ρ₀Bar i)) *
        ∑ K : Fin N_K, (R.elemMeasure K / ((R.elemNodes K).card : ℝ)) *
          ∑ j ∈ R.elemNodes K,
            R.diracWeight i j * yBar j (N_t - 1 - t) * R.normalIn K ζ) * v t ζ i =
      ∑ K : Fin N_K, ∑ j ∈ R.elemNodes K,
        (1 / 2) * (R.elemMeasure K / ((R.elemNodes K).card : ℝ)) *
          R.diracWeight i j * yBar j (N_t - 1 - t) * (R.normalOut K ζ * v t ζ i) := by
    intro ζ i
    have hρ : G.ρ₀Bar i ≠ 0 := (G.ρ₀Bar_pos i).ne'
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [R.normal_opp K ζ]
    field_simp [hρ]
  simp_rw [hcancel]
  simp only [Finset.mul_sum]
  have h_ζ_inner :
      (∑ ζ : Fin d, ∑ i : Fin N_i, ∑ K : Fin N_K, ∑ j ∈ R.elemNodes K,
        (1 / 2) * (R.elemMeasure K / ((R.elemNodes K).card : ℝ)) *
          R.diracWeight i j * yBar j (N_t - 1 - t) * (R.normalOut K ζ * v t ζ i)) =
      ∑ i : Fin N_i, ∑ K : Fin N_K, ∑ j ∈ R.elemNodes K, ∑ ζ : Fin d,
        (1 / 2) * (R.elemMeasure K / ((R.elemNodes K).card : ℝ)) *
          R.diracWeight i j * yBar j (N_t - 1 - t) * (R.normalOut K ζ * v t ζ i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [Finset.sum_comm]
  rw [h_ζ_inner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ζ _ ↦ ?_
  ring

/-- Consistency of `discretePATAdjointOutput` with the two-step dual pressure readout
$\mathfrak{S}\!\left[\frac{w_{N_t - 1} + w_{N_t - 2}}{2\bar{c}^2}\right]$ whenever the
adjoint pressure difference satisfies
$\bar{p}_{\mathrm{adj}}(\bX_i, N_t) - \bar{p}_{\mathrm{adj}}(\bX_i, N_t - 2) =
(\Delta t)^2 (w_{N_t - 1}(\bX_i) + w_{N_t - 2}(\bX_i))$ (Section 3.5.2, Eq. 29). -/
theorem discretePATAdjointOutput_eq_smoothed_sum {d N_i : ℕ}
    (G : DiscretePATGrid d N_i) (N_t : ℕ)
    (pAdj : ℕ → Fin N_i → ℝ) (w₁ w₂ : Fin N_i → ℝ)
    (hdiff : ∀ i : Fin N_i, pAdj N_t i - pAdj (N_t - 2) i = G.dt ^ 2 * (w₁ i + w₂ i)) :
    discretePATAdjointOutput G N_t pAdj =
      G.S *ᵥ fun i ↦ (w₁ i + w₂ i) / (2 * G.cBar i ^ 2) := by
  unfold discretePATAdjointOutput
  congr 1
  ext i
  rw [hdiff i]
  have hdt : G.dt ≠ 0 := G.dt_pos.ne'
  field_simp [hdt]

/-! ### Concrete 2D Benchmark Configurations (Section 4) -/

/-- Discretization dimensions and parameters for a 2D PAT simulation/reconstruction setup
(Section 4.1 & Section 4.2). -/
structure BenchmarkDims where
  /-- Spatial dimension $d$. -/
  d : ℕ
  /-- Number of interior grid points per axis. -/
  nInterior : ℕ
  /-- PML thickness in grid points per side. -/
  nPML : ℕ
  /-- Total number of interior grid points $N_i$. -/
  N_i : ℕ
  /-- Number of discrete time steps $N_t$. -/
  N_t : ℕ
  /-- Number of receivers. -/
  nReceivers : ℕ
  /-- Nodes per receiver $N_{j,r}$. -/
  nodesPerReceiver : ℕ
  /-- Finite elements per receiver $N_{K,r}$. -/
  elemsPerReceiver : ℕ
  /-- Spatial grid spacing $\Delta x$ (in mm). -/
  dx : ℝ
  /-- Temporal step $\Delta t$ (in $\mu$s). -/
  dt : ℝ

/-- Section 4.1.1 on-grid line-receiver benchmark configuration ($d = 2$, $256^2$ interior grid
with $20$-point PML, $\Delta x = 0.4\,\mathrm{mm}$, $\Delta t = 0.08\,\mu\mathrm{s}$,
$N_t = 1207$, $N_{j,r} = 2$, $N_{K,r} = 1$). -/
def onGridBenchmarkSetup : BenchmarkDims where
  d := 2
  nInterior := 256
  nPML := 20
  N_i := 256 ^ 2
  N_t := 1207
  nReceivers := 3 * 253
  nodesPerReceiver := 2
  elemsPerReceiver := 1
  dx := 0.4
  dt := 0.08

/-- Section 4.1.2 off-grid circular-array line-receiver benchmark configuration ($d = 2$,
$64$ receivers, $N_{j,r} = 40$, $N_{K,r} = 39$). -/
def offGridBenchmarkSetup : BenchmarkDims where
  d := 2
  nInterior := 256
  nPML := 20
  N_i := 256 ^ 2
  N_t := 1207
  nReceivers := 64
  nodesPerReceiver := 40
  elemsPerReceiver := 39
  dx := 0.4
  dt := 0.08

/-- Section 4.2.1 forward measurement simulation setup ($d = 2$, $512^2$ interior grid,
$\Delta x = 0.043\,\mathrm{mm}$, $\Delta t = 0.005733\,\mu\mathrm{s}$, $N_t = 3621$,
$256$ receivers with $N_{j,r} = 20$, $N_{K,r} = 19$). -/
def reconSimBenchmarkSetup : BenchmarkDims where
  d := 2
  nInterior := 512
  nPML := 20
  N_i := 512 ^ 2
  N_t := 3621
  nReceivers := 256
  nodesPerReceiver := 20
  elemsPerReceiver := 19
  dx := 0.043
  dt := 0.005733

/-- Section 4.2.2 inverse-crime-avoiding image reconstruction setup ($d = 2$, $440^2$ interior grid,
$\Delta x = 0.050\,\mathrm{mm}$, $256$ receivers with $N_{j,r} = 16$, $N_{K,r} = 15$). -/
def reconInvBenchmarkSetup : BenchmarkDims where
  d := 2
  nInterior := 440
  nPML := 20
  N_i := 440 ^ 2
  N_t := 3621
  nReceivers := 256
  nodesPerReceiver := 16
  elemsPerReceiver := 15
  dx := 0.050
  dt := 0.005733

/-- In 2D line-segment receiver discretizations (Section 3.5, line 475), every benchmark setup
satisfies $N_{K,r} = N_{j,r} - 1$. -/
theorem benchmark_line_segment_relation :
    onGridBenchmarkSetup.elemsPerReceiver = onGridBenchmarkSetup.nodesPerReceiver - 1 ∧
    offGridBenchmarkSetup.elemsPerReceiver = offGridBenchmarkSetup.nodesPerReceiver - 1 ∧
    reconSimBenchmarkSetup.elemsPerReceiver = reconSimBenchmarkSetup.nodesPerReceiver - 1 ∧
    reconInvBenchmarkSetup.elemsPerReceiver = reconInvBenchmarkSetup.nodesPerReceiver - 1 := by
  decide

end Papers.arxiv_2604_04022
