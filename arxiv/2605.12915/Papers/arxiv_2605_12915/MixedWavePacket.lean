module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Duraisamy, "Fully Discrete Active
   Flux Method based on Transported Acoustic Increments for the Compressible Euler Equations",
   arXiv:2605.12915, https://arxiv.org/abs/2605.12915. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2605_12915.CellCenterAcoustic

/-!
# Linearized Euler Eigenmodes, Mixed Wave Packet, and Transported $Q_2$ Diagnostic Error

Formalization of Section 4.2 (`main.tex` L1082–1377) of Duraisamy (`arXiv:2605.12915v1`):

1. **Primitive right eigenvectors and four-mode mixed wave packet** (Sec. 4.2, L1082–1186):
   `waveNorm`, `convectiveFreq`, `entropyEigenvector`, `shearEigenvector`, `acousticEigenvector`,
   directional eigenvalue equations, 4-vector linear independence
   `linearIndependent_eulerEigenvectors`, `mixedWavePacketExact`, and `mixedWavePacketBenchmark`
   (frozen linearized 2D Euler PDE satisfaction `IsFrozenLinEulerSol` on $\mathbb{R}^3$ and
   $(1, 1)$-periodicity).
2. **Transported $Q_2$ diagnostic decomposition and $O(h^3)$ bound** (Sec. 4.2, L1331–1377):
   `q2CellReconstruct_transported_diagnostic_decomp` and quantitative $O(h^3) + O(\Delta t\,h^3)$
   bounds collapsing to $C h^3$ under $\Delta t = \nu h$.

## Main declarations

* `Papers.arxiv_2605_12915.waveNorm`, `Papers.arxiv_2605_12915.convectiveFreq`,
  `Papers.arxiv_2605_12915.entropyEigenvector`, `Papers.arxiv_2605_12915.shearEigenvector`,
  `Papers.arxiv_2605_12915.acousticEigenvector`
* `Papers.arxiv_2605_12915.linEulerDirMat_mulVec_entropy`,
  `Papers.arxiv_2605_12915.linEulerDirMat_mulVec_shear`,
  `Papers.arxiv_2605_12915.linEulerDirMat_mulVec_acoustic`,
  `Papers.arxiv_2605_12915.linearIndependent_eulerEigenvectors`
* `Papers.arxiv_2605_12915.mixedWavePacketExact`,
  `Papers.arxiv_2605_12915.hasDerivAt_mixedWavePacketExact_linEulerPDE`,
  `Papers.arxiv_2605_12915.isFrozenLinEulerSol_mixedWavePacketExact`,
  `Papers.arxiv_2605_12915.mixedWavePacketBenchmark`,
  `Papers.arxiv_2605_12915.isFrozenLinEulerSol_mixedWavePacketBenchmark`,
  `Papers.arxiv_2605_12915.mixedWavePacketBenchmark_periodic_unit`
* `Papers.arxiv_2605_12915.q2CellReconstruct_transported_diagnostic_decomp`,
  `Papers.arxiv_2605_12915.norm_q2CellReconstruct_transported_diagnostic_le`,
  `Papers.arxiv_2605_12915.norm_q2CellReconstruct_transported_diagnostic_hyperbolic_le`,
  `Papers.arxiv_2605_12915.norm_q2CellReconstruct_transported_diagnostic_cubic_le`

## Source correspondence

* `main.tex` (`arXiv:2605.12915v1`):
  - Section 4.2 (L1082–1377, Table 1 `\label{tab1}`)

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_12915

open FiniteElement
open scoped ContDiff Matrix

/-! ### 1. Primitive Right Eigenvectors and Four-Mode Mixed Wave Packet -/

section EigenmodesAndMixedWavePacket

/-- Euclidean wavenumber magnitude $K = |k| = \sqrt{k_x^2 + k_y^2}$ (Sec. 4.2, L1126). -/
def waveNorm (kx ky : ℝ) : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2)

/-- Definitional equation for `waveNorm`. -/
theorem waveNorm_def (kx ky : ℝ) : waveNorm kx ky = Real.sqrt (kx ^ 2 + ky ^ 2) := by rfl

/-- At the zero wavevector `(0, 0)`, `waveNorm` vanishes. -/
@[simp, grind =] theorem waveNorm_zero_zero : waveNorm 0 0 = 0 := by rw [waveNorm_def]; simp

/-- Nonnegativity of `waveNorm`. -/
theorem waveNorm_nonneg (kx ky : ℝ) : 0 ≤ waveNorm kx ky := Real.sqrt_nonneg _

/-- Squaring `waveNorm` recovers $k_x^2 + k_y^2$. -/
@[simp, grind =] theorem waveNorm_sq (kx ky : ℝ) : waveNorm kx ky ^ 2 = kx ^ 2 + ky ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg kx) (sq_nonneg ky))

private lemma add_pos_sq_of_or_ne_zero {kx ky : ℝ} (hK : kx ≠ 0 ∨ ky ≠ 0) :
    0 < kx ^ 2 + ky ^ 2 := by
  rcases hK with hkx | hky
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hkx) (sq_nonneg ky)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg kx) (sq_pos_of_ne_zero hky)

/-- Strict positivity of `waveNorm` for any nonzero wavevector `(kx, ky) ≠ (0, 0)`. -/
theorem waveNorm_pos {kx ky : ℝ} (hK : kx ≠ 0 ∨ ky ≠ 0) : 0 < waveNorm kx ky :=
  Real.sqrt_pos.mpr (add_pos_sq_of_or_ne_zero hK)

/-- Doppler-shifted background convective frequency $\omega_0(k) = u_0 k_x + v_0 k_y$
(Sec. 4.2, L1128). -/
def convectiveFreq (u₀ v₀ kx ky : ℝ) : ℝ := u₀ * kx + v₀ * ky

/-- Definitional equation for `convectiveFreq`. -/
theorem convectiveFreq_def (u₀ v₀ kx ky : ℝ) :
    convectiveFreq u₀ v₀ kx ky = u₀ * kx + v₀ * ky := by rfl

/-- Primitive entropy right eigenvector $r_e = (1, 0, 0, 0)^T$ (Sec. 4.2, L1150–1153). -/
def entropyEigenvector : Fin 4 → ℝ := ![1, 0, 0, 0]

/-- Definitional equation for `entropyEigenvector`. -/
theorem entropyEigenvector_def : entropyEigenvector = ![1, 0, 0, 0] := by rfl

/-- Primitive shear right eigenvector $r_s(k) = (0, -\widehat k_y, \widehat k_x, 0)^T$
where $\widehat k = k / |k|$ (Sec. 4.2, L1155–1160). -/
def shearEigenvector (kx ky : ℝ) : Fin 4 → ℝ :=
  ![0, -(ky / waveNorm kx ky), kx / waveNorm kx ky, 0]

/-- Definitional equation for `shearEigenvector`. -/
theorem shearEigenvector_def (kx ky : ℝ) :
    shearEigenvector kx ky = ![0, -(ky / waveNorm kx ky), kx / waveNorm kx ky, 0] := by rfl

/-- Primitive acoustic ($\pm$) right eigenvector
$r_s(k) = (1 / c_0^2, s \widehat k_x / (\rho_0 c_0), s \widehat k_y / (\rho_0 c_0), 1)^T$
for branch sign $s = \pm 1$ (Sec. 4.2, L1164–1169). -/
def acousticEigenvector (ρ₀ c₀ s kx ky : ℝ) : Fin 4 → ℝ :=
  ![1 / c₀ ^ 2, s * (kx / waveNorm kx ky) / (ρ₀ * c₀), s * (ky / waveNorm kx ky) / (ρ₀ * c₀), 1]

/-- Definitional equation for `acousticEigenvector`. -/
theorem acousticEigenvector_def (ρ₀ c₀ s kx ky : ℝ) :
    acousticEigenvector ρ₀ c₀ s kx ky =
      ![1 / c₀ ^ 2, s * (kx / waveNorm kx ky) / (ρ₀ * c₀),
        s * (ky / waveNorm kx ky) / (ρ₀ * c₀), 1] := by rfl

/-- Directional eigenvalue equation $(k_x A_x + k_y A_y) r_e = (u_0 k_x + v_0 k_y) r_e$ for the
entropy mode. -/
theorem linEulerDirMat_mulVec_entropy (ρ₀ u₀ v₀ c₀ kx ky : ℝ) :
    linEulerDirMat ρ₀ u₀ v₀ c₀ kx ky *ᵥ entropyEigenvector =
      (u₀ * kx + v₀ * ky) • entropyEigenvector := by
  rw [linEulerDirMat_mulVec, entropyEigenvector_def]; ext i; fin_cases i <;> simp

/-- Directional eigenvalue equation $(k_x A_x + k_y A_y) r_s(k) = (u_0 k_x + v_0 k_y) r_s(k)$ for
the divergence-free shear mode. -/
theorem linEulerDirMat_mulVec_shear (ρ₀ u₀ v₀ c₀ kx ky : ℝ) :
    linEulerDirMat ρ₀ u₀ v₀ c₀ kx ky *ᵥ shearEigenvector kx ky =
      (u₀ * kx + v₀ * ky) • shearEigenvector kx ky := by
  rw [linEulerDirMat_mulVec, shearEigenvector_def]; ext i; fin_cases i <;> (dsimp; ring)

/-- Directional eigenvalue equation
$(k_x A_x + k_y A_y) r_s(k) = (u_0 k_x + v_0 k_y + s c_0 |k|) r_s(k)$ for the $\pm$ acoustic
branches (`s ^ 2 = 1`, `(kx, ky) ≠ (0, 0)`, `ρ₀ ≠ 0`, `c₀ ≠ 0`). -/
theorem linEulerDirMat_mulVec_acoustic {ρ₀ u₀ v₀ c₀ s kx ky : ℝ}
    (hK : kx ≠ 0 ∨ ky ≠ 0) (hρ : ρ₀ ≠ 0) (hc : c₀ ≠ 0) (hs : s ^ 2 = 1) :
    linEulerDirMat ρ₀ u₀ v₀ c₀ kx ky *ᵥ acousticEigenvector ρ₀ c₀ s kx ky =
      (u₀ * kx + v₀ * ky + s * c₀ * waveNorm kx ky) • acousticEigenvector ρ₀ c₀ s kx ky := by
  have hKpos : 0 < kx ^ 2 + ky ^ 2 := add_pos_sq_of_or_ne_zero hK
  have hKsq : waveNorm kx ky ^ 2 = kx ^ 2 + ky ^ 2 := waveNorm_sq kx ky
  have hKne : waveNorm kx ky ≠ 0 := (Real.sqrt_pos.mpr hKpos).ne'
  rw [linEulerDirMat_mulVec, acousticEigenvector_def]
  ext i; fin_cases i
  · dsimp; field_simp [hKne, hρ, hc]; linear_combination -s * c₀ * hKsq
  · dsimp; field_simp [hKne, hρ, hc]; linear_combination -kx * waveNorm kx ky * c₀ * hs
  · dsimp; field_simp [hKne, hρ, hc]; linear_combination -ky * waveNorm kx ky * c₀ * hs
  · dsimp; field_simp [hKne, hρ, hc]; linear_combination -s * c₀ * hKsq

/-- **Full 4-vector linear independence of the primitive 2D Euler right eigenvectors**
`![r_e, r_s(k), r_+(k), r_-(k)]` whenever `(kx, ky) ≠ (0, 0)`, `ρ₀ ≠ 0`, and `c₀ ≠ 0`
(Sec. 4.2, L1148–1170). -/
theorem linearIndependent_eulerEigenvectors {ρ₀ c₀ kx ky : ℝ}
    (hK : kx ≠ 0 ∨ ky ≠ 0) (hρ : ρ₀ ≠ 0) (hc : c₀ ≠ 0) :
    LinearIndependent ℝ
      ![entropyEigenvector, shearEigenvector kx ky,
        acousticEigenvector ρ₀ c₀ 1 kx ky, acousticEigenvector ρ₀ c₀ (-1) kx ky] := by
  have hKpos : 0 < kx ^ 2 + ky ^ 2 := add_pos_sq_of_or_ne_zero hK
  have hKne : waveNorm kx ky ≠ 0 := (Real.sqrt_pos.mpr hKpos).ne'
  rw [Fintype.linearIndependent_iff]; intro g hg
  have h0 : g 0 + g 2 * (1 / c₀ ^ 2) + g 3 * (1 / c₀ ^ 2) = 0 := by
    simpa [Fin.sum_univ_four, entropyEigenvector_def, shearEigenvector_def,
      acousticEigenvector_def] using congr_fun hg 0
  have h1 : g 1 * -(ky / waveNorm kx ky) +
      (g 2 - g 3) * (kx / waveNorm kx ky / (ρ₀ * c₀)) = 0 := by
    have h := congr_fun hg 1
    simp [Fin.sum_univ_four, entropyEigenvector_def, shearEigenvector_def,
      acousticEigenvector_def] at h; linear_combination h
  have h2 : g 1 * (kx / waveNorm kx ky) +
      (g 2 - g 3) * (ky / waveNorm kx ky / (ρ₀ * c₀)) = 0 := by
    have h := congr_fun hg 2
    simp [Fin.sum_univ_four, entropyEigenvector_def, shearEigenvector_def,
      acousticEigenvector_def] at h; linear_combination h
  have h3 : g 2 + g 3 = 0 := by
    simpa [Fin.sum_univ_four, entropyEigenvector_def, shearEigenvector_def,
      acousticEigenvector_def] using congr_fun hg 3
  have hdiff : (g 2 - g 3) * ((kx ^ 2 + ky ^ 2) / (waveNorm kx ky * (ρ₀ * c₀))) = 0 := by
    linear_combination kx * h1 + ky * h2
  have hg1_mul : g 1 * ((kx ^ 2 + ky ^ 2) / waveNorm kx ky) = 0 := by
    linear_combination -ky * h1 + kx * h2
  have hg23 : g 2 - g 3 = 0 := (mul_eq_zero.mp hdiff).resolve_right
    (div_ne_zero hKpos.ne' (mul_ne_zero hKne (mul_ne_zero hρ hc)))
  have hg1 : g 1 = 0 := (mul_eq_zero.mp hg1_mul).resolve_right (div_ne_zero hKpos.ne' hKne)
  have hg2 : g 2 = 0 := by linarith
  have hg3 : g 3 = 0 := by linarith
  have hg0 : g 0 = 0 := by rw [hg2, hg3] at h0; simpa using h0
  intro i; fin_cases i <;> assumption

/-- Any cosine plane wave `(x, y, t) ↦ (ε * cos(kx * x + ky * y - freq * t)) • r` built from an
eigenpair `(freq, r)` of `linEulerDirMat ρ₀ u₀ v₀ c₀ kx ky` satisfies the frozen linearized 2D
primitive Euler PDE $\partial_t \bm W + A_x \partial_x \bm W + A_y \partial_y \bm W = 0$ everywhere
on $\mathbb{R}^3$. -/
theorem hasDerivAt_cosine_planeWave_linEulerPDE {ρ₀ u₀ v₀ c₀ kx ky freq : ℝ} (ε : ℝ)
    {r : Fin 4 → ℝ} (heig : linEulerDirMat ρ₀ u₀ v₀ c₀ kx ky *ᵥ r = freq • r) (x y t : ℝ) :
    ∃ Wx Wy Wt : Fin 4 → ℝ,
      HasDerivAt (fun s ↦ (ε * Real.cos (kx * s + ky * y - freq * t)) • r) Wx x ∧
      HasDerivAt (fun s ↦ (ε * Real.cos (kx * x + ky * s - freq * t)) • r) Wy y ∧
      HasDerivAt (fun s ↦ (ε * Real.cos (kx * x + ky * y - freq * s)) • r) Wt t ∧
      Wt + linEulerMatX ρ₀ u₀ c₀ *ᵥ Wx + linEulerMatY ρ₀ v₀ c₀ *ᵥ Wy = 0 := by
  let θ := kx * x + ky * y - freq * t
  have hargx : HasDerivAt (fun s ↦ kx * s + ky * y - freq * t) kx x := by
    simpa using (((hasDerivAt_id x).const_mul kx).add_const (ky * y)).sub_const (freq * t)
  have hargy : HasDerivAt (fun s ↦ kx * x + ky * s - freq * t) ky y := by
    simpa using ((hasDerivAt_const y (kx * x)).add ((hasDerivAt_id y).const_mul ky)).sub_const
      (freq * t)
  have hargt : HasDerivAt (fun s ↦ kx * x + ky * y - freq * s) (-freq) t := by
    simpa using ((hasDerivAt_id t).const_mul freq).const_sub (kx * x + ky * y)
  have hx : HasDerivAt (fun s ↦ (ε * Real.cos (kx * s + ky * y - freq * t)) • r)
      ((-(ε * kx * Real.sin θ)) • r) x := by
    convert (hargx.cos.const_mul ε).smul_const r using 2; dsimp [θ]; ring
  have hy : HasDerivAt (fun s ↦ (ε * Real.cos (kx * x + ky * s - freq * t)) • r)
      ((-(ε * ky * Real.sin θ)) • r) y := by
    convert (hargy.cos.const_mul ε).smul_const r using 2; dsimp [θ]; ring
  have ht : HasDerivAt (fun s ↦ (ε * Real.cos (kx * x + ky * y - freq * s)) • r)
      ((ε * freq * Real.sin θ) • r) t := by
    convert (hargt.cos.const_mul ε).smul_const r using 2; dsimp [θ]; ring
  refine ⟨(-(ε * kx * Real.sin θ)) • r, (-(ε * ky * Real.sin θ)) • r,
    (ε * freq * Real.sin θ) • r, hx, hy, ht, ?_⟩
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
  have h1 : (-(ε * kx * Real.sin θ)) • (linEulerMatX ρ₀ u₀ c₀ *ᵥ r) +
      (-(ε * ky * Real.sin θ)) • (linEulerMatY ρ₀ v₀ c₀ *ᵥ r) =
      -((ε * Real.sin θ) • (linEulerDirMat ρ₀ u₀ v₀ c₀ kx ky *ᵥ r)) := by
    rw [linEulerDirMat_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, smul_add]
    ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  calc (ε * freq * Real.sin θ) • r + (-(ε * kx * Real.sin θ)) • (linEulerMatX ρ₀ u₀ c₀ *ᵥ r) +
          (-(ε * ky * Real.sin θ)) • (linEulerMatY ρ₀ v₀ c₀ *ᵥ r)
      = (ε * Real.sin θ) • (freq • r) + ((-(ε * kx * Real.sin θ)) • (linEulerMatX ρ₀ u₀ c₀ *ᵥ r) +
          (-(ε * ky * Real.sin θ)) • (linEulerMatY ρ₀ v₀ c₀ *ᵥ r)) := by
        rw [add_assoc, smul_smul]; congr 2; ring
    _ = (ε * Real.sin θ) • (freq • r) -
          (ε * Real.sin θ) • (linEulerDirMat ρ₀ u₀ v₀ c₀ kx ky *ᵥ r) :=
        by rw [h1, sub_eq_add_neg]
    _ = 0 := by rw [heig, sub_self]

/-- Exact four-mode mixed wave packet solution of the frozen linearized 2D primitive Euler system
around background state `W₀ = ![ρ₀, u₀, v₀, p₀]` with sound speed `c₀` (Sec. 4.2, L1134–1145):
$W_{\mathrm{ex}}(x, y, t) = W_0
+ \epsilon_e r_e \cos(k_1 \cdot x - \omega_0(k_1) t)
+ \epsilon_s r_s(k_2) \cos(k_2 \cdot x - \omega_0(k_2) t)
+ \epsilon_+ r_+(k_3) \cos(k_3 \cdot x - [\omega_0(k_3) + c_0 |k_3|] t)
+ \epsilon_- r_-(k_4) \cos(k_4 \cdot x - [\omega_0(k_4) - c_0 |k_4|] t)$. -/
def mixedWavePacketExact (W₀ : Fin 4 → ℝ) (c₀ εe εs εp εm : ℝ)
    (k₁x k₁y k₂x k₂y k₃x k₃y k₄x k₄y x y t : ℝ) : Fin 4 → ℝ :=
  W₀ +
    (εe * Real.cos (k₁x * x + k₁y * y - convectiveFreq (W₀ 1) (W₀ 2) k₁x k₁y * t)) •
      entropyEigenvector +
    (εs * Real.cos (k₂x * x + k₂y * y - convectiveFreq (W₀ 1) (W₀ 2) k₂x k₂y * t)) •
      shearEigenvector k₂x k₂y +
    (εp * Real.cos (k₃x * x + k₃y * y -
        (convectiveFreq (W₀ 1) (W₀ 2) k₃x k₃y + c₀ * waveNorm k₃x k₃y) * t)) •
      acousticEigenvector (W₀ 0) c₀ 1 k₃x k₃y +
    (εm * Real.cos (k₄x * x + k₄y * y -
        (convectiveFreq (W₀ 1) (W₀ 2) k₄x k₄y - c₀ * waveNorm k₄x k₄y) * t)) •
      acousticEigenvector (W₀ 0) c₀ (-1) k₄x k₄y

/-- Definitional equation for `mixedWavePacketExact`. -/
theorem mixedWavePacketExact_def (W₀ : Fin 4 → ℝ) (c₀ εe εs εp εm : ℝ)
    (k₁x k₁y k₂x k₂y k₃x k₃y k₄x k₄y x y t : ℝ) :
    mixedWavePacketExact W₀ c₀ εe εs εp εm k₁x k₁y k₂x k₂y k₃x k₃y k₄x k₄y x y t =
      W₀ +
        (εe * Real.cos (k₁x * x + k₁y * y - convectiveFreq (W₀ 1) (W₀ 2) k₁x k₁y * t)) •
          entropyEigenvector +
        (εs * Real.cos (k₂x * x + k₂y * y - convectiveFreq (W₀ 1) (W₀ 2) k₂x k₂y * t)) •
          shearEigenvector k₂x k₂y +
        (εp * Real.cos (k₃x * x + k₃y * y -
            (convectiveFreq (W₀ 1) (W₀ 2) k₃x k₃y + c₀ * waveNorm k₃x k₃y) * t)) •
          acousticEigenvector (W₀ 0) c₀ 1 k₃x k₃y +
        (εm * Real.cos (k₄x * x + k₄y * y -
            (convectiveFreq (W₀ 1) (W₀ 2) k₄x k₄y - c₀ * waveNorm k₄x k₄y) * t)) •
          acousticEigenvector (W₀ 0) c₀ (-1) k₄x k₄y := by rfl

/-- Zero-amplitude specialization of `mixedWavePacketExact` recovers `W₀`. -/
@[simp, grind =]
theorem mixedWavePacketExact_zero_amp (W₀ : Fin 4 → ℝ) (c₀ : ℝ)
    (k₁x k₁y k₂x k₂y k₃x k₃y k₄x k₄y x y t : ℝ) :
    mixedWavePacketExact W₀ c₀ 0 0 0 0 k₁x k₁y k₂x k₂y k₃x k₃y k₄x k₄y x y t = W₀ := by
  simp [mixedWavePacketExact_def]

/-- **Exact frozen linearized 2D Euler PDE satisfaction of `mixedWavePacketExact`**: whenever
`W₀ 0 ≠ 0`, `c₀ ≠ 0`, `k₃ ≠ 0`, and `k₄ ≠ 0`, the four-mode mixed wave packet satisfies
$\partial_t \bm W + A_x \partial_x \bm W + A_y \partial_y \bm W = 0$ at every
$(x, y, t) \in \mathbb{R}^3$ (Sec. 4.2, L1131–1146). -/
theorem hasDerivAt_mixedWavePacketExact_linEulerPDE
    {W₀ : Fin 4 → ℝ} {c₀ : ℝ} (hρ : W₀ 0 ≠ 0) (hc : c₀ ≠ 0)
    (εe εs εp εm k₁x k₁y k₂x k₂y : ℝ)
    {k₃x k₃y k₄x k₄y : ℝ} (hk₃ : k₃x ≠ 0 ∨ k₃y ≠ 0) (hk₄ : k₄x ≠ 0 ∨ k₄y ≠ 0)
    (x y t : ℝ) :
    ∃ Wx Wy Wt : Fin 4 → ℝ,
      HasDerivAt (fun s ↦ mixedWavePacketExact W₀ c₀ εe εs εp εm
        k₁x k₁y k₂x k₂y k₃x k₃y k₄x k₄y s y t) Wx x ∧
      HasDerivAt (fun s ↦ mixedWavePacketExact W₀ c₀ εe εs εp εm
        k₁x k₁y k₂x k₂y k₃x k₃y k₄x k₄y x s t) Wy y ∧
      HasDerivAt (fun s ↦ mixedWavePacketExact W₀ c₀ εe εs εp εm
        k₁x k₁y k₂x k₂y k₃x k₃y k₄x k₄y x y s) Wt t ∧
      Wt + linEulerMatX (W₀ 0) (W₀ 1) c₀ *ᵥ Wx +
        linEulerMatY (W₀ 0) (W₀ 2) c₀ *ᵥ Wy = 0 := by
  have he1 : linEulerDirMat (W₀ 0) (W₀ 1) (W₀ 2) c₀ k₁x k₁y *ᵥ entropyEigenvector =
      convectiveFreq (W₀ 1) (W₀ 2) k₁x k₁y • entropyEigenvector := by
    rw [convectiveFreq_def]; exact linEulerDirMat_mulVec_entropy _ _ _ _ _ _
  have he2 : linEulerDirMat (W₀ 0) (W₀ 1) (W₀ 2) c₀ k₂x k₂y *ᵥ shearEigenvector k₂x k₂y =
      convectiveFreq (W₀ 1) (W₀ 2) k₂x k₂y • shearEigenvector k₂x k₂y := by
    rw [convectiveFreq_def]; exact linEulerDirMat_mulVec_shear _ _ _ _ _ _
  have he3 : linEulerDirMat (W₀ 0) (W₀ 1) (W₀ 2) c₀ k₃x k₃y *ᵥ
      acousticEigenvector (W₀ 0) c₀ 1 k₃x k₃y =
      (convectiveFreq (W₀ 1) (W₀ 2) k₃x k₃y + c₀ * waveNorm k₃x k₃y) •
        acousticEigenvector (W₀ 0) c₀ 1 k₃x k₃y := by
    have h := linEulerDirMat_mulVec_acoustic (u₀ := W₀ 1) (v₀ := W₀ 2)
      hk₃ hρ hc (by norm_num : (1 : ℝ) ^ 2 = 1)
    rw [convectiveFreq_def]; convert h using 2; ring
  have he4 : linEulerDirMat (W₀ 0) (W₀ 1) (W₀ 2) c₀ k₄x k₄y *ᵥ
      acousticEigenvector (W₀ 0) c₀ (-1) k₄x k₄y =
      (convectiveFreq (W₀ 1) (W₀ 2) k₄x k₄y - c₀ * waveNorm k₄x k₄y) •
        acousticEigenvector (W₀ 0) c₀ (-1) k₄x k₄y := by
    have h := linEulerDirMat_mulVec_acoustic (u₀ := W₀ 1) (v₀ := W₀ 2)
      hk₄ hρ hc (by norm_num : (-1 : ℝ) ^ 2 = 1)
    rw [convectiveFreq_def]; convert h using 2; ring
  rcases hasDerivAt_cosine_planeWave_linEulerPDE εe he1 x y t with
    ⟨Wx1, Wy1, Wt1, hx1, hy1, ht1, hpde1⟩
  rcases hasDerivAt_cosine_planeWave_linEulerPDE εs he2 x y t with
    ⟨Wx2, Wy2, Wt2, hx2, hy2, ht2, hpde2⟩
  rcases hasDerivAt_cosine_planeWave_linEulerPDE εp he3 x y t with
    ⟨Wx3, Wy3, Wt3, hx3, hy3, ht3, hpde3⟩
  rcases hasDerivAt_cosine_planeWave_linEulerPDE εm he4 x y t with
    ⟨Wx4, Wy4, Wt4, hx4, hy4, ht4, hpde4⟩
  refine ⟨0 + Wx1 + Wx2 + Wx3 + Wx4, 0 + Wy1 + Wy2 + Wy3 + Wy4,
    0 + Wt1 + Wt2 + Wt3 + Wt4,
    ((((hasDerivAt_const x W₀).add hx1).add hx2).add hx3).add hx4,
    ((((hasDerivAt_const y W₀).add hy1).add hy2).add hy3).add hy4,
    ((((hasDerivAt_const t W₀).add ht1).add ht2).add ht3).add ht4, ?_⟩
  simp only [zero_add, Matrix.mulVec_add]
  calc (Wt1 + Wt2 + Wt3 + Wt4) +
        (linEulerMatX (W₀ 0) (W₀ 1) c₀ *ᵥ Wx1 + linEulerMatX (W₀ 0) (W₀ 1) c₀ *ᵥ Wx2 +
          linEulerMatX (W₀ 0) (W₀ 1) c₀ *ᵥ Wx3 + linEulerMatX (W₀ 0) (W₀ 1) c₀ *ᵥ Wx4) +
        (linEulerMatY (W₀ 0) (W₀ 2) c₀ *ᵥ Wy1 + linEulerMatY (W₀ 0) (W₀ 2) c₀ *ᵥ Wy2 +
          linEulerMatY (W₀ 0) (W₀ 2) c₀ *ᵥ Wy3 + linEulerMatY (W₀ 0) (W₀ 2) c₀ *ᵥ Wy4)
      = (Wt1 + linEulerMatX (W₀ 0) (W₀ 1) c₀ *ᵥ Wx1 + linEulerMatY (W₀ 0) (W₀ 2) c₀ *ᵥ Wy1) +
        (Wt2 + linEulerMatX (W₀ 0) (W₀ 1) c₀ *ᵥ Wx2 + linEulerMatY (W₀ 0) (W₀ 2) c₀ *ᵥ Wy2) +
        (Wt3 + linEulerMatX (W₀ 0) (W₀ 1) c₀ *ᵥ Wx3 + linEulerMatY (W₀ 0) (W₀ 2) c₀ *ᵥ Wy3) +
        (Wt4 + linEulerMatX (W₀ 0) (W₀ 1) c₀ *ᵥ Wx4 + linEulerMatY (W₀ 0) (W₀ 2) c₀ *ᵥ Wy4) := by
        abel
    _ = 0 := by rw [hpde1, hpde2, hpde3, hpde4]; simp

/-- Bridge to `IsFrozenLinEulerSol`: `mixedWavePacketExact` is a classical solution of the frozen
linearized 2D primitive Euler system on $\mathbb{R}^3$. -/
theorem isFrozenLinEulerSol_mixedWavePacketExact
    {W₀ : Fin 4 → ℝ} {c₀ : ℝ} (hρ : W₀ 0 ≠ 0) (hc : c₀ ≠ 0)
    (εe εs εp εm k₁x k₁y k₂x k₂y : ℝ)
    {k₃x k₃y k₄x k₄y : ℝ} (hk₃ : k₃x ≠ 0 ∨ k₃y ≠ 0) (hk₄ : k₄x ≠ 0 ∨ k₄y ≠ 0) :
    IsFrozenLinEulerSol (W₀ 0) (W₀ 1) (W₀ 2) c₀
      (mixedWavePacketExact W₀ c₀ εe εs εp εm k₁x k₁y k₂x k₂y k₃x k₃y k₄x k₄y) := by
  rw [isFrozenLinEulerSol_def]
  exact hasDerivAt_mixedWavePacketExact_linEulerPDE hρ hc εe εs εp εm k₁x k₁y k₂x k₂y hk₃ hk₄

/-- Pointwise `deriv` equation form of `hasDerivAt_mixedWavePacketExact_linEulerPDE`. -/
theorem deriv_mixedWavePacketExact_linEulerPDE
    {W₀ : Fin 4 → ℝ} {c₀ : ℝ} (hρ : W₀ 0 ≠ 0) (hc : c₀ ≠ 0)
    (εe εs εp εm k₁x k₁y k₂x k₂y : ℝ)
    {k₃x k₃y k₄x k₄y : ℝ} (hk₃ : k₃x ≠ 0 ∨ k₃y ≠ 0) (hk₄ : k₄x ≠ 0 ∨ k₄y ≠ 0)
    (x y t : ℝ) :
    deriv (fun s ↦ mixedWavePacketExact W₀ c₀ εe εs εp εm
      k₁x k₁y k₂x k₂y k₃x k₃y k₄x k₄y x y s) t +
    linEulerMatX (W₀ 0) (W₀ 1) c₀ *ᵥ
      deriv (fun s ↦ mixedWavePacketExact W₀ c₀ εe εs εp εm
        k₁x k₁y k₂x k₂y k₃x k₃y k₄x k₄y s y t) x +
    linEulerMatY (W₀ 0) (W₀ 2) c₀ *ᵥ
      deriv (fun s ↦ mixedWavePacketExact W₀ c₀ εe εs εp εm
        k₁x k₁y k₂x k₂y k₃x k₃y k₄x k₄y x s t) y = 0 := by
  rcases hasDerivAt_mixedWavePacketExact_linEulerPDE hρ hc εe εs εp εm k₁x k₁y k₂x k₂y
    hk₃ hk₄ x y t with ⟨Wx, Wy, Wt, hx, hy, ht, hpde⟩
  rw [ht.deriv, hx.deriv, hy.deriv]
  exact hpde

/-- Benchmark mixed wave packet of Section 4.2 (L1119–1124) on $[0, 1]^2$ with wavevectors
$k_1 = 2\pi(1, 2)$, $k_2 = 2\pi(2, 1)$, $k_3 = 2\pi(3, 2)$, $k_4 = 2\pi(2, 3)$ and common mode
amplitude `ε` (e.g. $\epsilon = 10^{-6}$). -/
def mixedWavePacketBenchmark (W₀ : Fin 4 → ℝ) (c₀ ε x y t : ℝ) : Fin 4 → ℝ :=
  mixedWavePacketExact W₀ c₀ ε ε ε ε (2 * Real.pi * 1) (2 * Real.pi * 2)
    (2 * Real.pi * 2) (2 * Real.pi * 1) (2 * Real.pi * 3) (2 * Real.pi * 2)
    (2 * Real.pi * 2) (2 * Real.pi * 3) x y t

/-- Definitional equation for `mixedWavePacketBenchmark`. -/
theorem mixedWavePacketBenchmark_def (W₀ : Fin 4 → ℝ) (c₀ ε x y t : ℝ) :
    mixedWavePacketBenchmark W₀ c₀ ε x y t =
      mixedWavePacketExact W₀ c₀ ε ε ε ε (2 * Real.pi * 1) (2 * Real.pi * 2)
        (2 * Real.pi * 2) (2 * Real.pi * 1) (2 * Real.pi * 3) (2 * Real.pi * 2)
        (2 * Real.pi * 2) (2 * Real.pi * 3) x y t := by rfl

/-- `mixedWavePacketBenchmark` satisfies the frozen linearized 2D primitive Euler PDE everywhere
on $\mathbb{R}^3$ whenever `W₀ 0 ≠ 0` and `c₀ ≠ 0`. -/
theorem hasDerivAt_mixedWavePacketBenchmark_linEulerPDE
    {W₀ : Fin 4 → ℝ} {c₀ : ℝ} (hρ : W₀ 0 ≠ 0) (hc : c₀ ≠ 0) (ε x y t : ℝ) :
    ∃ Wx Wy Wt : Fin 4 → ℝ,
      HasDerivAt (fun s ↦ mixedWavePacketBenchmark W₀ c₀ ε s y t) Wx x ∧
      HasDerivAt (fun s ↦ mixedWavePacketBenchmark W₀ c₀ ε x s t) Wy y ∧
      HasDerivAt (fun s ↦ mixedWavePacketBenchmark W₀ c₀ ε x y s) Wt t ∧
      Wt + linEulerMatX (W₀ 0) (W₀ 1) c₀ *ᵥ Wx + linEulerMatY (W₀ 0) (W₀ 2) c₀ *ᵥ Wy = 0 :=
  hasDerivAt_mixedWavePacketExact_linEulerPDE hρ hc ε ε ε ε _ _ _ _
    (Or.inl (by positivity)) (Or.inl (by positivity)) x y t

/-- `mixedWavePacketBenchmark` satisfies `IsFrozenLinEulerSol` whenever `W₀ 0 ≠ 0` and `c₀ ≠ 0`. -/
theorem isFrozenLinEulerSol_mixedWavePacketBenchmark
    {W₀ : Fin 4 → ℝ} {c₀ : ℝ} (hρ : W₀ 0 ≠ 0) (hc : c₀ ≠ 0) (ε : ℝ) :
    IsFrozenLinEulerSol (W₀ 0) (W₀ 1) (W₀ 2) c₀ (mixedWavePacketBenchmark W₀ c₀ ε) := by
  rw [isFrozenLinEulerSol_def]
  exact hasDerivAt_mixedWavePacketBenchmark_linEulerPDE hρ hc ε

private lemma cos_two_pi_int_wave_shift (a b m n : ℤ) (x y θ₀ : ℝ) :
    Real.cos ((2 * Real.pi * (a : ℝ)) * (x + (m : ℝ)) +
        (2 * Real.pi * (b : ℝ)) * (y + (n : ℝ)) - θ₀) =
      Real.cos ((2 * Real.pi * (a : ℝ)) * x + (2 * Real.pi * (b : ℝ)) * y - θ₀) := by
  have hshift : (2 * Real.pi * (a : ℝ)) * (x + (m : ℝ)) +
      (2 * Real.pi * (b : ℝ)) * (y + (n : ℝ)) - θ₀ =
      ((2 * Real.pi * (a : ℝ)) * x + (2 * Real.pi * (b : ℝ)) * y - θ₀) +
        ((a * m + b * n : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [hshift, Real.cos_add_int_mul_two_pi]

/-- Exact $\mathbb{Z}^2$-lattice spatial periodicity of `mixedWavePacketBenchmark` on $[0, 1]^2$. -/
theorem mixedWavePacketBenchmark_periodic_int (W₀ : Fin 4 → ℝ) (c₀ ε x y t : ℝ) (m n : ℤ) :
    mixedWavePacketBenchmark W₀ c₀ ε (x + (m : ℝ)) (y + (n : ℝ)) t =
      mixedWavePacketBenchmark W₀ c₀ ε x y t := by
  rw [mixedWavePacketBenchmark_def, mixedWavePacketBenchmark_def,
    mixedWavePacketExact_def, mixedWavePacketExact_def]
  have h1 := cos_two_pi_int_wave_shift 1 2 m n x y
    (convectiveFreq (W₀ 1) (W₀ 2) (2 * Real.pi * 1) (2 * Real.pi * 2) * t)
  have h2 := cos_two_pi_int_wave_shift 2 1 m n x y
    (convectiveFreq (W₀ 1) (W₀ 2) (2 * Real.pi * 2) (2 * Real.pi * 1) * t)
  have h3 := cos_two_pi_int_wave_shift 3 2 m n x y
    ((convectiveFreq (W₀ 1) (W₀ 2) (2 * Real.pi * 3) (2 * Real.pi * 2) +
      c₀ * waveNorm (2 * Real.pi * 3) (2 * Real.pi * 2)) * t)
  have h4 := cos_two_pi_int_wave_shift 2 3 m n x y
    ((convectiveFreq (W₀ 1) (W₀ 2) (2 * Real.pi * 2) (2 * Real.pi * 3) -
      c₀ * waveNorm (2 * Real.pi * 2) (2 * Real.pi * 3)) * t)
  norm_cast at h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-- Exact $(1, 1)$-spatial periodicity of `mixedWavePacketBenchmark` along $x$ and $y$ on
$[0, 1]^2$ (Sec. 4.2, L1119–1123). -/
theorem mixedWavePacketBenchmark_periodic_unit (W₀ : Fin 4 → ℝ) (c₀ ε x y t : ℝ) :
    mixedWavePacketBenchmark W₀ c₀ ε (x + 1) y t = mixedWavePacketBenchmark W₀ c₀ ε x y t ∧
      mixedWavePacketBenchmark W₀ c₀ ε x (y + 1) t = mixedWavePacketBenchmark W₀ c₀ ε x y t ∧
      mixedWavePacketBenchmark W₀ c₀ ε (x + 1) (y + 1) t =
        mixedWavePacketBenchmark W₀ c₀ ε x y t := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using mixedWavePacketBenchmark_periodic_int W₀ c₀ ε x y t 1 0
  · simpa using mixedWavePacketBenchmark_periodic_int W₀ c₀ ε x y t 0 1
  · simpa using mixedWavePacketBenchmark_periodic_int W₀ c₀ ε x y t 1 1

end EigenmodesAndMixedWavePacket

/-! ### 2. Transported $Q_2$ Point-Update Diagnostic Error Decomposition and $O(h^3)$ Bound -/

section TransportedQ2Diagnostic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact algebraic decomposition of the transported $Q_2$ point-update diagnostic error into
state-interpolation error plus acoustic-increment interpolation error at $(x_f, y_f)$
(Sec. 4.2, L1334–1350). -/
theorem q2CellReconstruct_transported_diagnostic_decomp
    (w Δ : ℝ → ℝ → E) (xc yc h xf yf : ℝ) :
    (q2CellReconstruct w xc yc h h xf yf + q2CellReconstruct Δ xc yc h h xf yf) -
        (w xf yf + Δ xf yf) =
      (q2CellReconstruct w xc yc h h xf yf - w xf yf) +
        (q2CellReconstruct Δ xc yc h h xf yf - Δ xf yf) := by abel

/-- Equivalence between separate $Q_2$ reconstructions $R_h \bm w + R_h \Delta$ and single $Q_2$
reconstruction of the sum $\bm w + \Delta$ at $(x_f, y_f)$. -/
theorem q2CellReconstruct_transported_diagnostic_eq_add
    (w Δ : ℝ → ℝ → E) (xc yc h xf yf : ℝ) :
    q2CellReconstruct w xc yc h h xf yf + q2CellReconstruct Δ xc yc h h xf yf =
      q2CellReconstruct (fun x y ↦ w x y + Δ x y) xc yc h h xf yf :=
  (q2CellReconstruct_add w Δ xc yc h h xf yf).symm

/-- **Quantitative $O(h^3) + O(\Delta t\,h^3)$ transported $Q_2$ diagnostic error bound**
(Sec. 4.2, L1352–1375). -/
theorem norm_q2CellReconstruct_transported_diagnostic_le
    {xc yc h dt Mwx Mwy MΔx MΔy xf yf : ℝ} (hh : 0 < h) {w Δ : ℝ → ℝ → E}
    (hxf : xf ∈ Set.Icc (xc - h / 2) (xc + h / 2)) (hyf : yf ∈ Set.Icc (yc - h / 2) (yc + h / 2))
    (hwx : ContDiffOn ℝ 3 (fun t ↦ w t yf) (Set.Icc (xc - h / 2) (xc + h / 2)))
    (hMwx : ∀ t ∈ Set.Icc (xc - h / 2) (xc + h / 2),
      ‖iteratedDerivWithin 3 (fun u ↦ w u yf) (Set.Icc (xc - h / 2) (xc + h / 2)) t‖ ≤ Mwx)
    (hwy : ∀ a : Fin 3, ContDiffOn ℝ 3 (fun s ↦ w (xc + nodeRef a * (h / 2)) s)
      (Set.Icc (yc - h / 2) (yc + h / 2)))
    (hMwy : ∀ a : Fin 3, ∀ s ∈ Set.Icc (yc - h / 2) (yc + h / 2),
      ‖iteratedDerivWithin 3 (fun v ↦ w (xc + nodeRef a * (h / 2)) v)
        (Set.Icc (yc - h / 2) (yc + h / 2)) s‖ ≤ Mwy)
    (hΔx : ContDiffOn ℝ 3 (fun t ↦ Δ t yf) (Set.Icc (xc - h / 2) (xc + h / 2)))
    (hMΔx : ∀ t ∈ Set.Icc (xc - h / 2) (xc + h / 2),
      ‖iteratedDerivWithin 3 (fun u ↦ Δ u yf) (Set.Icc (xc - h / 2) (xc + h / 2)) t‖ ≤ dt * MΔx)
    (hΔy : ∀ a : Fin 3, ContDiffOn ℝ 3 (fun s ↦ Δ (xc + nodeRef a * (h / 2)) s)
      (Set.Icc (yc - h / 2) (yc + h / 2)))
    (hMΔy : ∀ a : Fin 3, ∀ s ∈ Set.Icc (yc - h / 2) (yc + h / 2),
      ‖iteratedDerivWithin 3 (fun v ↦ Δ (xc + nodeRef a * (h / 2)) v)
        (Set.Icc (yc - h / 2) (yc + h / 2)) s‖ ≤ dt * MΔy) :
    ‖(q2CellReconstruct w xc yc h h xf yf + q2CellReconstruct Δ xc yc h h xf yf) -
        (w xf yf + Δ xf yf)‖ ≤
      (1 / (72 * Real.sqrt 3)) * (Mwx + (5 / 4) * Mwy) * h ^ 3 +
        (1 / (72 * Real.sqrt 3)) * dt * (MΔx + (5 / 4) * MΔy) * h ^ 3 := by
  rw [q2CellReconstruct_transported_diagnostic_decomp]
  have hw_err : ‖q2CellReconstruct w xc yc h h xf yf - w xf yf‖ ≤
      (1 / (72 * Real.sqrt 3)) * (Mwx + (5 / 4) * Mwy) * h ^ 3 := by
    rw [norm_sub_rev]
    exact (norm_sub_q2CellReconstruct_le hh hh hxf hyf hwx hMwx hwy hMwy).trans_eq (by ring)
  have hΔ_err : ‖q2CellReconstruct Δ xc yc h h xf yf - Δ xf yf‖ ≤
      (1 / (72 * Real.sqrt 3)) * dt * (MΔx + (5 / 4) * MΔy) * h ^ 3 := by
    rw [norm_sub_rev]
    exact (norm_sub_q2CellReconstruct_scaled_le hh hh hxf hyf hΔx hMΔx hΔy hMΔy).trans_eq (by ring)
  exact (norm_add_le _ _).trans (add_le_add hw_err hΔ_err)

/-- **Hyperbolic CFL scaling $O(h^3) + O(h^4)$ bound** under $\Delta t = \nu h$
(Sec. 4.2, L1365–1375). -/
theorem norm_q2CellReconstruct_transported_diagnostic_hyperbolic_le
    {xc yc h ν Mwx Mwy MΔx MΔy xf yf : ℝ} (hh : 0 < h) {w Δ : ℝ → ℝ → E}
    (hxf : xf ∈ Set.Icc (xc - h / 2) (xc + h / 2)) (hyf : yf ∈ Set.Icc (yc - h / 2) (yc + h / 2))
    (hwx : ContDiffOn ℝ 3 (fun t ↦ w t yf) (Set.Icc (xc - h / 2) (xc + h / 2)))
    (hMwx : ∀ t ∈ Set.Icc (xc - h / 2) (xc + h / 2),
      ‖iteratedDerivWithin 3 (fun u ↦ w u yf) (Set.Icc (xc - h / 2) (xc + h / 2)) t‖ ≤ Mwx)
    (hwy : ∀ a : Fin 3, ContDiffOn ℝ 3 (fun s ↦ w (xc + nodeRef a * (h / 2)) s)
      (Set.Icc (yc - h / 2) (yc + h / 2)))
    (hMwy : ∀ a : Fin 3, ∀ s ∈ Set.Icc (yc - h / 2) (yc + h / 2),
      ‖iteratedDerivWithin 3 (fun v ↦ w (xc + nodeRef a * (h / 2)) v)
        (Set.Icc (yc - h / 2) (yc + h / 2)) s‖ ≤ Mwy)
    (hΔx : ContDiffOn ℝ 3 (fun t ↦ Δ t yf) (Set.Icc (xc - h / 2) (xc + h / 2)))
    (hMΔx : ∀ t ∈ Set.Icc (xc - h / 2) (xc + h / 2),
      ‖iteratedDerivWithin 3 (fun u ↦ Δ u yf) (Set.Icc (xc - h / 2) (xc + h / 2)) t‖ ≤
        (ν * h) * MΔx)
    (hΔy : ∀ a : Fin 3, ContDiffOn ℝ 3 (fun s ↦ Δ (xc + nodeRef a * (h / 2)) s)
      (Set.Icc (yc - h / 2) (yc + h / 2)))
    (hMΔy : ∀ a : Fin 3, ∀ s ∈ Set.Icc (yc - h / 2) (yc + h / 2),
      ‖iteratedDerivWithin 3 (fun v ↦ Δ (xc + nodeRef a * (h / 2)) v)
        (Set.Icc (yc - h / 2) (yc + h / 2)) s‖ ≤ (ν * h) * MΔy) :
    ‖(q2CellReconstruct w xc yc h h xf yf + q2CellReconstruct Δ xc yc h h xf yf) -
        (w xf yf + Δ xf yf)‖ ≤
      (1 / (72 * Real.sqrt 3)) * (Mwx + (5 / 4) * Mwy) * h ^ 3 +
        (ν / (72 * Real.sqrt 3)) * (MΔx + (5 / 4) * MΔy) * h ^ 4 :=
  (norm_q2CellReconstruct_transported_diagnostic_le hh hxf hyf
    hwx hMwx hwy hMwy hΔx hMΔx hΔy hMΔy).trans_eq (by ring)

/-- **Collapsed third-order $C h^3$ bound** under hyperbolic CFL scaling $\Delta t = \nu h$ on any
mesh range $0 < h \le h_{\max}$ (Sec. 4.2, L1374). -/
theorem norm_q2CellReconstruct_transported_diagnostic_cubic_le
    {xc yc h hMax ν Mwx Mwy MΔx MΔy xf yf : ℝ} (hh : 0 < h) (hhMax : h ≤ hMax)
    {w Δ : ℝ → ℝ → E}
    (hxf : xf ∈ Set.Icc (xc - h / 2) (xc + h / 2)) (hyf : yf ∈ Set.Icc (yc - h / 2) (yc + h / 2))
    (hwx : ContDiffOn ℝ 3 (fun t ↦ w t yf) (Set.Icc (xc - h / 2) (xc + h / 2)))
    (hMwx : ∀ t ∈ Set.Icc (xc - h / 2) (xc + h / 2),
      ‖iteratedDerivWithin 3 (fun u ↦ w u yf) (Set.Icc (xc - h / 2) (xc + h / 2)) t‖ ≤ Mwx)
    (hwy : ∀ a : Fin 3, ContDiffOn ℝ 3 (fun s ↦ w (xc + nodeRef a * (h / 2)) s)
      (Set.Icc (yc - h / 2) (yc + h / 2)))
    (hMwy : ∀ a : Fin 3, ∀ s ∈ Set.Icc (yc - h / 2) (yc + h / 2),
      ‖iteratedDerivWithin 3 (fun v ↦ w (xc + nodeRef a * (h / 2)) v)
        (Set.Icc (yc - h / 2) (yc + h / 2)) s‖ ≤ Mwy)
    (hΔx : ContDiffOn ℝ 3 (fun t ↦ Δ t yf) (Set.Icc (xc - h / 2) (xc + h / 2)))
    (hMΔx : ∀ t ∈ Set.Icc (xc - h / 2) (xc + h / 2),
      ‖iteratedDerivWithin 3 (fun u ↦ Δ u yf) (Set.Icc (xc - h / 2) (xc + h / 2)) t‖ ≤
        (ν * h) * MΔx)
    (hΔy : ∀ a : Fin 3, ContDiffOn ℝ 3 (fun s ↦ Δ (xc + nodeRef a * (h / 2)) s)
      (Set.Icc (yc - h / 2) (yc + h / 2)))
    (hMΔy : ∀ a : Fin 3, ∀ s ∈ Set.Icc (yc - h / 2) (yc + h / 2),
      ‖iteratedDerivWithin 3 (fun v ↦ Δ (xc + nodeRef a * (h / 2)) v)
        (Set.Icc (yc - h / 2) (yc + h / 2)) s‖ ≤ (ν * h) * MΔy) :
    ‖(q2CellReconstruct w xc yc h h xf yf + q2CellReconstruct Δ xc yc h h xf yf) -
        (w xf yf + Δ xf yf)‖ ≤
      ((1 / (72 * Real.sqrt 3)) *
        ((Mwx + (5 / 4) * Mwy) + ν * hMax * (MΔx + (5 / 4) * MΔy))) * h ^ 3 := by
  have h1 := norm_q2CellReconstruct_transported_diagnostic_hyperbolic_le hh hxf hyf
    hwx hMwx hwy hMwy hΔx hMΔx hΔy hMΔy
  have hνΔx : 0 ≤ (ν * h) * MΔx := (norm_nonneg _).trans (hMΔx xf hxf)
  have hνΔy : 0 ≤ (ν * h) * MΔy := (norm_nonneg _).trans (hMΔy 0 yf hyf)
  have hνsum : 0 ≤ ν * (MΔx + (5 / 4) * MΔy) :=
    nonneg_of_mul_nonneg_right (by linarith : 0 ≤ h * (ν * (MΔx + (5 / 4) * MΔy))) hh
  have hpow : ν * (MΔx + (5 / 4) * MΔy) * h ^ 4 ≤ ν * hMax * (MΔx + (5 / 4) * MΔy) * h ^ 3 := by
    rw [show h ^ 4 = h * h ^ 3 by ring]
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hhMax (pow_nonneg hh.le 3)) hνsum
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (1 / (72 * Real.sqrt 3) : ℝ))
  have hstep := add_le_add
    (le_refl ((1 / (72 * Real.sqrt 3)) * (Mwx + (5 / 4) * Mwy) * h ^ 3)) hscaled
  exact (h1.trans_eq (by ring)).trans (hstep.trans_eq (by ring))

end TransportedQ2Diagnostic

end Papers.arxiv_2605_12915

end
