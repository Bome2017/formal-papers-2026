module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Y. Chitov, "Unwithered Majorana
   fermions in the bulk of a quantum chain", arXiv:2607.29615 (v1),
   https://arxiv.org/abs/2607.29615v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29615.DiracObservables
public import Papers.arxiv_2607_29615.FourierBogoliubov
import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Ground-State Phase Diagram, Spin-Rotation Duality, and Appendix Proofs

Ground-state phase diagram and Fig. 1 (`XY_Phase_Diag.pdf`), exact $\gamma \leftrightarrow -\gamma$
($m_x \leftrightarrow m_y$) unitary spin-rotation duality, isotropic $z$-string plateau, and
Appendix A–B results of Gennady Y. Chitov, *"Unwithered Majorana fermions in the bulk of a quantum
chain"* (`arXiv:2607.29615v1`), proved under standard Lean axioms.

## Source correspondence

- `Bulk-Majorana-DL.tex` (`arXiv:2607.29615v1`): Fig. 1
  (`XY_Phase_Diag.pdf`, lines 151, 159–165), Appendix A (`\label{Pi3Tr}`, lines 439–446, 475),
  spin duality (lines 151, 375, 456), and Appendix B
  (`\label{MajGFmnL}`, lines 683, 701–705).

## Formalization Notes

- `Bulk-Majorana-DL.tex:375` claims $\gamma < 0$ results follow via $a_n \leftrightarrow i b_n$.
  Since $(i b_n)^2 = -I$ and $i b_n$ is skew-adjoint, that exchange breaks the Majorana algebra;
  unitary spin rotation `spinZQuarterTurnOp` instead maps $(a_n, b_n) \mapsto (b_n, -a_n)$.
- `Bulk-Majorana-DL.tex:439-445` (`\eqref{Pi3Tr}`) describes $\hat\pi_3$ as a unitary Hermitian
  operator and writes $\hat\pi_3 \sigma_n^\alpha \hat\pi_3 = -\sigma_n^\alpha$ and
  $\hat\pi_3 H(-h_n)\hat\pi_3 = H(h_n)$. No $\mathbb{C}$-linear involution negates all three Pauli
  matrices (`not_exists_linearMap_unitaryHermitian_negates_pauli`); antiunitary $\hat\pi_3$
  satisfies $\hat\pi_3^2 = (-1)^N I$, so $\hat\pi_3 H(-h_n)\hat\pi_3 = (-1)^N H(h_n)$ (failing for
  odd $N$, while $\hat\pi_3^{-1} = (-1)^N \hat\pi_3$ restores $\hat\pi_3^{-1} H(-h_n)\hat\pi_3 =
  H(h_n)$ for all $N$).
-/

public section
namespace Papers.arxiv_2607_29615
open scoped InnerProductSpace
open QuantumInformation

section PhaseDiagram

/-- Field-reversal spectrum symmetry: $k \mapsto k + \pi$ sends $h \mapsto -h$ in $|D(k)|^2$. -/
theorem normSq_xyDispersionSymbol_neg_field_shift (γ h k : ℝ) :
    Complex.normSq (xyDispersionSymbol γ (-h) (k + Real.pi)) =
      Complex.normSq (xyDispersionSymbol γ h k) := by
  simp only [normSq_xyDispersionSymbol, Real.cos_add_pi, Real.sin_add_pi]; ring

/-- Exact gapless phase boundaries of Fig. 1: $D_{\gamma, h}(k) = 0$ iff $(h = 1 \land \cos k =
-1)$, $(h = -1 \land \cos k = 1)$, or $(\gamma = 0 \land |h| \le 1 \land \cos k = -h)$. -/
theorem xyDispersionSymbol_eq_zero_iff (γ h k : ℝ) :
    xyDispersionSymbol γ h k = 0 ↔ (h = 1 ∧ Real.cos k = -1) ∨
      (h = -1 ∧ Real.cos k = 1) ∨ (γ = 0 ∧ |h| ≤ 1 ∧ Real.cos k = -h) := by
  rw [← Complex.normSq_eq_zero, normSq_xyDispersionSymbol]; have hsc := Real.sin_sq_add_cos_sq k
  refine ⟨fun hsum ↦ ?_, fun h0 ↦ ?_⟩
  · have hcos : Real.cos k = -h := by nlinarith [sq_nonneg (γ * Real.sin k)]
    rcases mul_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith : (γ * Real.sin k) ^ 2 = 0)) with
      rfl | _
    · exact Or.inr (Or.inr ⟨rfl, abs_le.mpr
        ⟨by linarith [Real.cos_le_one k], by linarith [Real.neg_one_le_cos k]⟩, hcos⟩)
    · rcases sq_eq_one_iff.mp (by nlinarith : Real.cos k ^ 2 = 1) with hc | hc <;>
        [exact Or.inr (Or.inl ⟨by linarith, hc⟩); exact Or.inl ⟨by linarith, hc⟩]
  · rcases h0 with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, _, hc⟩ <;> rw [hc] at hsc ⊢ <;> nlinarith

/-- Fermi wave number on the isotropic critical segment: $D_{0, h}(\arccos(-h)) = 0$. -/
theorem fermiWaveNumber_cos {h : ℝ} (hh : |h| ≤ 1) :
    xyDispersionSymbol 0 h (Real.arccos (-h)) = 0 := by
  obtain ⟨_, _⟩ := abs_le.mp hh; exact (xyDispersionSymbol_eq_zero_iff 0 h _).mpr
    (Or.inr (Or.inr ⟨rfl, hh, Real.cos_arccos (by linarith) (by linarith)⟩))

/-- Critical boundary existence (Fig. 1): $\exists k,\, D_{\gamma, h}(k) = 0$ iff
$h = \pm 1$ or $\gamma = 0 \land |h| \le 1$. -/
theorem exists_xyDispersionSymbol_eq_zero_iff (γ h : ℝ) :
    (∃ k : ℝ, xyDispersionSymbol γ h k = 0) ↔ h = 1 ∨ h = -1 ∨ (γ = 0 ∧ |h| ≤ 1) := by
  refine ⟨fun ⟨k, hk⟩ ↦ by rcases (xyDispersionSymbol_eq_zero_iff γ h k).mp hk with _ | _ | _ <;>
    tauto, ?_⟩
  rintro (rfl | rfl | ⟨rfl, hle⟩)
  · exact ⟨Real.pi, (xyDispersionSymbol_eq_zero_iff γ 1 _).mpr (Or.inl ⟨rfl, Real.cos_pi⟩)⟩
  · exact ⟨0, (xyDispersionSymbol_eq_zero_iff γ (-1) 0).mpr (Or.inr (Or.inl ⟨rfl, Real.cos_zero⟩))⟩
  · exact ⟨_, fermiWaveNumber_cos hle⟩

/-- Spectral gap lower bound in `P`: $(|h| - 1)^2 \le |D_{\gamma, h}(k)|^2$ for $|h| > 1$. -/
theorem le_normSq_xyDispersionSymbol_of_one_lt_abs {γ h : ℝ} (hh : 1 < |h|) (k : ℝ) :
    (|h| - 1) ^ 2 ≤ Complex.normSq (xyDispersionSymbol γ h k) := by
  rw [normSq_xyDispersionSymbol, ← sq_abs (h + Real.cos k)]
  have ht : |h| ≤ |h + Real.cos k| + |Real.cos k| := by
    simpa using abs_add_le (h + Real.cos k) (-Real.cos k)
  nlinarith [sq_nonneg (γ * Real.sin k), Real.abs_cos_le_one k, show 0 ≤ |h| - 1 by linarith]

/-- Positive spectral gap in `P`: $|D_{\gamma, h}(k)|^2 > 0$ for $|h| > 1$. -/
theorem normSq_xyDispersionSymbol_pos_polarized {γ h : ℝ} (hh : 1 < |h|) (k : ℝ) :
    0 < Complex.normSq (xyDispersionSymbol γ h k) :=
  lt_of_lt_of_le (sq_pos_of_pos (by linarith)) (le_normSq_xyDispersionSymbol_of_one_lt_abs hh k)

private lemma normSq_xyDispersionSymbol_pos_of_abs_lt_one_ne_zero {γ h : ℝ} (hh : |h| < 1)
    (hγ : γ ≠ 0) (k : ℝ) : 0 < Complex.normSq (xyDispersionSymbol γ h k) :=
  Complex.normSq_pos.mpr fun h0 ↦ by rcases (xyDispersionSymbol_eq_zero_iff γ h k).mp h0 with
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _, _⟩ <;> simp_all

/-- Positive spectral gap in `FM-m_x`: $|D_{\gamma, h}(k)|^2 > 0$ for $|h| < 1$, $\gamma > 0$. -/
theorem normSq_xyDispersionSymbol_pos_fmX {γ h : ℝ} (hh : |h| < 1) (hγ : 0 < γ) (k : ℝ) :
    0 < Complex.normSq (xyDispersionSymbol γ h k) :=
  normSq_xyDispersionSymbol_pos_of_abs_lt_one_ne_zero hh hγ.ne' k

/-- Positive spectral gap in `FM-m_y`: $|D_{\gamma, h}(k)|^2 > 0$ for $|h| < 1$, $\gamma < 0$. -/
theorem normSq_xyDispersionSymbol_pos_fmY {γ h : ℝ} (hh : |h| < 1) (hγ : γ < 0) (k : ℝ) :
    0 < Complex.normSq (xyDispersionSymbol γ h k) :=
  normSq_xyDispersionSymbol_pos_of_abs_lt_one_ne_zero hh hγ.ne k

/-- Disorder-circle critical intersection (Fig. 1): $\gamma^2 + h^2 = 1$ meets
$\gamma = 0 \land |h| \le 1$ at $(0, \pm 1)$. -/
theorem disorderCircle_inter_critical_line (γ h : ℝ) :
    (γ ^ 2 + h ^ 2 = 1 ∧ γ = 0 ∧ |h| ≤ 1) ↔ (γ = 0 ∧ (h = 1 ∨ h = -1)) :=
  ⟨fun ⟨hdl, hγ, _⟩ ↦ by subst hγ; exact ⟨rfl, sq_eq_one_iff.mp (by linarith)⟩,
    fun ⟨hγ, h1⟩ ↦ by subst hγ; rcases h1 with rfl | rfl <;> norm_num⟩

end PhaseDiagram

section InhomogeneousAndFermionNumber

/-- Open-boundary spin-$1/2$ $XY$ chain Hamiltonian with coupling $J$, anisotropy $\gamma$, and
site-dependent field $h : \mathrm{Fin}\,N \to \mathbb{R}$ (`\eqref{XYHam}`, `\eqref{Pi3Tr}`). -/
noncomputable def xySpinHamiltonianInhomogOpen {N : ℕ} (J γ : ℝ) (h : Fin N → ℝ) :
    QubitSpace N →ₗ[ℂ] QubitSpace N :=
  (∑ k : Fin (N - 1), -((J * (1 + γ) / 4 : ℂ) • (pauliXOp ⟨k.1, by omega⟩ ∘ₗ
    pauliXOp ⟨k.1 + 1, by omega⟩) + (J * (1 - γ) / 4 : ℂ) • (pauliYOp ⟨k.1, by omega⟩ ∘ₗ
    pauliYOp ⟨k.1 + 1, by omega⟩))) - ∑ i : Fin N, ((h i / 2 : ℂ) • pauliZOp i)

/-- Definitional expansion of `xySpinHamiltonianInhomogOpen`. -/
lemma xySpinHamiltonianInhomogOpen_def {N : ℕ} (J γ : ℝ) (h : Fin N → ℝ) :
    xySpinHamiltonianInhomogOpen (N := N) J γ h = (∑ k : Fin (N - 1), -((J * (1 + γ) / 4 : ℂ) •
      (pauliXOp ⟨k.1, by omega⟩ ∘ₗ pauliXOp ⟨k.1 + 1, by omega⟩) + (J * (1 - γ) / 4 : ℂ) •
      (pauliYOp ⟨k.1, by omega⟩ ∘ₗ pauliYOp ⟨k.1 + 1, by omega⟩))) -
      ∑ i : Fin N, ((h i / 2 : ℂ) • pauliZOp i) := by dsimp only [xySpinHamiltonianInhomogOpen]

/-- Specialization of `xySpinHamiltonianInhomogOpen` to $J = 1$ and uniform field. -/
lemma xySpinHamiltonianInhomogOpen_one_const {N : ℕ} (γ h : ℝ) :
    xySpinHamiltonianInhomogOpen (N := N) 1 γ (fun _ ↦ h) = xySpinHamiltonianOpen (N := N) γ h := by
  rw [xySpinHamiltonianInhomogOpen_def, xySpinHamiltonianOpen_def]; simp [Complex.ofReal_one]

/-- Identification of `xySpinHamiltonianInhomogOpen` with `xySpinHamiltonianGeneralOpen` at
uniform unit hoppings $t_k = 1$. -/
lemma xySpinHamiltonianInhomogOpen_eq_general {N : ℕ} (J γ : ℝ) (h : Fin N → ℝ) :
    xySpinHamiltonianInhomogOpen (N := N) J γ h =
      xySpinHamiltonianGeneralOpen (N := N) J (fun _ ↦ 1) γ h := by
  rw [xySpinHamiltonianInhomogOpen_def, xySpinHamiltonianGeneralOpen_def]; simp

/-- Hermiticity (`IsSymmetric`) of `xySpinHamiltonianInhomogOpen`. -/
theorem isSymmetric_xySpinHamiltonianInhomogOpen {N : ℕ} (J γ : ℝ) (h : Fin N → ℝ) :
    (xySpinHamiltonianInhomogOpen (N := N) J γ h).IsSymmetric := by
  rw [xySpinHamiltonianInhomogOpen_eq_general]
  exact isSymmetric_xySpinHamiltonianGeneralOpen J (fun _ ↦ 1) γ h

/-- **Inhomogeneous Open Spin–Dirac Equivalence (`\eqref{XYFermi}`)**:
`xySpinHamiltonianInhomogOpen J γ h = xyDiracHamiltonianGeneralOpen J (fun _ ↦ 1) γ h`. -/
theorem xySpinHamiltonianInhomogOpen_eq_xyDiracHamiltonianGeneralOpen {N : ℕ} (J γ : ℝ)
    (h : Fin N → ℝ) :
    xySpinHamiltonianInhomogOpen (N := N) J γ h =
      xyDiracHamiltonianGeneralOpen (N := N) J (fun _ ↦ 1) γ h := by
  rw [xySpinHamiltonianInhomogOpen_eq_general]
  exact xySpinHamiltonianGeneralOpen_eq_xyDiracHamiltonianGeneralOpen J (fun _ ↦ 1) γ h

private lemma properInversionOp_smul {N : ℕ} (c : ℂ) (ψ : QubitSpace N) :
    properInversionOp N (c • ψ) = (starRingEnd ℂ c) • properInversionOp N ψ := by
  rw [properInversionOp_def]; simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.coe_restrictScalars, ← LinearMap.map_smul]; congr 2; ext x; simp

private lemma properInversionOp_pair_comp {N : ℕ} (A B : QubitSpace N →ₗ[ℂ] QubitSpace N)
    (hA : ∀ φ, properInversionOp N (A (properInversionOp N φ)) = -(((-1 : ℂ) ^ N) • A φ))
    (hB : ∀ φ, properInversionOp N (B (properInversionOp N φ)) = -(((-1 : ℂ) ^ N) • B φ))
    (ψ : QubitSpace N) :
    properInversionOp N ((A ∘ₗ B) (properInversionOp N ψ)) = ((-1 : ℂ) ^ N) • ((A ∘ₗ B) ψ) := by
  have hB' : B (properInversionOp N ψ) = -properInversionOp N (B ψ) := smul_right_injective _
    (pow_ne_zero N (by norm_num) : (-1 : ℂ) ^ N ≠ 0) <| by dsimp only; rw [←
    properInversionOp_apply_properInversionOp N (B (properInversionOp N ψ)), hB, LinearMap.map_neg,
    properInversionOp_smul, map_pow, map_neg, map_one, smul_neg]
  rw [LinearMap.comp_apply, hB', LinearMap.map_neg, LinearMap.map_neg, hA, neg_neg]; rfl

/-- Inhomogeneous transverse-field reversal covariance (`\eqref{Pi3Tr}`):
$\hat\pi_3 H(-h_n) \hat\pi_3 \psi = (-1)^N H(h_n) \psi$. -/
theorem properInversionOp_xySpinHamiltonianInhomogOpen_neg_field {N : ℕ} (J γ : ℝ)
    (h : Fin N → ℝ) (ψ : QubitSpace N) :
    properInversionOp N (xySpinHamiltonianInhomogOpen (N := N) J γ (-h)
        (properInversionOp N ψ)) =
      ((-1 : ℂ) ^ N) • xySpinHamiltonianInhomogOpen (N := N) J γ h ψ := by
  rw [xySpinHamiltonianInhomogOpen_def, xySpinHamiltonianInhomogOpen_def]
  have hP := fun {A : Fin N → QubitSpace N →ₗ[ℂ] QubitSpace N} (hA : ∀ i φ, properInversionOp N
      (A i (properInversionOp N φ)) = -(((-1 : ℂ) ^ N) • A i φ)) i j ↦
    properInversionOp_pair_comp (A i) (A j) (hA i) (hA j)
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.neg_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Pi.neg_apply, map_sub, map_sum, map_neg, map_add,
    properInversionOp_smul, hP (properInversionOp_pauliXOp_properInversionOp (N := N)),
    hP (properInversionOp_pauliYOp_properInversionOp (N := N)),
    properInversionOp_pauliZOp_properInversionOp, smul_sub, smul_add, smul_neg, Finset.smul_sum,
    map_div₀, map_mul, map_one, map_ofNat, Complex.conj_ofReal, Complex.ofReal_neg, neg_div,
    neg_smul, neg_neg]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ ↦ by
    simp_rw [smul_comm _ ((-1 : ℂ) ^ N)]) (Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _)

/-- **Erratum 4 (`\eqref{Pi3Tr}`)**: no $\mathbb{C}$-linear involution $U$ ($U^2 = I$) on
`QubitSpace N` ($N \ge 1$) satisfies $U \sigma_i^\alpha U = -\sigma_i^\alpha$ for all
$\alpha \in \{x, y, z\}$ (`Bulk-Majorana-DL.tex:439-445`); proper inversion $\hat\pi_3$ is
antiunitary (`properInversionOp`). -/
theorem not_exists_linearMap_unitaryHermitian_negates_pauli {N : ℕ} (hN : 1 ≤ N) :
    ¬∃ U : QubitSpace N →ₗ[ℂ] QubitSpace N, U ∘ₗ U = LinearMap.id ∧
      ∀ i : Fin N, U ∘ₗ pauliXOp i ∘ₗ U = -pauliXOp i ∧
        U ∘ₗ pauliYOp i ∘ₗ U = -pauliYOp i ∧ U ∘ₗ pauliZOp i ∘ₗ U = -pauliZOp i := by
  rintro ⟨U, hUU, hneg⟩; let i0 : Fin N := ⟨0, hN⟩; obtain ⟨hX, hY, hZ⟩ := hneg i0
  have hUU' : ∀ φ, U (U φ) = φ := DFunLike.congr_fun hUU
  have hprod : (U ∘ₗ pauliXOp i0 ∘ₗ U) ∘ₗ (U ∘ₗ pauliYOp i0 ∘ₗ U) =
      U ∘ₗ (pauliXOp i0 ∘ₗ pauliYOp i0) ∘ₗ U := by ext ψ; simp only [LinearMap.comp_apply, hUU']
  have hXY : (-pauliXOp i0) ∘ₗ (-pauliYOp i0) = -(Complex.I • pauliZOp i0) := by
    rw [← hX, ← hY, hprod, pauliXOp_comp_pauliYOp_same, LinearMap.smul_comp, LinearMap.comp_smul,
      hZ, smul_neg]
  rw [LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, pauliXOp_comp_pauliYOp_same] at hXY
  have heval := congr_arg (fun T : QubitSpace N →ₗ[ℂ] QubitSpace N ↦
    (T (ket (fun _ ↦ false))).ofLp (fun _ ↦ false)) hXY
  simp only [LinearMap.neg_apply, PiLp.neg_apply, LinearMap.smul_apply, PiLp.smul_apply,
    pauliZOp_ket, bitSpin_false, Complex.ofReal_one, one_smul, ket_apply, ↓reduceIte,
    smul_eq_mul, mul_one] at heval
  exact Complex.I_ne_zero (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    (by linear_combination heval))

/-- **Erratum 4 (`\eqref{Pi3Tr}`)**: for odd chain length ($N = 1$), antiunitary proper inversion
satisfies $\hat\pi_3 H(-h) \hat\pi_3 = -H(h) \ne H(h)$, refuting the signless identity in
`Bulk-Majorana-DL.tex:444`. -/
theorem properInversionOp_xySpinHamiltonianInhomogOpen_neg_field_odd_ne :
    let h : Fin 1 → ℝ := fun _ ↦ 1
    let ψ : QubitSpace 1 := ket (fun _ ↦ false)
    properInversionOp 1 (xySpinHamiltonianInhomogOpen (N := 1) 1 0 (-h)
      (properInversionOp 1 ψ)) ≠ xySpinHamiltonianInhomogOpen (N := 1) 1 0 h ψ := by
  intro h ψ hEq; rw [properInversionOp_xySpinHamiltonianInhomogOpen_neg_field] at hEq
  have hval : xySpinHamiltonianInhomogOpen (N := 1) 1 0 h ψ = (-1 / 2 : ℂ) • ψ := by
    have hψ : ψ = fullyPolarizedState 1 := (fullyPolarizedState_def 1).symm
    have hfun : h = fun _ ↦ (1 : ℝ) := rfl
    rw [hψ, hfun, xySpinHamiltonianInhomogOpen_one_const, xySpinHamiltonianOpen_fullyPolarizedState]
    norm_num
  have hev := congr_arg (fun φ : QubitSpace 1 ↦ φ.ofLp (fun _ ↦ false)) hEq
  simp only [pow_one, neg_smul, one_smul, hval, PiLp.neg_apply, PiLp.smul_apply, ψ, ket_apply,
    ↓reduceIte, smul_eq_mul, mul_one] at hev
  norm_num at hev

/-- **Repaired Inhomogeneous Field-Reversal Covariance (`\eqref{Pi3Tr}`)**: using
$\hat\pi_3^{-1} = (-1)^N \hat\pi_3$, $\hat\pi_3^{-1} H(-h_n) \hat\pi_3 = H(h_n)$ holds for all
$N \in \mathbb{N}$ (reducing to $\hat\pi_3 H(-h_n)\hat\pi_3 = H(h_n)$ when $N$ is even). -/
theorem properInversionInvOp_xySpinHamiltonianInhomogOpen_neg_field {N : ℕ} (J γ : ℝ)
    (h : Fin N → ℝ) (ψ : QubitSpace N) :
    ((-1 : ℂ) ^ N) • properInversionOp N (xySpinHamiltonianInhomogOpen (N := N) J γ (-h)
      (properInversionOp N ψ)) = xySpinHamiltonianInhomogOpen (N := N) J γ h ψ := by
  rw [properInversionOp_xySpinHamiltonianInhomogOpen_neg_field, smul_smul,
    ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

private lemma commutatorOp_totalFermionNumberOp_of_pauli {N : ℕ}
    (op res : QubitSpace N →ₗ[ℂ] QubitSpace N) (j : Fin N)
    (hsame : commutatorOp (pauliZOp j) op = (2 : ℂ) • res)
    (hne : ∀ m : Fin N, m ≠ j → commutatorOp (pauliZOp m) op = 0) :
    commutatorOp (totalFermionNumberOp N) op = res := by
  refine smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) ?_; dsimp only
  have htwo : (2 : ℂ) • totalFermionNumberOp N = (N : ℂ) • LinearMap.id + ∑ i, pauliZOp i := by
    rw [totalFermionNumberOp_def, Finset.smul_sum]; simp_rw [diracCreateOp_comp_diracAnnihilateOp,
      smul_smul, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]; congr 1; ext ψ x; simp
  rw [← commutatorOp_smul_left, htwo, commutatorOp_add_left, commutatorOp_smul_left,
    commutatorOp_id_left, smul_zero, zero_add, show commutatorOp (∑ m : Fin N, pauliZOp m) op =
    ∑ m, commutatorOp (pauliZOp m) op from by ext ψ; simp [commutatorOp_apply],
    Finset.sum_eq_single j (fun m _ hm ↦ hne m hm) (fun h ↦ absurd (Finset.mem_univ j) h), hsame]

private lemma commutatorOp_totalFermionNumberOp_bond {N : ℕ} (γ : ℝ) (j k : Fin N) :
    commutatorOp (totalFermionNumberOp N) (-(((1 + γ) / 4 : ℂ) • (pauliXOp j ∘ₗ pauliXOp k) +
        ((1 - γ) / 4 : ℂ) • (pauliYOp j ∘ₗ pauliYOp k))) =
      -((γ : ℂ) * Complex.I / 2) • (pauliXOp j ∘ₗ pauliYOp k + pauliYOp j ∘ₗ pauliXOp k) := by
  have hX (i : Fin N) : commutatorOp (totalFermionNumberOp N) (pauliXOp i) = Complex.I •
      pauliYOp i := commutatorOp_totalFermionNumberOp_of_pauli _ _ i
    (by rw [commutatorOp_pauliZOp_pauliXOp_same, smul_smul])
    (fun _ ↦ commutatorOp_pauliZOp_pauliXOp_of_ne)
  have hY (i : Fin N) : commutatorOp (totalFermionNumberOp N) (pauliYOp i) = -(Complex.I •
      pauliXOp i) := commutatorOp_totalFermionNumberOp_of_pauli _ _ i
    (by rw [commutatorOp_skew, commutatorOp_pauliYOp_pauliZOp_same, smul_neg, smul_smul])
    (fun _ hm ↦ by rw [commutatorOp_skew, commutatorOp_pauliYOp_pauliZOp_of_ne hm.symm, neg_zero])
  rw [commutatorOp_neg_right, commutatorOp_add_right, commutatorOp_smul_right,
    commutatorOp_smul_right, commutatorOp_comp_right, commutatorOp_comp_right, hX, hX, hY, hY]
  ext ψ x; simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    LinearMap.map_smul, LinearMap.map_neg]; ring

private lemma commutatorOp_totalFermionNumberOp_xySpinHamiltonianOpen_eq {N : ℕ} (γ h : ℝ) :
    commutatorOp (totalFermionNumberOp N) (xySpinHamiltonianOpen (N := N) γ h) =
      ∑ k : Fin (N - 1), -((γ : ℂ) * Complex.I / 2) • (pauliXOp (n := N) ⟨k.1, by omega⟩ ∘ₗ
        pauliYOp ⟨k.1 + 1, by omega⟩ + pauliYOp ⟨k.1, by omega⟩ ∘ₗ
        pauliXOp ⟨k.1 + 1, by omega⟩) := by
  have hsum {M : ℕ} (B : Fin M → QubitSpace N →ₗ[ℂ] QubitSpace N) : commutatorOp
      (totalFermionNumberOp N) (∑ m, B m) = ∑ m, commutatorOp (totalFermionNumberOp N) (B m) := by
    ext ψ; simp [commutatorOp_apply]
  have hZ : (∑ i : Fin N, commutatorOp (totalFermionNumberOp N) ((h / 2 : ℂ) • pauliZOp i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [commutatorOp_smul_right,
      commutatorOp_totalFermionNumberOp_of_pauli _ 0 i (by rw [commutatorOp_pauliZOp, smul_zero])
      (fun m _ ↦ commutatorOp_pauliZOp m i), smul_zero]
  rw [xySpinHamiltonianOpen_def, commutatorOp_sub_right, hsum, hsum, hZ, sub_zero]
  exact Finset.sum_congr rfl fun k _ ↦ commutatorOp_totalFermionNumberOp_bond γ _ _

private lemma inner_xyFlip_ket_true_eq {N : ℕ} (hN : 2 ≤ N) (γ : ℝ) {j k : Fin N} (hjk : j ≠ k) :
    ⟪ket (bitFlip ⟨0, by omega⟩ (bitFlip ⟨1, by omega⟩ (fun _ : Fin N ↦ true))),
      (-((γ : ℂ) * Complex.I / 2) • (pauliXOp j ∘ₗ pauliYOp k + pauliYOp j ∘ₗ pauliXOp k))
        (ket (fun _ ↦ true))⟫_ℂ =
      if (j.1 = 0 ∧ k.1 = 1) ∨ (j.1 = 1 ∧ k.1 = 0) then -(γ : ℂ) else 0 := by
  have hact : (-((γ : ℂ) * Complex.I / 2) • (pauliXOp j ∘ₗ pauliYOp k + pauliYOp j ∘ₗ pauliXOp k))
      (ket (fun _ ↦ true)) = (-(γ : ℂ)) • ket (bitFlip j (bitFlip k (fun _ : Fin N ↦ true))) := by
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, pauliYOp_ket,
      pauliXOp_ket, LinearMap.map_smul, bitSpin_true, bitFlip_ne _ hjk, Complex.ofReal_neg,
      Complex.ofReal_one, mul_neg, mul_one, ← two_smul ℂ, smul_smul]
    ext y; simp only [PiLp.smul_apply, smul_eq_mul]; ring_nf; rw [Complex.I_sq]; ring
  have heq : (bitFlip ⟨0, by omega⟩ (bitFlip ⟨1, by omega⟩ (fun _ : Fin N ↦ true)) = bitFlip j
      (bitFlip k (fun _ : Fin N ↦ true))) ↔ (j.1 = 0 ∧ k.1 = 1) ∨ (j.1 = 1 ∧ k.1 = 0) := by
    refine ⟨fun h ↦ ?_, ?_⟩
    · have hm (m : Fin N) (hm : bitFlip j (bitFlip k (fun _ ↦ true)) m = false) :
          m.1 = 0 ∨ m.1 = 1 := by
        by_contra hnot; have hL := congr_fun h m; rw [hm, bitFlip_ne _ (Fin.ne_of_val_ne fun e ↦
          hnot (Or.inl e)), bitFlip_ne _ (Fin.ne_of_val_ne fun e ↦ hnot (Or.inr e))] at hL
        cases hL
      have h1 := hm j (by rw [bitFlip_same, bitFlip_ne _ hjk]; rfl)
      have h2 := hm k (by rw [bitFlip_comm, bitFlip_same, bitFlip_ne _ hjk.symm]; rfl)
      have := Fin.val_ne_of_ne hjk; omega
    · rintro (⟨h0, h1⟩ | ⟨h1, h0⟩) <;> [rw [Fin.ext (b := ⟨0, by omega⟩) h0,
        Fin.ext (b := ⟨1, by omega⟩) h1]; rw [Fin.ext (b := ⟨1, by omega⟩) h1,
        Fin.ext (b := ⟨0, by omega⟩) h0, bitFlip_comm]]
  rw [hact, inner_smul_right, inner_ket_ket]; simp only [heq, mul_ite, mul_one, mul_zero]

private lemma inner_open_comm_ket_true {N : ℕ} (hN : 2 ≤ N) (γ h : ℝ) :
    ⟪ket (bitFlip ⟨0, by omega⟩ (bitFlip ⟨1, by omega⟩ (fun _ : Fin N ↦ true))), commutatorOp
      (totalFermionNumberOp N) (xySpinHamiltonianOpen (N := N) γ h) (ket (fun _ ↦ true))⟫_ℂ =
      -(γ : ℂ) := by
  rw [commutatorOp_totalFermionNumberOp_xySpinHamiltonianOpen_eq, LinearMap.sum_apply, inner_sum,
    Finset.sum_eq_single (⟨0, by omega⟩ : Fin (N - 1)) (fun k _ hk0 ↦ by
      have : k.1 ≠ 0 := fun e ↦ hk0 (Fin.ext e); rw [inner_xyFlip_ket_true_eq hN γ
        (Fin.ne_of_val_ne (by dsimp; omega)), ite_eq_right_iff.mpr fun e ↦ by dsimp at e; omega])
      (fun hm ↦ absurd (Finset.mem_univ _) hm), inner_xyFlip_ket_true_eq hN γ (Fin.ne_of_val_ne
      (by dsimp; omega)), ite_eq_left_iff.mpr fun e ↦ absurd (Or.inl ⟨rfl, rfl⟩) e]

/-- Fermion-number non-conservation (open chain): $[\hat N_F, H_{\mathrm{open}}] = 0$ iff
$N \le 1$ or $\gamma = 0$. -/
theorem commutatorOp_totalFermionNumberOp_xySpinHamiltonianOpen_eq_zero_iff {N : ℕ} (γ h : ℝ) :
    commutatorOp (totalFermionNumberOp N) (xySpinHamiltonianOpen (N := N) γ h) = 0 ↔
      (N ≤ 1 ∨ γ = 0) := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · by_cases hN : N ≤ 1; · exact Or.inl hN
    have hval := congr_arg (fun T : QubitSpace N →ₗ[ℂ] QubitSpace N ↦ ⟪ket (bitFlip ⟨0, by omega⟩
      (bitFlip ⟨1, by omega⟩ (fun _ : Fin N ↦ true))), T (ket (fun _ ↦ true))⟫_ℂ) h0
    rw [LinearMap.zero_apply, inner_zero_right, inner_open_comm_ket_true (by omega) γ h,
      neg_eq_zero] at hval; exact Or.inr (Complex.ofReal_eq_zero.mp hval)
  · rw [commutatorOp_totalFermionNumberOp_xySpinHamiltonianOpen_eq]; rcases h0 with hN | rfl
    · have : IsEmpty (Fin (N - 1)) := ⟨fun k ↦ by have := k.isLt; omega⟩; simp
    · exact Finset.sum_eq_zero fun _ _ ↦ by simp

/-- Fermion-number non-conservation (periodic chain): for $N \ge 2$,
$[\hat N_F, H_{\mathrm{per}}] = 0$ iff $\gamma = 0$. -/
theorem commutatorOp_totalFermionNumberOp_xySpinHamiltonianPeriodic_eq_zero_iff {N : ℕ}
    (hN : 2 ≤ N) (γ h : ℝ) :
    commutatorOp (totalFermionNumberOp N) (xySpinHamiltonianPeriodic (N := N) γ h) = 0 ↔
      γ = 0 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  have hcomm : commutatorOp (totalFermionNumberOp (M + 2))
      (xySpinHamiltonianPeriodic (N := M + 2) γ h) = commutatorOp (totalFermionNumberOp (M + 2))
      (xySpinHamiltonianOpen (N := M + 2) γ h) + -((γ : ℂ) * Complex.I / 2) •
      (pauliXOp (Fin.last (M + 1)) ∘ₗ pauliYOp 0 + pauliYOp (Fin.last (M + 1)) ∘ₗ pauliXOp 0) := by
    rw [xySpinHamiltonianPeriodic_eq_xyMajoranaHamiltonianOpen_add_boundary,
      ← xySpinHamiltonianOpen_eq_xyMajoranaHamiltonianOpen, commutatorOp_sub_right, sub_eq_add_neg,
      ← commutatorOp_neg_right]; exact congrArg _ (commutatorOp_totalFermionNumberOp_bond γ _ _)
  refine ⟨fun h0 ↦ ?_, fun hγ ↦ ?_⟩
  · have hval := congr_arg (fun T ↦ ⟪ket (bitFlip ⟨0, by omega⟩ (bitFlip ⟨1, by omega⟩
      (fun _ : Fin (M + 2) ↦ true))), T (ket (fun _ ↦ true))⟫_ℂ) h0
    rw [LinearMap.zero_apply, inner_zero_right, hcomm, LinearMap.add_apply, inner_add_right,
      inner_open_comm_ket_true (by omega), inner_xyFlip_ket_true_eq (by omega) γ
      (Fin.ne_of_val_ne (by simp))] at hval
    by_cases hM0 : M = 0
    · subst hM0; simp only [Fin.val_last, Fin.val_zero, zero_add, and_true, or_true, ↓reduceIte]
        at hval; exact Complex.ofReal_eq_zero.mp (mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0)
        (by linear_combination hval))
    · rw [ite_eq_right_iff.mpr fun he ↦ by simp only [Fin.val_last, Fin.val_zero] at he; omega,
        add_zero, neg_eq_zero] at hval; exact Complex.ofReal_eq_zero.mp hval
  · subst hγ; rw [hcomm, (commutatorOp_totalFermionNumberOp_xySpinHamiltonianOpen_eq_zero_iff
      0 h).mpr (Or.inr rfl), zero_add]; simp

end InhomogeneousAndFermionNumber

section SpinRotationDuality

private noncomputable def quarterTurnFactor (b : Bool) : ℂ :=
  (1 - Complex.I * (bitSpin b : ℂ)) / (Real.sqrt 2 : ℂ)

private lemma quarterTurnFactor_def (b : Bool) :
    quarterTurnFactor b = (1 - Complex.I * (bitSpin b : ℂ)) / (Real.sqrt 2 : ℂ) := rfl

private lemma quarterTurnFactor_mul_star (b₁ b₂ : Bool) :
    quarterTurnFactor b₁ * starRingEnd ℂ (quarterTurnFactor b₂) =
      if b₁ = b₂ then 1 else -Complex.I * (bitSpin b₁ : ℂ) := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  cases b₁ <;> cases b₂ <;> simp [quarterTurnFactor_def, bitSpin_true, bitSpin_false,
    Complex.conj_I] <;> field_simp [hne] <;> ring_nf <;> simp [Complex.I_sq, h2] <;> ring

/-- Unitary $\pi/2$ spin-$z$ rotation $U = \prod_{i=0}^{N-1} \frac{1 - i Z_i}{\sqrt{2}}$
exchanging $\gamma \leftrightarrow -\gamma$ and $m_x \leftrightarrow m_y$. -/
noncomputable def spinZQuarterTurnOp (N : ℕ) : QubitSpace N →ₗ[ℂ] QubitSpace N where
  toFun ψ := WithLp.toLp 2 (fun x : Fin N → Bool ↦
    (∏ i : Fin N, ((1 - Complex.I * (bitSpin (x i) : ℂ)) / (Real.sqrt 2 : ℂ))) * ψ.ofLp x)
  map_add' _ _ := by ext x; simp [mul_add]
  map_smul' _ _ := by ext x; simp [mul_left_comm]

/-- Definitional action of `spinZQuarterTurnOp`. -/
lemma spinZQuarterTurnOp_def (N : ℕ) (ψ : QubitSpace N) :
    spinZQuarterTurnOp N ψ = WithLp.toLp 2 (fun x : Fin N → Bool ↦ (∏ i : Fin N,
      ((1 - Complex.I * (bitSpin (x i) : ℂ)) / (Real.sqrt 2 : ℂ))) * ψ.ofLp x) := by
  dsimp only [spinZQuarterTurnOp]; rfl

/-- Coordinate evaluation of `spinZQuarterTurnOp`. -/
@[simp, grind =]
lemma spinZQuarterTurnOp_apply (N : ℕ) (ψ : QubitSpace N) (x : Fin N → Bool) :
    (spinZQuarterTurnOp N ψ).ofLp x = (∏ i : Fin N, ((1 - Complex.I * (bitSpin (x i) : ℂ)) /
      (Real.sqrt 2 : ℂ))) * ψ.ofLp x := by rw [spinZQuarterTurnOp_def]

private lemma adjoint_spinZQuarterTurnOp_apply (N : ℕ) (ψ : QubitSpace N) (x : Fin N → Bool) :
    (LinearMap.adjoint (spinZQuarterTurnOp N) ψ).ofLp x =
      (∏ i : Fin N, starRingEnd ℂ (quarterTurnFactor (x i))) * ψ.ofLp x := by
  rw [← inner_ket_left, LinearMap.adjoint_inner_right, PiLp.inner_apply, Finset.sum_eq_single x
    (fun y _ hy ↦ by simp [ket_apply, hy]) (fun h ↦ absurd (Finset.mem_univ x) h)]
  simp [spinZQuarterTurnOp_apply, RCLike.inner_apply, quarterTurnFactor_def]; ring

private lemma prod_quarterTurnFactor_mul_star {N : ℕ} (x : Fin N → Bool) :
    (∏ i : Fin N, quarterTurnFactor (x i)) *
        (∏ i : Fin N, starRingEnd ℂ (quarterTurnFactor (x i))) = 1 := by
  rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun i _ ↦ by
    simpa using quarterTurnFactor_mul_star (x i) (x i)

private lemma prod_quarterTurnFactor_mul_star_bitFlip {N : ℕ} (i : Fin N) (x : Fin N → Bool) :
    (∏ j : Fin N, quarterTurnFactor (x j)) * (∏ j : Fin N, starRingEnd ℂ
      (quarterTurnFactor (bitFlip i x j))) = -Complex.I * (bitSpin (x i) : ℂ) := by
  rw [← Finset.prod_mul_distrib, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    bitFlip_same, quarterTurnFactor_mul_star, ite_eq_right_iff.mpr (by cases x i <;> simp),
    Finset.prod_eq_one (fun j hj ↦ by rw [bitFlip_ne x (Finset.mem_erase.mp hj).1]
                                      simpa using quarterTurnFactor_mul_star (x j) (x j)), mul_one]

private lemma spinZQuarterTurnOp_conj_diag {N : ℕ} (A : QubitSpace N →ₗ[ℂ] QubitSpace N)
    (f : (Fin N → Bool) → ℂ) (hA : ∀ ψ x, (A ψ).ofLp x = f x * ψ.ofLp x) :
    spinZQuarterTurnOp N ∘ₗ A ∘ₗ LinearMap.adjoint (spinZQuarterTurnOp N) = A := by
  ext ψ x; simp only [LinearMap.comp_apply, spinZQuarterTurnOp_apply, hA,
    adjoint_spinZQuarterTurnOp_apply, ← quarterTurnFactor_def]
  rw [mul_left_comm, ← mul_assoc (∏ i, _), prod_quarterTurnFactor_mul_star, one_mul]

/-- Left unitarity of `spinZQuarterTurnOp`: $U^\dagger U = I$. -/
@[simp] theorem adjoint_spinZQuarterTurnOp_comp_self (N : ℕ) :
    LinearMap.adjoint (spinZQuarterTurnOp N) ∘ₗ spinZQuarterTurnOp N = LinearMap.id := by
  ext ψ x; simp only [LinearMap.comp_apply, LinearMap.id_apply, adjoint_spinZQuarterTurnOp_apply,
    spinZQuarterTurnOp_apply, ← quarterTurnFactor_def]
  rw [← mul_assoc, mul_comm (∏ _, _), prod_quarterTurnFactor_mul_star, one_mul]

/-- Right unitarity of `spinZQuarterTurnOp`: $U U^\dagger = I$. -/
@[simp] theorem spinZQuarterTurnOp_comp_adjoint_self (N : ℕ) :
    spinZQuarterTurnOp N ∘ₗ LinearMap.adjoint (spinZQuarterTurnOp N) = LinearMap.id := by
  simpa using spinZQuarterTurnOp_conj_diag (LinearMap.id : QubitSpace N →ₗ[ℂ] QubitSpace N)
    (fun _ ↦ 1) (fun _ _ ↦ by simp)

/-- `spinZQuarterTurnOp` preserves inner products:
$\langle U\psi, U\varphi \rangle = \langle \psi, \varphi \rangle$. -/
theorem inner_spinZQuarterTurnOp (N : ℕ) (ψ φ : QubitSpace N) :
    ⟪spinZQuarterTurnOp N ψ, spinZQuarterTurnOp N φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply, adjoint_spinZQuarterTurnOp_comp_self,
    LinearMap.id_apply]

/-- Pauli-$X$ conjugation: $U X_i U^\dagger = Y_i$. -/
@[simp] theorem spinZQuarterTurnOp_comp_pauliXOp_comp_adjoint {N : ℕ} (i : Fin N) :
    spinZQuarterTurnOp N ∘ₗ pauliXOp i ∘ₗ LinearMap.adjoint (spinZQuarterTurnOp N) =
      pauliYOp i := by
  ext ψ x; simp only [LinearMap.comp_apply, spinZQuarterTurnOp_apply, pauliXOp_apply,
    adjoint_spinZQuarterTurnOp_apply, pauliYOp_apply, ← quarterTurnFactor_def, ← mul_assoc,
    prod_quarterTurnFactor_mul_star_bitFlip]

/-- Pauli-$Y$ conjugation: $U Y_i U^\dagger = -X_i$. -/
@[simp] theorem spinZQuarterTurnOp_comp_pauliYOp_comp_adjoint {N : ℕ} (i : Fin N) :
    spinZQuarterTurnOp N ∘ₗ pauliYOp i ∘ₗ LinearMap.adjoint (spinZQuarterTurnOp N) =
      -pauliXOp i := by
  ext ψ x; simp only [LinearMap.comp_apply, LinearMap.neg_apply, PiLp.neg_apply,
    spinZQuarterTurnOp_apply, pauliYOp_apply, adjoint_spinZQuarterTurnOp_apply, pauliXOp_apply,
    ← quarterTurnFactor_def]
  have hb : (bitSpin (x i) : ℂ) ^ 2 = 1 := by exact_mod_cast bitSpin_sq (x i)
  rw [show ∀ a b c d : ℂ, a * (b * (c * d)) = b * (a * c) * d from fun _ _ _ _ ↦ by ring,
    prod_quarterTurnFactor_mul_star_bitFlip]; ring_nf; rw [Complex.I_sq, hb]; ring

/-- Pauli-$Z$ conjugation: $U Z_i U^\dagger = Z_i$. -/
@[simp] theorem spinZQuarterTurnOp_comp_pauliZOp_comp_adjoint {N : ℕ} (i : Fin N) :
    spinZQuarterTurnOp N ∘ₗ pauliZOp i ∘ₗ LinearMap.adjoint (spinZQuarterTurnOp N) =
      pauliZOp i := spinZQuarterTurnOp_conj_diag _ _ fun _ _ ↦ pauliZOp_apply _ _ _

private lemma spinZQuarterTurnOp_conj_comp {N : ℕ} (A B : QubitSpace N →ₗ[ℂ] QubitSpace N) :
    spinZQuarterTurnOp N ∘ₗ (A ∘ₗ B) ∘ₗ LinearMap.adjoint (spinZQuarterTurnOp N) =
      (spinZQuarterTurnOp N ∘ₗ A ∘ₗ LinearMap.adjoint (spinZQuarterTurnOp N)) ∘ₗ
        (spinZQuarterTurnOp N ∘ₗ B ∘ₗ LinearMap.adjoint (spinZQuarterTurnOp N)) := by
  ext ψ; simp only [LinearMap.comp_apply, ← LinearMap.comp_apply (LinearMap.adjoint _),
    adjoint_spinZQuarterTurnOp_comp_self, LinearMap.id_apply]

/-- Majorana-$a$ conjugation under unitary spin rotation: $U a_i U^\dagger = b_i$. -/
@[simp] theorem spinZQuarterTurnOp_comp_majoranaAOp_comp_adjoint {N : ℕ} (i : Fin N) :
    spinZQuarterTurnOp N ∘ₗ majoranaAOp i ∘ₗ LinearMap.adjoint (spinZQuarterTurnOp N) =
      majoranaBOp i := by
  rw [majoranaAOp_def, majoranaBOp_def, LinearMap.smul_comp, LinearMap.comp_smul,
    spinZQuarterTurnOp_conj_comp, spinZQuarterTurnOp_conj_diag _ _
    (fun _ _ ↦ jordanWignerStringOp_apply _ _ _), spinZQuarterTurnOp_comp_pauliXOp_comp_adjoint]

/-- Majorana-$b$ conjugation under unitary spin rotation: $U b_i U^\dagger = -a_i$. -/
@[simp] theorem spinZQuarterTurnOp_comp_majoranaBOp_comp_adjoint {N : ℕ} (i : Fin N) :
    spinZQuarterTurnOp N ∘ₗ majoranaBOp i ∘ₗ LinearMap.adjoint (spinZQuarterTurnOp N) =
      -majoranaAOp i := by
  rw [majoranaBOp_def, majoranaAOp_def, LinearMap.smul_comp, LinearMap.comp_smul,
    spinZQuarterTurnOp_conj_comp, spinZQuarterTurnOp_conj_diag _ _ (fun _ _ ↦
      jordanWignerStringOp_apply _ _ _), spinZQuarterTurnOp_comp_pauliYOp_comp_adjoint,
    LinearMap.comp_neg, smul_neg]

/-- Squaring $i b_i$ yields $-I$, explaining why unitary spin-$z$ rotation uses
$(b_i, -a_i)$ rather than $a_i \leftrightarrow i b_i$. -/
theorem I_smul_majoranaBOp_comp_self {N : ℕ} (i : Fin N) :
    (Complex.I • majoranaBOp i) ∘ₗ (Complex.I • majoranaBOp i) = -LinearMap.id := by
  rw [LinearMap.comp_smul, LinearMap.smul_comp, smul_smul, Complex.I_mul_I,
    majoranaBOp_comp_self, neg_one_smul]

/-- The operator $i b_i$ is not self-adjoint (`IsSymmetric`). -/
theorem not_isSymmetric_I_smul_majoranaBOp {N : ℕ} (i : Fin N) :
    ¬(Complex.I • majoranaBOp i).IsSymmetric := by
  intro hsym; have h0 := (hsym (ket (fun _ ↦ true)) (majoranaBOp i (ket (fun _ ↦ true)))).symm
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_right, inner_smul_left, Complex.conj_I,
    ← LinearMap.comp_apply, majoranaBOp_comp_self, LinearMap.id_apply, inner_ket_self,
    isSymmetric_majoranaBOp i, ← LinearMap.comp_apply, majoranaBOp_comp_self, LinearMap.id_apply,
    inner_ket_self, mul_one, mul_one] at h0
  exact Complex.I_ne_zero (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by linear_combination h0))

private lemma spinZQuarterTurnOp_conj_bond {N : ℕ} (γ : ℝ) (j k : Fin N) :
    spinZQuarterTurnOp N ∘ₗ (((1 + γ) / 4 : ℂ) • (pauliXOp j ∘ₗ pauliXOp k) + ((1 - γ) / 4 : ℂ) •
        (pauliYOp j ∘ₗ pauliYOp k)) ∘ₗ LinearMap.adjoint (spinZQuarterTurnOp N) =
      ((1 + ((-γ : ℝ) : ℂ)) / 4 : ℂ) • (pauliXOp j ∘ₗ pauliXOp k) +
        ((1 - ((-γ : ℝ) : ℂ)) / 4 : ℂ) • (pauliYOp j ∘ₗ pauliYOp k) := by
  simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul,
    spinZQuarterTurnOp_conj_comp, spinZQuarterTurnOp_comp_pauliXOp_comp_adjoint,
    spinZQuarterTurnOp_comp_pauliYOp_comp_adjoint, LinearMap.neg_comp, LinearMap.comp_neg, neg_neg]
  ext ψ x; simp [Complex.ofReal_neg]; ring

/-- Open-chain spin-rotation duality: $U H_{\mathrm{open}}(\gamma, h) U^\dagger =
H_{\mathrm{open}}(-\gamma, h)$. -/
theorem spinZQuarterTurnOp_comp_xySpinHamiltonianOpen_comp_adjoint {N : ℕ} (γ h : ℝ) :
    spinZQuarterTurnOp N ∘ₗ xySpinHamiltonianOpen (N := N) γ h ∘ₗ
        LinearMap.adjoint (spinZQuarterTurnOp N) = xySpinHamiltonianOpen (N := N) (-γ) h := by
  have hsum {M : ℕ} (f : Fin M → QubitSpace N →ₗ[ℂ] QubitSpace N) : spinZQuarterTurnOp N ∘ₗ
      (∑ k, f k) ∘ₗ LinearMap.adjoint (spinZQuarterTurnOp N) = ∑ k, spinZQuarterTurnOp N ∘ₗ f k ∘ₗ
        LinearMap.adjoint (spinZQuarterTurnOp N) := by ext ψ; simp [LinearMap.comp_apply]
  rw [xySpinHamiltonianOpen_def, xySpinHamiltonianOpen_def, LinearMap.sub_comp, LinearMap.comp_sub,
    hsum, hsum]; refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun k _ ↦ by rw [LinearMap.neg_comp,
    LinearMap.comp_neg, spinZQuarterTurnOp_conj_bond]) (Finset.sum_congr rfl fun i _ ↦ by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, spinZQuarterTurnOp_comp_pauliZOp_comp_adjoint])

/-- Periodic-chain spin-rotation duality: for $N \ge 2$,
$U H_{\mathrm{per}}(\gamma, h) U^\dagger = H_{\mathrm{per}}(-\gamma, h)$. -/
theorem spinZQuarterTurnOp_comp_xySpinHamiltonianPeriodic_comp_adjoint {N : ℕ} (hN : 2 ≤ N)
    (γ h : ℝ) :
    spinZQuarterTurnOp N ∘ₗ xySpinHamiltonianPeriodic (N := N) γ h ∘ₗ
        LinearMap.adjoint (spinZQuarterTurnOp N) = xySpinHamiltonianPeriodic (N := N) (-γ) h := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  rw [xySpinHamiltonianPeriodic_eq_xyMajoranaHamiltonianOpen_add_boundary,
    xySpinHamiltonianPeriodic_eq_xyMajoranaHamiltonianOpen_add_boundary,
    ← xySpinHamiltonianOpen_eq_xyMajoranaHamiltonianOpen,
    ← xySpinHamiltonianOpen_eq_xyMajoranaHamiltonianOpen, LinearMap.sub_comp, LinearMap.comp_sub,
    spinZQuarterTurnOp_comp_xySpinHamiltonianOpen_comp_adjoint, spinZQuarterTurnOp_conj_bond]

/-- Dual disorder-line ground state $|\Phi^s(\theta)\rangle = U |\Psi^s(\theta)\rangle$ on the
negative-anisotropy disorder circle $(-\gamma(\theta), h(\theta))$. -/
noncomputable def disorderLineSpinStateY (N : ℕ) (s : Bool) (θ : ℝ) : QubitSpace N :=
  spinZQuarterTurnOp N (disorderLineSpinState N s θ)

/-- Definitional expansion of `disorderLineSpinStateY`. -/
lemma disorderLineSpinStateY_def (N : ℕ) (s : Bool) (θ : ℝ) :
    disorderLineSpinStateY N s θ = spinZQuarterTurnOp N (disorderLineSpinState N s θ) := by
  dsimp only [disorderLineSpinStateY]

/-- `disorderLineSpinStateY N s θ` is normalized. -/
theorem isNormalizedState_disorderLineSpinStateY (N : ℕ) (s : Bool) (θ : ℝ) :
    IsNormalizedState (disorderLineSpinStateY N s θ) := by
  rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), disorderLineSpinStateY_def,
    inner_spinZQuarterTurnOp, inner_disorderLineSpinState_self]

/-- Dual disorder-line ground eigenstate: for $N \ge 2$,
$H_{\mathrm{per}}(-\gamma(\theta), h(\theta)) |\Phi^\pm(\theta)\rangle =
-(N/2) |\Phi^\pm(\theta)\rangle$. -/
theorem xySpinHamiltonianPeriodic_disorderLineSpinStateY {N : ℕ} (hN : 2 ≤ N) (s : Bool) (θ : ℝ) :
    xySpinHamiltonianPeriodic (N := N) (-disorderLineGamma θ) (disorderLineField θ)
        (disorderLineSpinStateY N s θ) = (-(N : ℂ) / 2) • disorderLineSpinStateY N s θ := by
  rw [← spinZQuarterTurnOp_comp_xySpinHamiltonianPeriodic_comp_adjoint hN,
    disorderLineSpinStateY_def, LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.comp_apply
    (LinearMap.adjoint _), adjoint_spinZQuarterTurnOp_comp_self, LinearMap.id_apply,
    xySpinHamiltonianPeriodic_disorderLineSpinState hN, LinearMap.map_smul]

private lemma inner_conj_spinZQuarterTurnOp {N : ℕ} (s : Bool) (θ : ℝ)
    (A B : QubitSpace N →ₗ[ℂ] QubitSpace N)
    (hAB : spinZQuarterTurnOp N ∘ₗ A ∘ₗ LinearMap.adjoint (spinZQuarterTurnOp N) = B) :
    ⟪disorderLineSpinStateY N s θ, B (disorderLineSpinStateY N s θ)⟫_ℂ =
      ⟪disorderLineSpinState N s θ, A (disorderLineSpinState N s θ)⟫_ℂ := by
  rw [disorderLineSpinStateY_def, ← hAB, LinearMap.comp_apply, LinearMap.comp_apply,
    ← LinearMap.comp_apply (LinearMap.adjoint _), adjoint_spinZQuarterTurnOp_comp_self,
    LinearMap.id_apply, inner_spinZQuarterTurnOp]

/-- $\langle \Phi^\pm(\theta) | \sigma_i^y | \Phi^\pm(\theta) \rangle = \pm\sin(2\theta)$. -/
theorem inner_pauliYOp_disorderLineSpinStateY {N : ℕ} (s : Bool) (θ : ℝ) (i : Fin N) :
    ⟪disorderLineSpinStateY N s θ, pauliYOp i (disorderLineSpinStateY N s θ)⟫_ℂ =
      (if s then (1 : ℂ) else -1) * (Real.sin (2 * θ) : ℂ) := by
  rw [inner_conj_spinZQuarterTurnOp s θ _ _ (spinZQuarterTurnOp_comp_pauliXOp_comp_adjoint i),
    inner_pauliXOp_disorderLineSpinState]

/-- $\langle \Phi^\pm(\theta) | \sigma_i^x | \Phi^\pm(\theta) \rangle = 0$. -/
theorem inner_pauliXOp_disorderLineSpinStateY {N : ℕ} (s : Bool) (θ : ℝ) (i : Fin N) :
    ⟪disorderLineSpinStateY N s θ, pauliXOp i (disorderLineSpinStateY N s θ)⟫_ℂ = 0 := by
  simpa only [LinearMap.neg_apply, inner_neg_right, inner_pauliYOp_disorderLineSpinState,
    neg_eq_zero] using
    inner_conj_spinZQuarterTurnOp s θ _ _ (spinZQuarterTurnOp_comp_pauliYOp_comp_adjoint i)

/-- $\langle \Phi^\pm(\theta) | \sigma_i^z | \Phi^\pm(\theta) \rangle = \cos(2\theta)$. -/
theorem inner_pauliZOp_disorderLineSpinStateY {N : ℕ} (s : Bool) (θ : ℝ) (i : Fin N) :
    ⟪disorderLineSpinStateY N s θ, pauliZOp i (disorderLineSpinStateY N s θ)⟫_ℂ =
      (Real.cos (2 * θ) : ℂ) := by
  rw [inner_conj_spinZQuarterTurnOp s θ _ _ (spinZQuarterTurnOp_comp_pauliZOp_comp_adjoint i),
    inner_pauliZOp_disorderLineSpinState]

/-- $\langle \Phi^\pm(\theta) | b_i | \Phi^\pm(\theta) \rangle = \bar{a}_i$. -/
theorem inner_majoranaBOp_disorderLineSpinStateY {N : ℕ} (s : Bool) (θ : ℝ) (i : Fin N) :
    ⟪disorderLineSpinStateY N s θ, majoranaBOp i (disorderLineSpinStateY N s θ)⟫_ℂ =
      (majoranaAExpect s θ i.1 : ℂ) := by
  rw [inner_conj_spinZQuarterTurnOp s θ _ _ (spinZQuarterTurnOp_comp_majoranaAOp_comp_adjoint i),
    inner_majoranaAOp_disorderLineSpinState]

/-- $\langle \Phi^\pm(\theta) | a_i | \Phi^\pm(\theta) \rangle = 0$. -/
theorem inner_majoranaAOp_disorderLineSpinStateY {N : ℕ} (s : Bool) (θ : ℝ) (i : Fin N) :
    ⟪disorderLineSpinStateY N s θ, majoranaAOp i (disorderLineSpinStateY N s θ)⟫_ℂ = 0 := by
  simpa only [LinearMap.neg_apply, inner_neg_right, inner_majoranaBOp_disorderLineSpinState,
    neg_eq_zero] using
    inner_conj_spinZQuarterTurnOp s θ _ _ (spinZQuarterTurnOp_comp_majoranaBOp_comp_adjoint i)

end SpinRotationDuality

section AppendixAMissingPieces

/-- 2D-Ising critical index of the $z$-string order parameter: for $\gamma \ne 0$,
$\lim_{h \to 1^+} [(h^2 - 1)/(h^2 + \gamma^2 - 1)]^{1/8} / (h - 1)^{1/8} = (2/\gamma^2)^{1/8}$. -/
theorem tendsto_zStringOrder_div_rpow {γ : ℝ} (hγ : γ ≠ 0) :
    Filter.Tendsto (fun h : ℝ ↦ ((h ^ 2 - 1) / (h ^ 2 + γ ^ 2 - 1)) ^ ((1 : ℝ) / 8) /
        (h - 1) ^ ((1 : ℝ) / 8)) (nhdsWithin 1 (Set.Ioi 1))
      (nhds ((2 / γ ^ 2) ^ ((1 : ℝ) / 8))) := by
  have hlim : Filter.Tendsto (fun h : ℝ ↦ ((h + 1) / (h ^ 2 + γ ^ 2 - 1)) ^ ((1 : ℝ) / 8))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds ((2 / γ ^ 2) ^ ((1 : ℝ) / 8))) := by
    refine ((Real.continuousAt_rpow_const (2 / γ ^ 2) ((1 : ℝ) / 8) (Or.inl (div_pos two_pos
      (sq_pos_iff.mpr hγ)).ne')).tendsto.comp ?_).mono_left nhdsWithin_le_nhds
    rw [show (2 : ℝ) / γ ^ 2 = (1 + 1) / (1 ^ 2 + γ ^ 2 - 1) by congr 1 <;> ring]
    exact (Filter.tendsto_id.add tendsto_const_nhds).div (((Filter.tendsto_id.pow 2).add
      tendsto_const_nhds).sub tendsto_const_nhds) (by norm_num [hγ])
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 1 < h)
  have hden : 0 < h ^ 2 + γ ^ 2 - 1 := by nlinarith [sq_pos_iff.mpr hγ]
  rw [show (h ^ 2 - 1) / (h ^ 2 + γ ^ 2 - 1) = ((h + 1) / (h ^ 2 + γ ^ 2 - 1)) * (h - 1) by
    ring, Real.mul_rpow (div_nonneg (by linarith) hden.le) (sub_pos.mpr hh).le,
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (sub_pos.mpr hh) _).ne']

/-- Bogoliubov phase sine identity (`\eqref{ThetaK}`): if
$D_{\gamma, h}(k) = |D_{\gamma, h}(k)| e^{i\vartheta}$ with $|D_{\gamma, h}(k)| > 0$, then
$\sin\vartheta = \gamma \sin k / |D_{\gamma, h}(k)|$. -/
theorem sin_bogoliubovAngle_eq (γ h k ϑ : ℝ)
    (hpos : 0 < Real.sqrt (Complex.normSq (xyDispersionSymbol γ h k)))
    (hD : xyDispersionSymbol γ h k = (Real.sqrt (Complex.normSq (xyDispersionSymbol γ h k)) : ℂ) *
      Complex.exp (Complex.I * (ϑ : ℂ))) :
    Real.sin ϑ = γ * Real.sin k / Real.sqrt (Complex.normSq (xyDispersionSymbol γ h k)) := by
  have him := congr_arg Complex.im hD; nth_rw 1 [xyDispersionSymbol_def] at him
  rw [mul_comm Complex.I (ϑ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    at him; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_mul, one_mul, zero_add] at him
  exact (eq_div_iff hpos.ne').mpr (by linarith)

/-- Bogoliubov phase cosine identity (`\eqref{ThetaK}`): if
$D_{\gamma, h}(k) = |D_{\gamma, h}(k)| e^{i\vartheta}$ with $|D_{\gamma, h}(k)| > 0$, then
$\cos\vartheta = (h + \cos k) / |D_{\gamma, h}(k)|$. -/
theorem cos_bogoliubovAngle_eq (γ h k ϑ : ℝ)
    (hpos : 0 < Real.sqrt (Complex.normSq (xyDispersionSymbol γ h k)))
    (hD : xyDispersionSymbol γ h k = (Real.sqrt (Complex.normSq (xyDispersionSymbol γ h k)) : ℂ) *
      Complex.exp (Complex.I * (ϑ : ℂ))) :
    Real.cos ϑ = (h + Real.cos k) / Real.sqrt (Complex.normSq (xyDispersionSymbol γ h k)) := by
  have hre := congr_arg Complex.re hD; nth_rw 1 [xyDispersionSymbol_def] at hre
  rw [mul_comm Complex.I (ϑ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    at hre; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero] at hre
  exact (eq_div_iff hpos.ne').mpr (by linarith)

/-- Exponential Bogoliubov phase identity (`\eqref{Gk}`): if
$D_{\gamma, h}(k) = |D_{\gamma, h}(k)| e^{i\vartheta}$ with $|D_{\gamma, h}(k)| > 0$, then
$e^{-i\vartheta} = (h + \cos k - i\gamma\sin k) / |D_{\gamma, h}(k)| =
D_{\gamma, h}(-k) / |D_{\gamma, h}(k)|$. -/
theorem cexp_neg_bogoliubovAngle_eq (γ h k ϑ : ℝ)
    (hpos : 0 < Real.sqrt (Complex.normSq (xyDispersionSymbol γ h k)))
    (hD : xyDispersionSymbol γ h k = (Real.sqrt (Complex.normSq (xyDispersionSymbol γ h k)) : ℂ) *
      Complex.exp (Complex.I * (ϑ : ℂ))) :
    Complex.exp (-Complex.I * (ϑ : ℂ)) =
      xyDispersionSymbol γ h (-k) /
        (Real.sqrt (Complex.normSq (xyDispersionSymbol γ h k)) : ℂ) := by
  rw [show (-Complex.I * (ϑ : ℂ)) = ((-ϑ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    cos_bogoliubovAngle_eq γ h k ϑ hpos hD, sin_bogoliubovAngle_eq γ h k ϑ hpos hD,
    show xyDispersionSymbol γ h (-k) =
      ((h + Real.cos k : ℝ) : ℂ) - Complex.I * (γ * Real.sin k : ℝ) by
      rw [xyDispersionSymbol_def, Real.cos_neg, Real.sin_neg]; push_cast; ring]
  have hpos_c : (Real.sqrt (Complex.normSq (xyDispersionSymbol γ h k)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos.ne'
  push_cast; field_simp [hpos_c]; ring

/-- **Existence of Modulo-$2\pi$ Odd and $N$-Periodic Bogoliubov Phase** (`\eqref{Dk}`,
`\eqref{BTab}`): for every $N \ge 1$ and $(\gamma, h) \in \mathbb{R}^2$, there exists a real
phase function $\vartheta : \mathbb{Z} \to \mathbb{R}$ satisfying $e^{i\vartheta(-m)} =
e^{-i\vartheta(m)}$, $e^{i\vartheta(m+N)} = e^{i\vartheta(m)}$, and $D_{\gamma, h}(k_m) =
|D_{\gamma, h}(k_m)| e^{i\vartheta(m)}$ for all $m \in \mathrm{Fin}\,N$. -/
theorem exists_bogoliubovPhase {N : ℕ} (hN : 1 ≤ N) (γ h : ℝ) :
    ∃ ϑ : ℤ → ℝ,
      (∀ m, Complex.exp (Complex.I * (ϑ (-m) : ℂ)) = Complex.exp (-Complex.I * (ϑ m : ℂ))) ∧
      (∀ m, Complex.exp (Complex.I * (ϑ (m + N) : ℂ)) = Complex.exp (Complex.I * (ϑ m : ℂ))) ∧
      (∀ m : Fin N, xyDispersionSymbol γ h (waveNumber N m) =
        (Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m))) : ℂ) *
          Complex.exp (Complex.I * (ϑ m : ℂ))) := by
  let ϑ : ℤ → ℝ := fun m ↦ (xyDispersionSymbol γ h (waveNumber N m)).arg
  have hD_all : ∀ m : ℤ, xyDispersionSymbol γ h (waveNumber N m) =
      (Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m))) : ℂ) *
        Complex.exp (Complex.I * (ϑ m : ℂ)) := fun m ↦ by
    have hnorm := Complex.norm_mul_exp_arg_mul_I (xyDispersionSymbol γ h (waveNumber N m))
    rw [Complex.norm_def, mul_comm ((ϑ m : ℂ)) Complex.I] at hnorm; exact hnorm.symm
  have hD_per : ∀ m : ℤ,
      xyDispersionSymbol γ h (waveNumber N (m + N)) = xyDispersionSymbol γ h (waveNumber N m) :=
    fun m ↦ by simp only [xyDispersionSymbol_def, waveNumber_add_nat hN,
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hD_conj : ∀ m : ℤ,
      xyDispersionSymbol γ h (waveNumber N (-m)) =
        starRingEnd ℂ (xyDispersionSymbol γ h (waveNumber N m)) := fun m ↦ by
    simp only [xyDispersionSymbol_def, waveNumber_neg, Real.cos_neg, Real.sin_neg,
      map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hnorm_neg : ∀ m : ℤ,
      Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N (-m)))) =
        Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m))) := fun m ↦ by
    rw [hD_conj m, Complex.normSq_conj]
  refine ⟨ϑ, fun m ↦ ?_, fun m ↦ ?_, fun m ↦ hD_all m⟩
  · by_cases hzero : xyDispersionSymbol γ h (waveNumber N m) = 0
    · have hzero' : xyDispersionSymbol γ h (waveNumber N (-m)) = 0 := by
        rw [hD_conj m, hzero, map_zero]
      dsimp only [ϑ]; rw [hzero, hzero', Complex.arg_zero]; simp
    · have hr_ne : (Real.sqrt (Complex.normSq (xyDispersionSymbol γ h (waveNumber N m))) : ℂ) ≠
          0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hzero)).ne'
      have heq := (hD_all (-m)).symm.trans (hD_conj m)
      rw [hD_all m, hnorm_neg m, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        Complex.conj_I, Complex.conj_ofReal] at heq
      exact mul_left_cancel₀ hr_ne heq
  · dsimp only [ϑ]; rw [hD_per m]

private lemma anticommutatorOp_fourierMajoranaAOp_bogoliubov {N : ℕ} (ϑ : ℤ → ℝ) (m q : ℤ) :
    anticommutatorOp (fourierMajoranaAOp N m) (bogoliubovMajoranaBOp N ϑ q) = 0 := by
  ext ψ; have h := DFunLike.congr_fun (anticommutatorOp_fourierMajoranaAOp_fourierMajoranaBOp
    N m q) ψ; simp only [anticommutatorOp_apply, bogoliubovMajoranaBOp_apply, LinearMap.map_smul,
    LinearMap.zero_apply] at h ⊢; rw [← smul_add, h, smul_zero]

private lemma mode_A_eq {N : ℕ} {Ω : QubitSpace N} {ϑ : ℤ → ℝ} {σ : ℤ → ℝ}
    (hmode : ∀ m, (fourierMajoranaAOp N m + (σ m * Complex.I : ℂ) •
      bogoliubovMajoranaBOp N ϑ m) Ω = 0) (q : ℤ) :
    fourierMajoranaAOp N q Ω = -((σ q : ℂ) * Complex.I) • bogoliubovMajoranaBOp N ϑ q Ω := by
  have hq : fourierMajoranaAOp N q Ω + ((σ q * Complex.I : ℂ)) •
      bogoliubovMajoranaBOp N ϑ q Ω = 0 := by
    simpa only [LinearMap.add_apply, LinearMap.smul_apply] using hmode q
  rw [eq_neg_of_add_eq_zero_left hq, neg_smul]

private lemma mode_B_eq {N : ℕ} {Ω : QubitSpace N} {ϑ : ℤ → ℝ} {σ : ℤ → ℝ}
    (hσ_sign : ∀ m, σ m = 1 ∨ σ m = -1) (hmode : ∀ m, (fourierMajoranaAOp N m +
      (σ m * Complex.I : ℂ) • bogoliubovMajoranaBOp N ϑ m) Ω = 0) (q : ℤ) :
    bogoliubovMajoranaBOp N ϑ q Ω = ((σ q : ℂ) * Complex.I) • fourierMajoranaAOp N q Ω := by
  rw [mode_A_eq hmode q, smul_smul]; rcases hσ_sign q with h | h <;> simp [h]

private lemma bogoliubov_anticommutator_inner {N : ℕ} {Ω : QubitSpace N} (hΩ : IsNormalizedState Ω)
    {P : Prop} [Decidable P] (A B : ℤ → QubitSpace N →ₗ[ℂ] QubitSpace N) (c : ℤ → ℂ)
    (hanti : ∀ m q, A m (B q Ω) + B q (A m Ω) = 0)
    (hA_adj : ∀ m, LinearMap.adjoint (A m) = A (-m))
    (hB_adj : ∀ m, LinearMap.adjoint (B m) = B (-m)) (hc_even : ∀ m, c (-m) = c m)
    (hc_norm : ∀ m, c m * starRingEnd ℂ (c m) = 1) (hrelA : ∀ m, A m Ω = -(c m) • B m Ω)
    (hrelB : ∀ m, B m Ω = (c m) • A m Ω) {m q : ℤ}
    (hcar : anticommutatorOp (A m) (A q) = if P then (2 : ℂ) • LinearMap.id else 0) :
    ⟪Ω, (A m ∘ₗ A q) Ω⟫_ℂ = if P then 1 else 0 := by
  have hsym : ⟪Ω, (A m ∘ₗ A q) Ω⟫_ℂ = ⟪Ω, (A q ∘ₗ A m) Ω⟫_ℂ := by
    rw [LinearMap.comp_apply, hrelA q, LinearMap.map_smul, inner_smul_right,
      eq_neg_of_add_eq_zero_left (hanti m q), inner_neg_right, ← LinearMap.adjoint_inner_left,
      hB_adj, hrelB (-q), hc_even q, inner_smul_left, ← LinearMap.adjoint_inner_right, hA_adj,
      neg_neg, neg_mul_neg, ← mul_assoc, hc_norm q, one_mul, LinearMap.comp_apply]
  have h0 := congr_arg (fun T ↦ ⟪Ω, (T : QubitSpace N →ₗ[ℂ] QubitSpace N) Ω⟫_ℂ) hcar
  rw [anticommutatorOp_def, LinearMap.add_apply, inner_add_right, ← hsym] at h0
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0); split_ifs at h0 ⊢ <;> simp only [
    LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply, inner_smul_right,
    inner_zero_right, hΩ.inner_self_eq_one, mul_one] at h0 <;> linear_combination h0

/-- Bogoliubov ground-state pure-$a$ momentum correlator (`\eqref{aabbk}`):
$\langle \Omega | a(m) a(q) | \Omega \rangle = \delta_{m + q \equiv 0 \pmod N}$. -/
theorem inner_fourierMajoranaAOp_comp_bogoliubov {N : ℕ} (hN : 1 ≤ N) {Ω : QubitSpace N}
    (hΩ : IsNormalizedState Ω) {ϑ : ℤ → ℝ}
    (hϑ_odd : ∀ m, Complex.exp (Complex.I * (ϑ (-m) : ℂ)) =
      Complex.exp (-Complex.I * (ϑ m : ℂ)))
    {σ : ℤ → ℝ} (hσ_even : ∀ m, σ (-m) = σ m) (hσ_sign : ∀ m, σ m = 1 ∨ σ m = -1)
    (hmode : ∀ m,
      (fourierMajoranaAOp N m + (σ m * Complex.I : ℂ) • bogoliubovMajoranaBOp N ϑ m) Ω = 0)
    (m q : ℤ) : ⟪Ω, (fourierMajoranaAOp N m ∘ₗ fourierMajoranaAOp N q) Ω⟫_ℂ =
      if (m + q) % (N : ℤ) = 0 then 1 else 0 :=
  bogoliubov_anticommutator_inner hΩ (fourierMajoranaAOp N) (bogoliubovMajoranaBOp N ϑ)
    (fun r ↦ (σ r : ℂ) * Complex.I)
    (fun a b ↦ DFunLike.congr_fun (anticommutatorOp_fourierMajoranaAOp_bogoliubov ϑ a b) Ω)
    (adjoint_fourierMajoranaAOp N) (adjoint_bogoliubovMajoranaBOp N hϑ_odd)
    (fun r ↦ by rw [hσ_even r]) (fun r ↦ by rcases hσ_sign r with h | h <;> simp [h])
    (mode_A_eq hmode) (mode_B_eq hσ_sign hmode) (anticommutatorOp_fourierMajoranaAOp hN m q)

private lemma int_periodic_shift_alpha {α : Type*} (f : ℤ → α) {N : ℕ}
    (hper : ∀ m, f (m + N) = f m) (k x : ℤ) : f (x + k * (N : ℤ)) = f x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [show x + ((k + 1 : ℤ) * (N : ℤ)) = (x + k * (N : ℤ)) + N by ring, hper, ih]
  | pred k ih =>
    have hs := hper (x + (-(k : ℤ) - 1) * (N : ℤ))
    rw [show (x + (-(k : ℤ) - 1) * (N : ℤ)) + N = x + (-(k : ℤ)) * (N : ℤ) by ring] at hs
    rw [← hs, ih]

private lemma inner_bogoliubovMajoranaBOp_comp {N : ℕ} (hN : 1 ≤ N) {Ω : QubitSpace N}
    (hΩ : IsNormalizedState Ω) {ϑ : ℤ → ℝ}
    (hϑ_odd : ∀ m, Complex.exp (Complex.I * (ϑ (-m) : ℂ)) =
      Complex.exp (-Complex.I * (ϑ m : ℂ)))
    (hϑ_per : ∀ m, Complex.exp (Complex.I * (ϑ (m + N) : ℂ)) =
      Complex.exp (Complex.I * (ϑ m : ℂ)))
    {σ : ℤ → ℝ} (hσ_even : ∀ m, σ (-m) = σ m) (hσ_sign : ∀ m, σ m = 1 ∨ σ m = -1)
    (hmode : ∀ m, (fourierMajoranaAOp N m +
      (σ m * Complex.I : ℂ) • bogoliubovMajoranaBOp N ϑ m) Ω = 0) (m q : ℤ) :
    ⟪Ω, (bogoliubovMajoranaBOp N ϑ m ∘ₗ bogoliubovMajoranaBOp N ϑ q) Ω⟫_ℂ =
      if (m + q) % (N : ℤ) = 0 then 1 else 0 :=
  bogoliubov_anticommutator_inner hΩ (bogoliubovMajoranaBOp N ϑ) (fourierMajoranaAOp N)
    (fun r ↦ -((σ r : ℂ) * Complex.I)) (fun a b ↦ by
      have h := DFunLike.congr_fun (anticommutatorOp_fourierMajoranaAOp_bogoliubov ϑ b a) Ω
      simp only [anticommutatorOp_apply, LinearMap.zero_apply] at h; rw [add_comm]; exact h)
    (adjoint_bogoliubovMajoranaBOp N hϑ_odd) (adjoint_fourierMajoranaAOp N)
    (fun r ↦ by rw [hσ_even r]) (fun r ↦ by rcases hσ_sign r with h | h <;> simp [h])
    (fun r ↦ by rw [neg_neg, mode_B_eq hσ_sign hmode r]) (mode_A_eq hmode)
    ((bogoliubov_preserves_conj_and_CAR hN hϑ_odd hϑ_per).2.1 m q)

private lemma fourierMajoranaBOp_eq_exp_bogoliubov (N : ℕ) (ϑ : ℤ → ℝ) (r : ℤ) :
    fourierMajoranaBOp N r = Complex.exp (-Complex.I * (ϑ r : ℂ)) •
      bogoliubovMajoranaBOp N ϑ r := by
  rw [bogoliubovMajoranaBOp_def, smul_smul, ← Complex.exp_add]; simp

/-- Bogoliubov ground-state pure-$b$ momentum correlator (`\eqref{aabbk}`):
$\langle \Omega | b(m) b(q) | \Omega \rangle = \delta_{m + q \equiv 0 \pmod N}$. -/
theorem inner_fourierMajoranaBOp_comp_bogoliubov {N : ℕ} (hN : 1 ≤ N) {Ω : QubitSpace N}
    (hΩ : IsNormalizedState Ω) {ϑ : ℤ → ℝ}
    (hϑ_odd : ∀ m, Complex.exp (Complex.I * (ϑ (-m) : ℂ)) =
      Complex.exp (-Complex.I * (ϑ m : ℂ)))
    (hϑ_per : ∀ m, Complex.exp (Complex.I * (ϑ (m + N) : ℂ)) =
      Complex.exp (Complex.I * (ϑ m : ℂ)))
    {σ : ℤ → ℝ} (hσ_even : ∀ m, σ (-m) = σ m) (hσ_sign : ∀ m, σ m = 1 ∨ σ m = -1)
    (hmode : ∀ m, (fourierMajoranaAOp N m +
      (σ m * Complex.I : ℂ) • bogoliubovMajoranaBOp N ϑ m) Ω = 0) (m q : ℤ) :
    ⟪Ω, (fourierMajoranaBOp N m ∘ₗ fourierMajoranaBOp N q) Ω⟫_ℂ =
      if (m + q) % (N : ℤ) = 0 then 1 else 0 := by
  rw [fourierMajoranaBOp_eq_exp_bogoliubov N ϑ m, fourierMajoranaBOp_eq_exp_bogoliubov N ϑ q,
    LinearMap.comp_smul, LinearMap.smul_comp, smul_smul, LinearMap.smul_apply, inner_smul_right,
    inner_bogoliubovMajoranaBOp_comp hN hΩ hϑ_odd hϑ_per hσ_even hσ_sign hmode]
  split_ifs with hmod
  · obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hmod
    have hq_exp : Complex.exp (Complex.I * (ϑ q : ℂ)) = Complex.exp (-Complex.I * (ϑ m : ℂ)) := by
      rw [show q = -m + t * (N : ℤ) by linarith]
      exact (int_periodic_shift_alpha (fun r ↦ Complex.exp (Complex.I * (ϑ r : ℂ)))
        hϑ_per t (-m)).trans (hϑ_odd m)
    have hq_neg : Complex.exp (-Complex.I * (ϑ q : ℂ)) = Complex.exp (Complex.I * (ϑ m : ℂ)) := by
      have hinv := congr_arg Inv.inv hq_exp
      simpa only [← Complex.exp_neg, neg_mul, neg_neg] using hinv
    rw [hq_neg, ← Complex.exp_add,
      show Complex.I * (ϑ m : ℂ) + -Complex.I * (ϑ m : ℂ) = 0 by ring, Complex.exp_zero, mul_one]
  · simp

/-- Bogoliubov ground-state mixed correlator (`\eqref{abk}`):
$\langle \Omega | i \tilde b(m) a(q) | \Omega \rangle =
\sigma(m)\,\delta_{m + q \equiv 0 \pmod N}$. -/
theorem inner_I_smul_bogoliubovMajoranaBOp_comp_fourierMajoranaAOp {N : ℕ} (hN : 1 ≤ N)
    {Ω : QubitSpace N} (hΩ : IsNormalizedState Ω) {ϑ : ℤ → ℝ}
    (hϑ_odd : ∀ m, Complex.exp (Complex.I * (ϑ (-m) : ℂ)) =
      Complex.exp (-Complex.I * (ϑ m : ℂ)))
    (hϑ_per : ∀ m, Complex.exp (Complex.I * (ϑ (m + N) : ℂ)) =
      Complex.exp (Complex.I * (ϑ m : ℂ)))
    {σ : ℤ → ℝ} (hσ_even : ∀ m, σ (-m) = σ m) (hσ_per : ∀ m, σ (m + N) = σ m)
    (hσ_sign : ∀ m, σ m = 1 ∨ σ m = -1) (hmode : ∀ m,
      (fourierMajoranaAOp N m + (σ m * Complex.I : ℂ) • bogoliubovMajoranaBOp N ϑ m) Ω = 0)
    (m q : ℤ) : ⟪Ω, (Complex.I • (bogoliubovMajoranaBOp N ϑ m ∘ₗ fourierMajoranaAOp N q)) Ω⟫_ℂ =
      if (m + q) % (N : ℤ) = 0 then (σ m : ℂ) else 0 := by
  rw [LinearMap.smul_apply, LinearMap.comp_apply, mode_A_eq hmode q, LinearMap.map_smul,
    inner_smul_right, inner_smul_right, ← LinearMap.comp_apply,
    inner_bogoliubovMajoranaBOp_comp hN hΩ hϑ_odd hϑ_per hσ_even hσ_sign hmode]
  split_ifs with hmod
  · obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hmod; rw [show q = -m + t * (N : ℤ) by linarith,
      int_periodic_shift_alpha σ hσ_per, hσ_even, mul_one, mul_neg, mul_comm (σ m : ℂ), ← mul_assoc,
      ← neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  · simp

/-- Bogoliubov Majorana Green's function (`\eqref{Gk}`):
$\langle \Omega | i b(m) a(-m) | \Omega \rangle = \sigma(m)\, e^{-i\vartheta(m)}$. -/
theorem inner_I_smul_fourierMajoranaBOp_comp_fourierMajoranaAOp_bogoliubov {N : ℕ} (hN : 1 ≤ N)
    {Ω : QubitSpace N} (hΩ : IsNormalizedState Ω) {ϑ : ℤ → ℝ}
    (hϑ_odd : ∀ m, Complex.exp (Complex.I * (ϑ (-m) : ℂ)) =
      Complex.exp (-Complex.I * (ϑ m : ℂ)))
    (hϑ_per : ∀ m, Complex.exp (Complex.I * (ϑ (m + N) : ℂ)) =
      Complex.exp (Complex.I * (ϑ m : ℂ)))
    {σ : ℤ → ℝ} (hσ_even : ∀ m, σ (-m) = σ m) (hσ_per : ∀ m, σ (m + N) = σ m)
    (hσ_sign : ∀ m, σ m = 1 ∨ σ m = -1) (hmode : ∀ m,
      (fourierMajoranaAOp N m + (σ m * Complex.I : ℂ) • bogoliubovMajoranaBOp N ϑ m) Ω = 0)
    (m : ℤ) : ⟪Ω, (Complex.I • (fourierMajoranaBOp N m ∘ₗ fourierMajoranaAOp N (-m))) Ω⟫_ℂ =
      (σ m : ℂ) * Complex.exp (-Complex.I * (ϑ m : ℂ)) := by
  rw [fourierMajoranaBOp_eq_exp_bogoliubov N ϑ m, LinearMap.smul_comp, smul_comm Complex.I,
    LinearMap.smul_apply, inner_smul_right,
    inner_I_smul_bogoliubovMajoranaBOp_comp_fourierMajoranaAOp hN hΩ hϑ_odd hϑ_per hσ_even hσ_per
      hσ_sign hmode, add_neg_cancel, Int.zero_emod, ite_eq_left_iff.mpr (by simp), mul_comm]

private lemma fourierMajorana_mode_zero_of_site {N : ℕ} {ψ : QubitSpace N} {c : ℂ}
    (hsite : ∀ n : Fin N, majoranaAOp n ψ = c • majoranaBOp n ψ) (m : ℤ) :
    (fourierMajoranaAOp N m + (-c) • bogoliubovMajoranaBOp N (fun _ ↦ 0) m) ψ = 0 := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, fourierMajoranaAOp_apply,
    bogoliubovMajoranaBOp_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    fourierMajoranaBOp_apply, smul_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun n _ ↦ by rw [hsite n, smul_smul, ← add_smul,
    show _ * c + -c * (1 * _) = 0 by ring, zero_smul]

/-- Joint non-vacuity witness: `fockVacuumState N` is normalized and annihilates the Bogoliubov
mode at $\vartheta = 0$, $\sigma = -1$. -/
theorem fockVacuumState_isNormalizedState_and_bogoliubovMode (N : ℕ) :
    IsNormalizedState (fockVacuumState N) ∧ ∀ m : ℤ, (fourierMajoranaAOp N m +
      ((-1 : ℝ) * Complex.I : ℂ) • bogoliubovMajoranaBOp N (fun _ ↦ 0) m) (fockVacuumState N) = 0 :=
  ⟨by rw [fockVacuumState_def]; exact isNormalizedState_ket _, fun m ↦ by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] using
      fourierMajorana_mode_zero_of_site (c := Complex.I)
        (fun n ↦ majoranaAOp_fockVacuumState_eq_I_smul_majoranaBOp n) m⟩

/-- Joint non-vacuity witness: `ket (fun _ : Fin N ↦ false)` is normalized and annihilates the
Bogoliubov mode at $\vartheta = 0$, $\sigma = +1$. -/
theorem ket_false_isNormalizedState_and_bogoliubovMode (N : ℕ) :
    IsNormalizedState (ket (fun _ : Fin N ↦ false)) ∧ ∀ m : ℤ, (fourierMajoranaAOp N m +
      ((1 : ℝ) * Complex.I : ℂ) • bogoliubovMajoranaBOp N (fun _ ↦ 0) m)
        (ket (fun _ : Fin N ↦ false)) = 0 :=
  ⟨isNormalizedState_ket _, fun m ↦ by
    simpa only [Complex.ofReal_one, one_mul, neg_neg] using
      fourierMajorana_mode_zero_of_site (c := -Complex.I) (fun n ↦ by
        have hp : (∏ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.1 < n.1), (bitSpin (bitFlip n
            (fun _ : Fin N ↦ false) l) : ℂ)) = 1 := Finset.prod_eq_one fun l hl ↦ by
          simp [bitFlip_ne _ (ne_of_lt (show l < n from (Finset.mem_filter.mp hl).2))]
        rw [majoranaAOp_apply, majoranaBOp_apply, pauliYOp_ket, pauliXOp_ket, LinearMap.map_smul]
        simp only [jordanWignerStringOp_ket, hp, bitSpin_false, Complex.ofReal_one, mul_one,
          one_smul, smul_smul]; congr 1
        rw [mul_left_comm, neg_mul, Complex.I_mul_I, neg_neg, mul_one]) m⟩

/-- Concrete nontrivial even-$N$ ferromagnetic / disorder-line Bogoliubov witness ($N = 2$,
$\gamma = 1$, $h = 0$, $\vartheta(0) = 0$, $\vartheta(1) = \pi$): the entangled singlet state
$\Omega = \frac{1}{\sqrt{2}}(|10\rangle + |01\rangle)$ is normalized, satisfies
`hϑ_odd`, `hϑ_per`, `hD`, and `hmode` simultaneously with $\sigma \equiv +1$. -/
theorem bogoliubovMode_even_two_witness :
    let ϑ : ℤ → ℝ := fun m ↦ if m % 2 = 0 then 0 else Real.pi
    let Ω : QubitSpace 2 :=
      ((1 / Real.sqrt 2 : ℝ) : ℂ) •
        (ket (fun i : Fin 2 ↦ if i = 0 then false else true) +
          ket (fun i : Fin 2 ↦ if i = 0 then true else false))
    IsNormalizedState Ω ∧
      (∀ m, Complex.exp (Complex.I * (ϑ (-m) : ℂ)) = Complex.exp (-Complex.I * (ϑ m : ℂ))) ∧
      (∀ m, Complex.exp (Complex.I * (ϑ (m + (2 : ℕ)) : ℂ)) = Complex.exp (Complex.I * (ϑ m : ℂ))) ∧
      (∀ m : Fin 2, xyDispersionSymbol 1 0 (waveNumber 2 m) =
        (Real.sqrt (Complex.normSq (xyDispersionSymbol 1 0 (waveNumber 2 m))) : ℂ) *
          Complex.exp (Complex.I * (ϑ m : ℂ))) ∧
      (∀ m : ℤ, (fourierMajoranaAOp 2 m + ((1 : ℝ) * Complex.I : ℂ) •
        bogoliubovMajoranaBOp 2 ϑ m) Ω = 0) := by
  intro ϑ Ω
  have hϑ_odd : ∀ m, Complex.exp (Complex.I * (ϑ (-m) : ℂ)) =
      Complex.exp (-Complex.I * (ϑ m : ℂ)) := fun m ↦ by
    dsimp [ϑ]
    by_cases hm : m % 2 = 0
    · have hneg : (-m) % 2 = 0 := by omega
      simp [hm, hneg]
    · have hneg : (-m) % 2 ≠ 0 := by omega
      simp only [hm, hneg, ↓reduceIte, neg_mul, Complex.exp_neg,
        show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring, Complex.exp_pi_mul_I]
      norm_num
  have hϑ_per : ∀ m, Complex.exp (Complex.I * (ϑ (m + (2 : ℕ)) : ℂ)) =
      Complex.exp (Complex.I * (ϑ m : ℂ)) := fun m ↦ by
    dsimp only [ϑ]; simp only [show (m + (2 : ℕ)) % 2 = m % 2 by omega]
  have hD : ∀ m : Fin 2, xyDispersionSymbol 1 0 (waveNumber 2 m) =
      (Real.sqrt (Complex.normSq (xyDispersionSymbol 1 0 (waveNumber 2 m))) : ℂ) *
        Complex.exp (Complex.I * (ϑ m : ℂ)) := fun m ↦ by
    fin_cases m
    · simp [ϑ, xyDispersionSymbol_def, waveNumber_def]
    · have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
        rw [mul_comm]; exact Complex.exp_pi_mul_I
      change xyDispersionSymbol 1 0 (waveNumber 2 1) =
        (Real.sqrt (Complex.normSq (xyDispersionSymbol 1 0 (waveNumber 2 1))) : ℂ) *
          Complex.exp (Complex.I * (ϑ 1 : ℂ))
      simp [ϑ, xyDispersionSymbol_def, waveNumber_def, hexp]
  have hnorm : IsNormalizedState Ω := by
    let e0 : QubitSpace 2 := ket (fun i : Fin 2 ↦ if i = 0 then false else true)
    let e1 : QubitSpace 2 := ket (fun i : Fin 2 ↦ if i = 0 then true else false)
    have hne : (fun i : Fin 2 ↦ if i = 0 then false else true) ≠
        (fun i : Fin 2 ↦ if i = 0 then true else false) := fun h ↦ by
      have := congr_fun h 0; simp at this
    have horth : ⟪e0, e1⟫_ℂ = 0 := inner_ket_of_ne hne
    have horth' : ⟪e1, e0⟫_ℂ = 0 := by
      rw [← Complex.conj_conj ⟪e1, e0⟫_ℂ, inner_conj_symm, horth, map_zero]
    have hinner : ⟪Ω, Ω⟫_ℂ = 1 := by
      rw [show Ω = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (e0 + e1) by rfl,
        inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
        inner_ket_self, inner_ket_self, horth, horth', add_zero, zero_add]
      have hsqrt : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) * 2 = 1 := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hsqrt_c : (((1 / Real.sqrt 2 : ℝ) : ℂ)) * ((1 / Real.sqrt 2 : ℝ) : ℂ) * 2 = 1 := by
        exact_mod_cast hsqrt
      simp only [Complex.conj_ofReal]; linear_combination hsqrt_c
    rw [isNormalizedState_iff]
    have hsq : ((‖Ω‖ ^ 2 : ℝ) : ℂ) = 1 := by simpa [inner_self_eq_norm_sq_to_K] using hinner
    have hsqR : ‖Ω‖ ^ 2 = 1 := by exact_mod_cast hsq
    nlinarith [norm_nonneg Ω]
  have hmode : ∀ m : ℤ, (fourierMajoranaAOp 2 m + ((1 : ℝ) * Complex.I : ℂ) •
      bogoliubovMajoranaBOp 2 ϑ m) Ω = 0 := by
    have hm0 : (fourierMajoranaAOp 2 0 + ((1 : ℝ) * Complex.I : ℂ) •
        bogoliubovMajoranaBOp 2 ϑ 0) Ω = 0 := by
      ext x
      simp only [LinearMap.add_apply, LinearMap.smul_apply, PiLp.add_apply, PiLp.smul_apply,
        fourierMajoranaAOp_apply, bogoliubovMajoranaBOp_apply, fourierMajoranaBOp_apply,
        majoranaAOp_apply, majoranaBOp_apply, jordanWignerStringOp_apply, pauliXOp_apply,
        pauliYOp_apply, Ω, ϑ, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, waveNumber_def]
      rcases Bool.eq_false_or_eq_true (x 0) with h0 | h0 <;>
        rcases Bool.eq_false_or_eq_true (x 1) with h1 | h1 <;>
        simp only [Nat.cast_ofNat, one_div, Complex.ofReal_inv, Int.cast_zero, mul_zero,
          zero_div, Complex.ofReal_zero, CharP.cast_eq_zero, Complex.exp_zero, pow_zero,
          not_lt_zero, Finset.filter_false, bitSpin_def, Finset.prod_empty, Fin.isValue,
          Bool.ite_true_right, Bool.or_false, bitFlip_apply, h0, Bool.not_true, ket_apply,
          funext_iff, Fin.forall_fin_two, Function.update_self, decide_true, ne_eq, one_ne_zero,
          not_false_eq_true, Function.update_of_ne, h1, decide_false, Bool.not_false, and_self,
          and_true, and_false, ↓reduceIte, Bool.ite_false_right,
          Bool.and_true, Bool.false_eq_true, Bool.true_eq_false, add_zero, smul_eq_mul, mul_one,
          one_mul, Nat.cast_one, Complex.ofReal_one, pow_one, Order.lt_one_iff,
          Fin.val_eq_zero_iff, Finset.prod_filter, Finset.prod_ite_eq', Finset.mem_univ,
          Complex.ofReal_neg, zero_ne_one, zero_add, neg_mul, mul_neg, neg_neg,
          EuclideanDomain.zero_mod, PiLp.zero_apply]
      all_goals ring_nf
      rw [Complex.I_sq]; ring
    have hm1 : (fourierMajoranaAOp 2 1 + ((1 : ℝ) * Complex.I : ℂ) •
        bogoliubovMajoranaBOp 2 ϑ 1) Ω = 0 := by
      ext x
      have hexp_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
        rw [mul_comm]; exact Complex.exp_pi_mul_I
      simp only [LinearMap.add_apply, LinearMap.smul_apply, PiLp.add_apply, PiLp.smul_apply,
        fourierMajoranaAOp_apply, bogoliubovMajoranaBOp_apply, fourierMajoranaBOp_apply,
        majoranaAOp_apply, majoranaBOp_apply, jordanWignerStringOp_apply, pauliXOp_apply,
        pauliYOp_apply, Ω, ϑ, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, waveNumber_def]
      rcases Bool.eq_false_or_eq_true (x 0) with h0 | h0 <;>
        rcases Bool.eq_false_or_eq_true (x 1) with h1 | h1 <;>
        simp only [Nat.cast_ofNat, one_div, Complex.ofReal_inv, Int.cast_one, mul_one, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, mul_div_cancel_left₀, CharP.cast_eq_zero,
          Complex.ofReal_zero, mul_zero, Complex.exp_zero, pow_zero, not_lt_zero,
          Finset.filter_false, bitSpin_def, Finset.prod_empty, Fin.isValue, Bool.ite_true_right,
          Bool.or_false, bitFlip_apply, h0, Bool.not_true, ket_apply, funext_iff,
          Fin.forall_fin_two, Function.update_self, decide_true, one_ne_zero,
          Function.update_of_ne, h1, decide_false, Bool.not_false, and_self, and_true, and_false,
          ↓reduceIte, Bool.ite_false_right, Bool.and_true, Bool.false_eq_true, Bool.true_eq_false,
          add_zero, smul_eq_mul, one_mul, Nat.cast_one, Complex.ofReal_one, hexp_pi, pow_one,
          Order.lt_one_iff, Fin.val_eq_zero_iff, Finset.prod_filter, Finset.prod_ite_eq',
          Finset.mem_univ, Complex.ofReal_neg, zero_ne_one, zero_add, neg_mul, mul_neg, neg_neg,
          add_neg_cancel, Int.one_emod_two, PiLp.zero_apply]
      ring_nf; rw [Complex.I_sq]; ring
    intro m
    have hper_op : ∀ r : ℤ, fourierMajoranaAOp 2 (r + (2 : ℕ)) +
        ((1 : ℝ) * Complex.I : ℂ) • bogoliubovMajoranaBOp 2 ϑ (r + (2 : ℕ)) =
        fourierMajoranaAOp 2 r + ((1 : ℝ) * Complex.I : ℂ) • bogoliubovMajoranaBOp 2 ϑ r := by
      intro r
      rw [fourierMajoranaAOp_add_nat (by norm_num), bogoliubovMajoranaBOp_def,
        bogoliubovMajoranaBOp_def, hϑ_per r, fourierMajoranaBOp_add_nat (by norm_num)]
    have hshift := int_periodic_shift_alpha
      (fun r ↦ (fourierMajoranaAOp 2 r + ((1 : ℝ) * Complex.I : ℂ) •
        bogoliubovMajoranaBOp 2 ϑ r) Ω) (fun r ↦ by rw [hper_op r]) (-(m / 2)) m
    have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
    have hrm : m + -(m / 2) * (2 : ℕ) = m % 2 := by omega
    rcases hmod with h0 | h1
    · rw [← hshift, hrm, h0]; exact hm0
    · rw [← hshift, hrm, h1]; exact hm1
  exact ⟨hnorm, hϑ_odd, hϑ_per, hD, hmode⟩

/-- Reversed disorder-line generating symbol (`\eqref{D+D-}`): substituting $c \mapsto -c$
and $z \mapsto z^{-1}$ in `disorderLineGeneratingSymbol` gives $(z - c)/(1 - cz)$. -/
theorem disorderLineGeneratingSymbol_neg_inv (c z : ℂ) (hz : z ≠ 0) :
    disorderLineGeneratingSymbol (-c) z⁻¹ = (z - c) / (1 - c * z) := by
  rw [disorderLineGeneratingSymbol_def]; field_simp [hz]; ring

/-- Field-reversal Fourier coefficient duality (`\eqref{D+D-}`): for $|c| < 1$ and
$r \in \mathbb{Z}$, $G_r = (-1)^{r-1} \tilde G_{-r}$. -/
theorem fourierIntegral_disorderLineGeneratingSymbol_neg_field {c : ℝ} (hc : |c| < 1) (r : ℤ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ k in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) *
          disorderLineGeneratingSymbol (c : ℂ) (Complex.exp (Complex.I * (k : ℂ))) =
      ((-1 : ℂ) ^ (r - 1)) * (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ k in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (k : ℂ) * ((-r : ℤ) : ℂ)) *
          ((Complex.exp (Complex.I * (k : ℂ)) - (c : ℂ)) /
            (1 - (c : ℂ) * Complex.exp (Complex.I * (k : ℂ))))) := by
  have hneg : ∫ k in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * ((-r : ℤ) : ℂ)) *
        ((Complex.exp (Complex.I * (k : ℂ)) - (c : ℂ)) /
          (1 - (c : ℂ) * Complex.exp (Complex.I * (k : ℂ)))) =
      ∫ k in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) *
        disorderLineGeneratingSymbol ((-c : ℝ) : ℂ) (Complex.exp (Complex.I * (k : ℂ))) := by
    nth_rw 2 [← neg_neg Real.pi]; rw [← intervalIntegral.integral_comp_neg (a := -Real.pi)]
    refine intervalIntegral.integral_congr fun k _ ↦ ?_
    rw [← disorderLineGeneratingSymbol_neg_inv (c : ℂ) _ (Complex.exp_ne_zero _)]
    refine congrArg₂ (· * ·) (by congr 1; push_cast; ring) ?_
    rw [Complex.ofReal_neg c]
    refine congrArg (disorderLineGeneratingSymbol (-(c : ℂ))) ?_
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  rw [hneg, fourierIntegral_disorderLineGeneratingSymbol hc r,
    fourierIntegral_disorderLineGeneratingSymbol (c := -c) (by simpa [abs_neg] using hc) r]
  split_ifs with hr0 hrpos
  · subst hr0; simp [Complex.ofReal_neg]
  · rw [show (-1 : ℂ) ^ (r - 1) = (-1 : ℂ) ^ (r.toNat - 1) by
        rw [show r - 1 = ((r.toNat - 1 : ℕ) : ℤ) by omega, zpow_natCast],
      Complex.ofReal_neg, neg_sq, show (-(c : ℂ)) ^ (r.toNat - 1) =
        (-1 : ℂ) ^ (r.toNat - 1) * (c : ℂ) ^ (r.toNat - 1) by rw [← mul_pow, neg_one_mul]]
    have hsq : ((-1 : ℂ) ^ (r.toNat - 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linear_combination
      -((-1 : ℂ) ^ (r.toNat - 1) * (1 - (c : ℂ) ^ 2) * (c : ℂ) ^ (r.toNat - 1)) * hsq
  · rw [mul_zero]

end AppendixAMissingPieces

section AppendixBCrossCheck

/-- 2-point $b$-$a$ Majorana Green's function for $j < i$ (`\eqref{MajGFmnL}`):
$\langle \Psi^\pm(\theta) | i b_i a_j | \Psi^\pm(\theta) \rangle = 0$ whenever $j < i$. -/
theorem inner_I_smul_majoranaBOp_comp_majoranaAOp_of_gt {N : ℕ} (s : Bool) (θ : ℝ) {i j : Fin N}
    (hij : j < i) :
    ⟪disorderLineSpinState N s θ,
      (Complex.I • (majoranaBOp i ∘ₗ majoranaAOp j)) (disorderLineSpinState N s θ)⟫_ℂ = 0 := by
  rw [majoranaBOp_comp_majoranaAOp i j, smul_neg, LinearMap.neg_apply, inner_neg_right,
    inner_I_smul_majoranaAOp_comp_majoranaBOp_of_lt s θ hij, neg_zero]

/-- Appendix B generating-function cross-check (`\eqref{MajGFmnB}`, `\eqref{MajGFmnL}`,
`\eqref{DzDL}`): for $|\cos(2\theta)| < 1$ and all $i, j \in \mathrm{Fin}\,N$, the exact
Majorana bilinear average equals the Fourier integral of $G(z) = (1 + c z)/(z + c)$ at
$c = \cos(2\theta)$, $r = j - i$. -/
theorem disorderLine_majoranaBilinear_eq_generatingSymbol_fourier {N : ℕ} (s : Bool) {θ : ℝ}
    (hθ : |Real.cos (2 * θ)| < 1) (i j : Fin N) :
    ⟪disorderLineSpinState N s θ,
      (Complex.I • (majoranaBOp i ∘ₗ majoranaAOp j)) (disorderLineSpinState N s θ)⟫_ℂ =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ k in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (k : ℂ) * (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℂ)) *
          disorderLineGeneratingSymbol (Real.cos (2 * θ) : ℂ)
            (Complex.exp (Complex.I * (k : ℂ))) := by
  rw [fourierIntegral_disorderLineGeneratingSymbol hθ ((j.1 : ℤ) - (i.1 : ℤ))]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hsc : (1 : ℂ) - (Real.cos (2 * θ) : ℂ) ^ 2 = (Real.sin (2 * θ) : ℂ) ^ 2 := by
      exact_mod_cast (Real.sin_sq (2 * θ)).symm
    have : i.1 < j.1 := hij
    rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), ite_eq_left_iff.mpr (fun _ ↦ by omega),
      show ((j.1 : ℤ) - (i.1 : ℤ)).toNat - 1 = j.1 - i.1 - 1 by omega, hsc,
      inner_I_smul_majoranaBOp_comp_majoranaAOp_of_lt s θ hij]
  · simpa using inner_I_smul_majoranaBOp_comp_majoranaAOp_disorderLineSpinState s θ i
  · have : j.1 < i.1 := hji; rw [ite_eq_right_iff.mpr fun _ ↦ by omega,
      ite_eq_right_iff.mpr fun _ ↦ by omega]
    exact inner_I_smul_majoranaBOp_comp_majoranaAOp_of_gt s θ hji

end AppendixBCrossCheck

section IsotropicStringPlateau

/-- Finite-$N$ $z$-string operator $\prod_{n=L}^R \sigma_n^z$ (`\eqref{SOPz}`). -/
noncomputable def zStringOp {N : ℕ} (L R : Fin N) : QubitSpace N →ₗ[ℂ] QubitSpace N :=
  (Finset.Icc L R).noncommProd pauliZOp (pairwise_commute_pauliZOp _)

/-- Definitional expansion of `zStringOp`. -/
lemma zStringOp_def {N : ℕ} (L R : Fin N) : zStringOp L R =
    (Finset.Icc L R).noncommProd pauliZOp (pairwise_commute_pauliZOp _) := by
  dsimp only [zStringOp]

private lemma noncommProd_pauliZOp_ket_set {N : ℕ} (S : Finset (Fin N))
    (hcomm : (S : Set (Fin N)).Pairwise (Function.onFun Commute (pauliZOp (n := N))))
    (x : Fin N → Bool) :
    (S.noncommProd pauliZOp hcomm) (ket x) =
      (∏ n ∈ S, (bitSpin (x n) : ℂ)) • ket x := by
  classical induction S using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty, one_apply_eq_self, Finset.prod_empty, one_smul]
  | @insert a s has ih =>
    rw [Finset.noncommProd_insert_of_notMem s a pauliZOp hcomm has,
      mul_apply_eq_comp, ih _, LinearMap.map_smul, pauliZOp_ket, smul_smul,
      Finset.prod_insert has, mul_comm]

/-- Computational-basis eigenaction of `zStringOp`:
$\bigl(\prod_{n=L}^R \sigma_n^z\bigr)|x\rangle = \bigl(\prod_{n=L}^R s(x_n)\bigr)|x\rangle$. -/
theorem zStringOp_ket {N : ℕ} (L R : Fin N) (x : Fin N → Bool) :
    zStringOp L R (ket x) = (∏ n ∈ Finset.Icc L R, (bitSpin (x n) : ℂ)) • ket x := by
  rw [zStringOp_def]; exact noncommProd_pauliZOp_ket_set _ _ x

/-- Isotropic polarized plateau of the analytic $z$-string formula (`\eqref{OzPlateau}`):
at $\gamma = 0$ and $|h| > 1$, $\mathcal{O}_z^2 = [(h^2 - 1)/(h^2 + 0^2 - 1)]^{1/4} = 1$. -/
theorem zStringOrderSq_isotropic_eq_one {h : ℝ} (hh : 1 < |h|) :
    ((h ^ 2 - 1) / (h ^ 2 + 0 ^ 2 - 1)) ^ ((1 : ℝ) / 4) = 1 := by
  have hpos : 0 < h ^ 2 - 1 := by nlinarith [sq_abs h]
  rw [zero_pow two_ne_zero, add_zero, div_self hpos.ne', Real.one_rpow]

/-- Exact $z$-string plateau on `fullyPolarizedState N` ($h > 1$, $\gamma = 0$,
`\eqref{SOPz}`, `\eqref{OzPlateau}`):
$\langle \mathbf{0} | \prod_{n=L}^R \sigma_n^z | \mathbf{0} \rangle = 1$. -/
theorem inner_zStringOp_fullyPolarizedState {N : ℕ} (L R : Fin N) :
    ⟪fullyPolarizedState N, zStringOp L R (fullyPolarizedState N)⟫_ℂ = 1 := by
  rw [fullyPolarizedState_def, zStringOp_ket,
    Finset.prod_eq_one (fun _ _ ↦ by simp [bitSpin_false]), one_smul, inner_ket_self]

/-- Exact alternating $z$-string plateau on `fockVacuumState N` ($h < -1$, $\gamma = 0$,
`\eqref{SOPz}`, `\eqref{OzPlateau}`): for $L \le R$,
$\langle 0 | \prod_{n=L}^R \sigma_n^z | 0 \rangle = (-1)^{R - L + 1}$. -/
theorem inner_zStringOp_fockVacuumState {N : ℕ} {L R : Fin N} (hLR : L ≤ R) :
    ⟪fockVacuumState N, zStringOp L R (fockVacuumState N)⟫_ℂ = (-1 : ℂ) ^ (R.1 - L.1 + 1) := by
  rw [fockVacuumState_def, zStringOp_ket, inner_smul_right, inner_ket_self, mul_one]
  have hprod : ∏ _n ∈ Finset.Icc L R, (bitSpin true : ℂ) = (-1 : ℂ) ^ (Finset.Icc L R).card := by
    simp [bitSpin_true]
  have hcard : (Finset.Icc L R).card = R.1 - L.1 + 1 := by
    have hbij : (Finset.Icc L R).card = (Finset.Icc L.1 R.1).card := by
      refine Finset.card_bij (fun i _ ↦ i.1) (fun _ hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, by obtain ⟨_, hR⟩ := Finset.mem_Icc.mp hk; exact lt_of_le_of_lt hR R.isLt⟩,
          ?_, rfl⟩)
      · exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2⟩
      · exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2⟩
    rw [hbij, Nat.card_Icc]; omega
  rw [hprod, hcard]

/-- Exact finite-$N$ $z$-string expectation on the disorder line (`\eqref{SOPz}`, `\eqref{OzAn}`):
for $L \le R$,
$\langle \Psi^\pm(\theta) | \prod_{n=L}^R \sigma_n^z | \Psi^\pm(\theta) \rangle =
\cos^{R - L + 1}(2\theta)$. -/
theorem inner_zStringOp_disorderLineSpinState {N : ℕ} (s : Bool) (θ : ℝ) {L R : Fin N}
    (hLR : L ≤ R) :
    ⟪disorderLineSpinState N s θ, zStringOp L R (disorderLineSpinState N s θ)⟫_ℂ =
      (Real.cos (2 * θ) : ℂ) ^ (R.1 - L.1 + 1) := by
  have hact : ∀ (S : Finset (Fin N))
      (hcomm : (S : Set (Fin N)).Pairwise (Function.onFun Commute (pauliZOp (n := N))))
      (ψ : QubitSpace N) (x : Fin N → Bool),
      ((S.noncommProd pauliZOp hcomm) ψ).ofLp x =
        (∏ n ∈ S, (bitSpin (x n) : ℂ)) * ψ.ofLp x := by
    intro S hcomm ψ x; classical induction S using Finset.induction_on with
    | empty => simp [Finset.noncommProd_empty]
    | @insert a S' ha ih =>
      rw [Finset.noncommProd_insert_of_notMem S' a pauliZOp hcomm ha, mul_apply_eq_comp,
        pauliZOp_apply, ih, Finset.prod_insert ha, mul_assoc]
  rw [zStringOp_def, PiLp.inner_apply]
  let amp : Bool → ℂ := fun b ↦
    if b then (if s then (1 : ℂ) else -1) * (Real.sin θ : ℂ) else (Real.cos θ : ℂ)
  have hamp_conj : ∀ b, starRingEnd ℂ (amp b) = amp b := fun b ↦ by
    cases s <;> cases b <;> simp only [amp, Bool.false_eq_true, ↓reduceIte, map_mul, map_one,
      map_neg, Complex.conj_ofReal]
  let g : Fin N → Bool → ℂ := fun i b ↦
    amp b * amp b * (if i ∈ Finset.Icc L R then (bitSpin b : ℂ) else 1)
  have hterm_x : ∀ x : Fin N → Bool,
      ⟪(disorderLineSpinState N s θ).ofLp x,
        ((Finset.Icc L R).noncommProd pauliZOp (pairwise_commute_pauliZOp _)
          (disorderLineSpinState N s θ)).ofLp x⟫_ℂ =
      ∏ i : Fin N, g i (x i) := fun x ↦ by
    have hfil : (∏ n ∈ Finset.Icc L R, (bitSpin (x n) : ℂ)) =
        ∏ i : Fin N, (if i ∈ Finset.Icc L R then (bitSpin (x i) : ℂ) else 1) := by
      rw [← Finset.prod_filter]; congr 1; ext i; simp
    rw [hact, hfil, disorderLineSpinState_apply, RCLike.inner_apply, map_prod]
    simp only [g, Finset.prod_mul_distrib]
    rw [show (∏ i : Fin N, starRingEnd ℂ (amp (x i))) = ∏ i : Fin N, amp (x i) from
      Finset.prod_congr rfl fun i _ ↦ hamp_conj (x i)]
    ring
  rw [Finset.sum_congr rfl fun x _ ↦ hterm_x x, (Fintype.prod_sum g).symm]
  have hcos : (Real.cos (2 * θ) : ℂ) = (Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 := by
    exact_mod_cast Real.cos_two_mul' θ
  have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hsite : ∀ i : Fin N, (∑ b : Bool, g i b) =
      if i ∈ Finset.Icc L R then (Real.cos (2 * θ) : ℂ) else 1 := fun i ↦ by
    by_cases hi : i ∈ Finset.Icc L R <;> cases s <;>
      simp only [g, hi, ↓reduceIte, Bool.false_eq_true, Fintype.sum_bool, amp, bitSpin_false,
        bitSpin_true, Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg, one_mul,
        neg_one_mul] <;>
      first | linear_combination -hcos | linear_combination hsc
  simp_rw [hsite, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have hcard : (Finset.Icc L R).card = R.1 - L.1 + 1 := by
    have hbij : (Finset.Icc L R).card = (Finset.Icc L.1 R.1).card := by
      refine Finset.card_bij (fun i _ ↦ i.1) (fun _ hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, by obtain ⟨_, hR⟩ := Finset.mem_Icc.mp hk; exact lt_of_le_of_lt hR R.isLt⟩,
          ?_, rfl⟩)
      · exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2⟩
      · exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2⟩
    rw [hbij, Nat.card_Icc]; omega
  rw [hcard]

/-- Vanishing of the $z$-string order parameter $\mathcal{O}_z = 0$ on the disorder line (`|h| < 1`)
for any $|\cos(2\theta)| < 1$ (`\eqref{OzAn}`, `Bulk-Majorana-DL.tex:475`). -/
theorem tendsto_inner_zStringOp_disorderLineSpinState (s : Bool) {θ : ℝ}
    (hθ : |Real.cos (2 * θ)| < 1) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ⟪disorderLineSpinState (n + 1) s θ,
          zStringOp (0 : Fin (n + 1)) (Fin.last n) (disorderLineSpinState (n + 1) s θ)⟫_ℂ)
      Filter.atTop (nhds 0) := by
  have hnorm : ‖(Real.cos (2 * θ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hθ
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (Real.cos (2 * θ) : ℂ) ^ (n + 1))
      Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm).comp (Filter.tendsto_add_atTop_nat 1)
  refine hlim.congr fun n ↦ ?_
  rw [inner_zStringOp_disorderLineSpinState s θ (Fin.zero_le _)]
  simp

private lemma noncommProd_pauliYOp_ket_false {N : ℕ} (S : Finset (Fin N))
    (hcomm : (S : Set (Fin N)).Pairwise (Function.onFun Commute (pauliYOp (n := N))))
    (x : Fin N → Bool) (hx : ∀ i ∈ S, x i = false) :
    (S.noncommProd pauliYOp hcomm) (ket x) =
      (Complex.I ^ S.card) • ket (fun i ↦ if i ∈ S then true else x i) := by
  classical induction S using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty, one_apply_eq_self, Finset.card_empty, pow_zero, one_smul]; simp
  | @insert a s has ih =>
    rw [Finset.noncommProd_insert_of_notMem s a pauliYOp hcomm has, mul_apply_eq_comp,
      ih _ (fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)),
      LinearMap.map_smul, pauliYOp_ket, smul_smul, Finset.card_insert_of_notMem has, pow_succ',
      show (if a ∈ s then true else x a) = false by simp [has, hx a (Finset.mem_insert_self a s)],
      bitSpin_false, Complex.ofReal_one, mul_one]
    refine congrArg₂ (· • ket ·) (by ring) (funext fun i ↦ by
      by_cases hia : i = a <;>
        simp [hia, bitFlip_same, bitFlip_ne, has, hx a (Finset.mem_insert_self a s)])

/-- Reversed-field polarized ground eigenstate (`fockVacuumState N`) of the isotropic periodic
$XY$ chain ($N \ge 2$, $\gamma = 0$). -/
theorem xySpinHamiltonianPeriodic_fockVacuumState {N : ℕ} (hN : 2 ≤ N) (h : ℝ) :
    xySpinHamiltonianPeriodic (N := N) 0 h (fockVacuumState N) =
      ((N : ℂ) * (h : ℂ) / 2) • fockVacuumState N := by
  have hpr : properInversionOp N (fullyPolarizedState N) =
      (Complex.I ^ N) • fockVacuumState N := by
    rw [fullyPolarizedState_def, fockVacuumState_def, properInversionOp_def, LinearMap.comp_apply]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_restrictScalars]
    have hb : WithLp.toLp 2 (fun x : Fin N → Bool ↦ starRingEnd ℂ ((ket fun _ ↦ false).ofLp x)) =
        ket (fun _ ↦ false) := by ext x; simp [ket_apply]
    rw [hb, noncommProd_pauliYOp_ket_false Finset.univ
        (fun _ _ _ _ _ ↦ sub_eq_zero.mp (commutatorOp_pauliYOp _ _)) (fun _ ↦ false)
        (fun _ _ ↦ rfl), Finset.card_univ, Fintype.card_fin]
    refine congrArg₂ (· • ket ·) rfl (funext fun i ↦ by simp)
  have hrev := properInversionOp_xySpinHamiltonianPeriodic_neg_field (N := N) 0 (-h)
    (fullyPolarizedState N)
  rw [neg_neg, hpr, xySpinHamiltonianPeriodic_fullyPolarizedState hN (-h), LinearMap.map_smul,
    properInversionOp_smul, Complex.ofReal_neg] at hrev
  have hrev2 := congr_arg (properInversionOp N) hrev
  rw [properInversionOp_smul, properInversionOp_apply_properInversionOp, properInversionOp_smul,
    properInversionOp_smul, hpr] at hrev2
  have hu : ((-1 : ℂ) ^ N) ≠ 0 := pow_ne_zero N (by norm_num)
  have hv : (Complex.I ^ N) ≠ 0 := pow_ne_zero N Complex.I_ne_zero
  have hcc : starRingEnd ℂ (starRingEnd ℂ (Complex.I ^ N)) = Complex.I ^ N :=
    Complex.conj_conj _
  have hconj1 : starRingEnd ℂ ((-1 : ℂ) ^ N) = (-1 : ℂ) ^ N := by rw [map_pow, map_neg, map_one]
  have hconj2 : starRingEnd ℂ (-(N : ℂ) * -(h : ℂ) / 2) = (N : ℂ) * (h : ℂ) / 2 := by
    have : -(N : ℂ) * -(h : ℂ) / 2 = (((N : ℝ) * h / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.conj_ofReal]; push_cast; ring
  rw [hcc, hconj1, hconj2] at hrev2
  have hrew : (Complex.I ^ N) • ((-1 : ℂ) ^ N) •
      xySpinHamiltonianPeriodic (N := N) 0 h (fockVacuumState N) =
      (Complex.I ^ N) • ((-1 : ℂ) ^ N) •
        (((N : ℂ) * (h : ℂ) / 2) • fockVacuumState N) := by
    refine hrev2.trans ?_; simp only [smul_smul]; congr 1; ring
  exact smul_right_injective _ hu (smul_right_injective _ hv hrew)

end IsotropicStringPlateau

end Papers.arxiv_2607_29615
