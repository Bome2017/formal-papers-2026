module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aastha Kataria, Devansh Desai, Ashwini
   Dalvi, Sagar Korde, Abhijeet Pasi, Irfan N A Siddavatam, Sudhir Ranjan Jain, "A Quantum
   Algorithm for Random Number Generation", arXiv:2606.13034, https://arxiv.org/abs/2606.13034.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13034.QubitCircuit
public import Papers.arxiv_2606_13034.QuditCircuit
import Papers.arxiv_2606_13034.GroupWalk
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance.Event

/-!
# Algorithm 3 Local-QFT Qudit Circuit and Refutation of Proposition 1

This module formalizes the deterministic 2-qudit local-QFT mixing circuit of Algorithm 3
(`alg:qudit-qrng-1`, `alg:qudit-qrng-2`, `main.tex:1068-1175`) of Kataria et al.
(`arXiv:2606.13034`), proves its uniform failure to mix for all $d \ge 4$ (including the
Section 4.3 benchmark $d = 10, m = 2$), and collects the unconditional refutations of
**Proposition 1 (`prop:termination`, `main.tex:1316-1326`)** across all three circuit variants
(qubit, prose random-phase qudit, and Algorithm 3 local-QFT qudit).

## Main definitions

* `Papers.arxiv_2606_13034.quditAlg3LocalQFT`, `quditAlg3CPhase`, `quditAlg3Diffusion`,
  `quditAlg3TwoQuditLayer`, `quditAlg3TwoQuditEig`: operators of Algorithm 3 for $m = 2$ qudits
  of dimension $d$.
* `Papers.arxiv_2606_13034.quditAlg3TwoQuditState`, `quditAlg3TwoQuditPMF`: state vector
  $|\psi_k\rangle$ and output distribution $Q_k$ after $k$ layers starting from $|0,0\rangle$.

## Main results

* `Papers.arxiv_2606_13034.quditAlg3_two_qudit_dist_ge`,
  `Papers.arxiv_2606_13034.quditAlg3_two_qudit_dist_ge_half`: for every $d \ge 4$ and every
  $k \in \mathbb{N}$, $\|Q_k - U\|_{\mathrm{TV}} \ge (1 - 4/d^2)^2 - 1/d^2 \ge 1/2$
  (and $\ge 0.9116$ at $d = 10$).
* `Papers.arxiv_2606_13034.termination_qubit_refuted`,
  `Papers.arxiv_2606_13034.termination_qudit_expected_refuted`,
  `Papers.arxiv_2606_13034.termination_qudit_alg3_refuted`: unconditional disproofs of
  Proposition 1 (`prop:termination`, `main.tex:1316-1326`).
-/

public section

open scoped Matrix ComplexConjugate ENNReal Cslib.Probability.PMF

namespace Papers.arxiv_2606_13034

open Cslib.Quantum Cslib.Probability Cslib.Probability.PMF

/-! ### Algorithm 3 Deterministic Local-QFT 2-Qudit Circuit (`alg:qudit-qrng-1`--`2`) -/

/-- Local QFT `F_d ⊗ F_d` on two `d`-level qudits (`ApplyQFTToQudit`, `main.tex:1087-1096`). -/
noncomputable def quditAlg3LocalQFT (d : ℕ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun y x => qftMatrix d y.1 x.1 * qftMatrix d y.2 x.2

/-- Controlled phase gate on `(d - 1, d - 1)` with angle `2π / d^2` (`main.tex:1110-1116,1153`). -/
noncomputable def quditAlg3CPhase (d : ℕ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.diagonal fun x : Fin d × Fin d =>
    if x.1.1 = d - 1 ∧ x.2.1 = d - 1 then
      Complex.exp (2 * Real.pi * Complex.I / ((d ^ 2 : ℕ) : ℂ))
    else 1

/-- Grover diffusion matrix on `Fin d × Fin d`: `D_{xy} = 2 / d^2 - δ_{xy}`
(`main.tex:1121-1128`). -/
noncomputable def quditAlg3Diffusion (d : ℕ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun x y =>
    (2 : ℂ) / ((d ^ 2 : ℕ) : ℂ) - (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) x y

/-- One mixing layer of Algorithm 3 for `m = 2` qudits (`main.tex:1147-1162`). -/
noncomputable def quditAlg3TwoQuditLayer (d : ℕ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  quditAlg3Diffusion d * ((quditAlg3LocalQFT d)ᴴ * quditAlg3CPhase d * quditAlg3LocalQFT d)

/-- Fourier eigenvalues of `quditAlg3TwoQuditLayer d` in the `F_d ⊗ F_d` basis. -/
noncomputable def quditAlg3TwoQuditEig {d : ℕ} (hd : 0 < d) (x : Fin d × Fin d) : ℂ :=
  if x = (⟨0, hd⟩, ⟨0, hd⟩) then 1
  else if x.1.1 = d - 1 ∧ x.2.1 = d - 1 then
    -Complex.exp (2 * Real.pi * Complex.I / ((d ^ 2 : ℕ) : ℂ))
  else -1

private lemma quditAlg3LocalQFT_conjTranspose_mul_self {d : ℕ} (hd : 0 < d) :
    (quditAlg3LocalQFT d)ᴴ * quditAlg3LocalQFT d = 1 := by
  have h1 := qftMatrix_conjTranspose_mul_self hd
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have hfac :
      ∑ x1 : Fin d, ∑ x2 : Fin d,
          (quditAlg3LocalQFT d)ᴴ a (x1, x2) * quditAlg3LocalQFT d (x1, x2) b =
        ((qftMatrix d)ᴴ * qftMatrix d) a.1 b.1 * ((qftMatrix d)ᴴ * qftMatrix d) a.2 b.2 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, quditAlg3LocalQFT, Matrix.of_apply,
      star_mul']
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => by ring
  rw [hfac, h1, Matrix.one_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
      by_contra h; push Not at h; exact hab (Prod.ext h.1 h.2)
    rcases hne with h1' | h2'
    · simp [hab, h1']
    · simp [hab, h2']

private lemma quditAlg3LocalQFT_mul_conjTranspose_self {d : ℕ} (hd : 0 < d) :
    quditAlg3LocalQFT d * (quditAlg3LocalQFT d)ᴴ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin d × Fin d))).mp
    (quditAlg3LocalQFT_conjTranspose_mul_self hd)

private lemma quditAlg3TwoQuditLayer_eq_conj_diag {d : ℕ} (hd : 2 ≤ d) (hd0 : 0 < d) :
    quditAlg3TwoQuditLayer d =
      (quditAlg3LocalQFT d)ᴴ * Matrix.diagonal (quditAlg3TwoQuditEig hd0) *
        quditAlg3LocalQFT d := by
  have hdiff_diag :
      quditAlg3LocalQFT d * quditAlg3Diffusion d * (quditAlg3LocalQFT d)ᴴ =
        Matrix.diagonal (fun x : Fin d × Fin d =>
          if x = (⟨0, hd0⟩, ⟨0, hd0⟩) then (1 : ℂ) else -1) := by
    have hD : quditAlg3Diffusion d =
        (2 : ℂ) • Matrix.vecMulVec
            (fun x : Fin d × Fin d => (uniformKet d).ofLp x.1 * (uniformKet d).ofLp x.2)
            (star fun x : Fin d × Fin d => (uniformKet d).ofLp x.1 * (uniformKet d).ofLp x.2) -
          1 := by
      ext x y
      simp only [quditAlg3Diffusion, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, Matrix.one_apply, uniformKet_ofLp,
        RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal, smul_eq_mul]
      have hsq : (((Real.sqrt d : ℝ) : ℂ)⁻¹) * (((Real.sqrt d : ℝ) : ℂ)⁻¹) = (d : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d),
          Complex.ofReal_natCast]
      rw [← mul_assoc, hsq, mul_assoc, ← mul_inv, ← sq, ← Nat.cast_pow, div_eq_mul_inv]
    rw [hD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      quditAlg3LocalQFT_mul_conjTranspose_self hd0, Matrix.mul_smul, Matrix.smul_mul]
    have houter :
        quditAlg3LocalQFT d *
          Matrix.vecMulVec
            (fun x : Fin d × Fin d => (uniformKet d).ofLp x.1 * (uniformKet d).ofLp x.2)
            (star fun x : Fin d × Fin d => (uniformKet d).ofLp x.1 * (uniformKet d).ofLp x.2) *
          (quditAlg3LocalQFT d)ᴴ =
        Matrix.vecMulVec (ket (⟨0, hd0⟩, ⟨0, hd0⟩)).ofLp
          (star (ket (⟨0, hd0⟩, ⟨0, hd0⟩)).ofLp) := by
      ext x y
      have hact : ∀ z : Fin d × Fin d,
          (quditAlg3LocalQFT d *ᵥ
            (fun w : Fin d × Fin d => (uniformKet d).ofLp w.1 * (uniformKet d).ofLp w.2)) z =
          (ket (⟨0, hd0⟩, ⟨0, hd0⟩)).ofLp z := by
        intro z
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        have hfac :
            ∑ w1 : Fin d, ∑ w2 : Fin d,
                (qftMatrix d z.1 w1 * qftMatrix d z.2 w2) *
                  ((uniformKet d).ofLp w1 * (uniformKet d).ofLp w2) =
              (qftMatrix d *ᵥ (uniformKet d).ofLp) z.1 *
                (qftMatrix d *ᵥ (uniformKet d).ofLp) z.2 := by
          simp only [Matrix.mulVec, dotProduct]
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun w2 _ => by ring
        rw [show (∑ w1 : Fin d, ∑ w2 : Fin d, quditAlg3LocalQFT d z (w1, w2) *
              ((uniformKet d).ofLp w1 * (uniformKet d).ofLp w2)) =
            (qftMatrix d *ᵥ (uniformKet d).ofLp) z.1 *
              (qftMatrix d *ᵥ (uniformKet d).ofLp) z.2 from hfac]
        rw [qftMatrix_mulVec_uniformKet hd0, ket_apply, ket_apply, ket_apply]
        by_cases h1 : z.1 = ⟨0, hd0⟩ <;> by_cases h2 : z.2 = ⟨0, hd0⟩
        · have hz : z = (⟨0, hd0⟩, ⟨0, hd0⟩) := Prod.ext h1 h2
          simp [hz]
        · have hz : z ≠ (⟨0, hd0⟩, ⟨0, hd0⟩) := fun h => h2 (congrArg Prod.snd h)
          simp [h1, h2, hz]
        · have hz : z ≠ (⟨0, hd0⟩, ⟨0, hd0⟩) := fun h => h1 (congrArg Prod.fst h)
          simp [h1, h2, hz]
        · have hz : z ≠ (⟨0, hd0⟩, ⟨0, hd0⟩) := fun h => h1 (congrArg Prod.fst h)
          simp [h1, h2, hz]
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
      have hfac :
          ∑ j : Fin d × Fin d,
              (∑ k : Fin d × Fin d, quditAlg3LocalQFT d x k *
                (((uniformKet d).ofLp k.1 * (uniformKet d).ofLp k.2) *
                  star ((uniformKet d).ofLp j.1 * (uniformKet d).ofLp j.2))) *
                (quditAlg3LocalQFT d)ᴴ j y =
            (quditAlg3LocalQFT d *ᵥ
              (fun w : Fin d × Fin d => (uniformKet d).ofLp w.1 * (uniformKet d).ofLp w.2)) x *
            star ((quditAlg3LocalQFT d *ᵥ
              (fun w : Fin d × Fin d => (uniformKet d).ofLp w.1 * (uniformKet d).ofLp w.2)) y) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, RCLike.star_def,
          map_sum, map_mul]
        rw [Finset.sum_mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hfac, hact x, hact y]
    rw [houter]
    ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.one_apply, Matrix.diagonal_apply, ket_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy
      by_cases hx : x = (⟨0, hd0⟩, ⟨0, hd0⟩) <;> simp [hx]
      ring
    · by_cases hx : x = (⟨0, hd0⟩, ⟨0, hd0⟩)
      · have hy : (⟨0, hd0⟩, ⟨0, hd0⟩) ≠ y := fun h => hxy (hx.trans h)
        simp [hx, hy, hy.symm]
      · simp [hxy, hx]
  have hconj :
      quditAlg3LocalQFT d * quditAlg3TwoQuditLayer d * (quditAlg3LocalQFT d)ᴴ =
        Matrix.diagonal (quditAlg3TwoQuditEig hd0) := by
    unfold quditAlg3TwoQuditLayer quditAlg3CPhase
    let dCPhase : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
      Matrix.diagonal (fun x : Fin d × Fin d =>
        if x.1.1 = d - 1 ∧ x.2.1 = d - 1 then
          Complex.exp (2 * Real.pi * Complex.I / ((d ^ 2 : ℕ) : ℂ))
        else 1)
    let dDiff : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
      Matrix.diagonal (fun x : Fin d × Fin d => if x = (⟨0, hd0⟩, ⟨0, hd0⟩) then 1 else -1)
    change quditAlg3LocalQFT d *
        (quditAlg3Diffusion d * ((quditAlg3LocalQFT d)ᴴ * dCPhase * quditAlg3LocalQFT d)) *
        (quditAlg3LocalQFT d)ᴴ = _
    calc
      quditAlg3LocalQFT d *
            (quditAlg3Diffusion d * ((quditAlg3LocalQFT d)ᴴ * dCPhase * quditAlg3LocalQFT d)) *
          (quditAlg3LocalQFT d)ᴴ
          = (quditAlg3LocalQFT d * quditAlg3Diffusion d * (quditAlg3LocalQFT d)ᴴ) *
              dCPhase * (quditAlg3LocalQFT d * (quditAlg3LocalQFT d)ᴴ) := by
        simp only [Matrix.mul_assoc]
      _ = dDiff * dCPhase := by
        rw [quditAlg3LocalQFT_mul_conjTranspose_self hd0, Matrix.mul_one, hdiff_diag]
      _ = Matrix.diagonal (quditAlg3TwoQuditEig hd0) := by
        dsimp only [dDiff, dCPhase]
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        ext x
        by_cases hx : x = (⟨0, hd0⟩, ⟨0, hd0⟩)
        · subst hx
          have hne : (0 : ℕ) ≠ d - 1 := by omega
          simp [quditAlg3TwoQuditEig, hne]
        · by_cases hlast : x.1.1 = d - 1 ∧ x.2.1 = d - 1
          · simp [quditAlg3TwoQuditEig, hx, hlast]
          · simp [quditAlg3TwoQuditEig, hx, hlast]
  rw [← hconj]
  calc
    quditAlg3TwoQuditLayer d
        = ((quditAlg3LocalQFT d)ᴴ * quditAlg3LocalQFT d) * quditAlg3TwoQuditLayer d *
            ((quditAlg3LocalQFT d)ᴴ * quditAlg3LocalQFT d) := by
      rw [quditAlg3LocalQFT_conjTranspose_mul_self hd0, Matrix.one_mul, Matrix.mul_one]
    _ = (quditAlg3LocalQFT d)ᴴ *
          (quditAlg3LocalQFT d * quditAlg3TwoQuditLayer d * (quditAlg3LocalQFT d)ᴴ) *
          quditAlg3LocalQFT d := by
      simp only [Matrix.mul_assoc]

/-- State vector of Algorithm 3 (`m = 2` qudits of dimension `d`) after `k` mixing layers. -/
noncomputable def quditAlg3TwoQuditState (d : ℕ) [NeZero d] (k : ℕ) :
    EuclideanSpace ℂ (Fin d × Fin d) :=
  (EuclideanSpace.equiv (Fin d × Fin d) ℂ).symm
    ((quditAlg3TwoQuditLayer d ^ k) *ᵥ (ket (⟨0, NeZero.pos d⟩, ⟨0, NeZero.pos d⟩)).ofLp)

theorem norm_quditAlg3TwoQuditState {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    have : NeZero d := ⟨by omega⟩
    ‖quditAlg3TwoQuditState d k‖ = 1 := by
  dsimp only
  have : NeZero d := ⟨by omega⟩
  have hd0 : 0 < d := by omega
  have hpow : quditAlg3TwoQuditLayer d ^ k =
      (quditAlg3LocalQFT d)ᴴ * Matrix.diagonal (fun x => quditAlg3TwoQuditEig hd0 x ^ k) *
        quditAlg3LocalQFT d := by
    induction k with
    | zero =>
      simp only [pow_zero]
      have hd1 : Matrix.diagonal (fun _ : Fin d × Fin d => (1 : ℂ)) = 1 := Matrix.diagonal_one
      rw [hd1, Matrix.mul_one, quditAlg3LocalQFT_conjTranspose_mul_self hd0]
    | succ k ih =>
      rw [pow_succ, ih, quditAlg3TwoQuditLayer_eq_conj_diag hd hd0]
      let d1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
        Matrix.diagonal (fun x => quditAlg3TwoQuditEig hd0 x ^ k)
      let d2 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
        Matrix.diagonal (quditAlg3TwoQuditEig hd0)
      change ((quditAlg3LocalQFT d)ᴴ * d1 * quditAlg3LocalQFT d) *
          ((quditAlg3LocalQFT d)ᴴ * d2 * quditAlg3LocalQFT d) = _
      calc
        ((quditAlg3LocalQFT d)ᴴ * d1 * quditAlg3LocalQFT d) *
              ((quditAlg3LocalQFT d)ᴴ * d2 * quditAlg3LocalQFT d)
            = (quditAlg3LocalQFT d)ᴴ * d1 * (quditAlg3LocalQFT d * (quditAlg3LocalQFT d)ᴴ) *
                d2 * quditAlg3LocalQFT d := by simp only [Matrix.mul_assoc]
        _ = (quditAlg3LocalQFT d)ᴴ * (d1 * d2) * quditAlg3LocalQFT d := by
          rw [quditAlg3LocalQFT_mul_conjTranspose_self hd0, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
        _ = (quditAlg3LocalQFT d)ᴴ *
              Matrix.diagonal (fun x => quditAlg3TwoQuditEig hd0 x ^ (k + 1)) *
              quditAlg3LocalQFT d := by
          dsimp only [d1, d2]
          rw [Matrix.diagonal_mul_diagonal]
          simp only [pow_succ]
  have hunit : (quditAlg3TwoQuditLayer d ^ k)ᴴ * quditAlg3TwoQuditLayer d ^ k = 1 := by
    rw [hpow]
    have hd_unit :
        (Matrix.diagonal (fun x => quditAlg3TwoQuditEig hd0 x ^ k))ᴴ *
          Matrix.diagonal (fun x => quditAlg3TwoQuditEig hd0 x ^ k) = 1 := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext x y
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, Pi.star_apply, star_pow, ← mul_pow]
        have h1 : star (quditAlg3TwoQuditEig hd0 x) * quditAlg3TwoQuditEig hd0 x = 1 := by
          unfold quditAlg3TwoQuditEig
          split_ifs
          · simp
          · simp only [star_neg, neg_mul_neg, RCLike.star_def, ← Complex.exp_conj,
              ← Complex.exp_add]
            have h0 :
                (starRingEnd ℂ) (2 * Real.pi * Complex.I / ((d ^ 2 : ℕ) : ℂ)) +
                  2 * Real.pi * Complex.I / ((d ^ 2 : ℕ) : ℂ) = 0 := by
              simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
              ring
            rw [h0, Complex.exp_zero]
          · simp
        rw [h1, one_pow]
      · simp [hxy]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    let dk : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
      Matrix.diagonal (fun x => quditAlg3TwoQuditEig hd0 x ^ k)
    change ((quditAlg3LocalQFT d)ᴴ * (dkᴴ * quditAlg3LocalQFT d)) *
        ((quditAlg3LocalQFT d)ᴴ * dk * quditAlg3LocalQFT d) = 1
    calc
      ((quditAlg3LocalQFT d)ᴴ * (dkᴴ * quditAlg3LocalQFT d)) *
            ((quditAlg3LocalQFT d)ᴴ * dk * quditAlg3LocalQFT d)
          = (quditAlg3LocalQFT d)ᴴ * dkᴴ * (quditAlg3LocalQFT d * (quditAlg3LocalQFT d)ᴴ) *
              dk * quditAlg3LocalQFT d := by simp only [Matrix.mul_assoc]
      _ = (quditAlg3LocalQFT d)ᴴ * (dkᴴ * dk) * quditAlg3LocalQFT d := by
        rw [quditAlg3LocalQFT_mul_conjTranspose_self hd0, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hd_unit, Matrix.mul_one, quditAlg3LocalQFT_conjTranspose_mul_self hd0]
  have hsq : ‖quditAlg3TwoQuditState d k‖ ^ 2 =
      ‖ket ((⟨0, hd0⟩, ⟨0, hd0⟩) : Fin d × Fin d)‖ ^ 2 := by
    have h1 : (‖quditAlg3TwoQuditState d k‖ ^ 2 : ℂ) =
        inner ℂ (quditAlg3TwoQuditState d k) (quditAlg3TwoQuditState d k) := by
      rw [inner_self_eq_norm_sq_to_K]; rfl
    have h2 : (‖ket ((⟨0, hd0⟩, ⟨0, hd0⟩) : Fin d × Fin d)‖ ^ 2 : ℂ) =
        inner ℂ (ket ((⟨0, hd0⟩, ⟨0, hd0⟩) : Fin d × Fin d))
          (ket ((⟨0, hd0⟩, ⟨0, hd0⟩) : Fin d × Fin d)) := by
      rw [inner_self_eq_norm_sq_to_K]; rfl
    have h3 : inner ℂ (quditAlg3TwoQuditState d k) (quditAlg3TwoQuditState d k) =
        inner ℂ (ket ((⟨0, hd0⟩, ⟨0, hd0⟩) : Fin d × Fin d))
          (ket ((⟨0, hd0⟩, ⟨0, hd0⟩) : Fin d × Fin d)) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, quditAlg3TwoQuditState]
      change (quditAlg3TwoQuditLayer d ^ k *ᵥ
            (ket ((⟨0, hd0⟩, ⟨0, hd0⟩) : Fin d × Fin d)).ofLp) ⬝ᵥ
          star (quditAlg3TwoQuditLayer d ^ k *ᵥ
            (ket ((⟨0, hd0⟩, ⟨0, hd0⟩) : Fin d × Fin d)).ofLp) = _
      rw [Matrix.star_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        hunit, Matrix.vecMul_one, dotProduct_comm]
    exact_mod_cast (h1.trans (h3.trans h2.symm))
  rw [norm_ket] at hsq
  nlinarith [norm_nonneg (quditAlg3TwoQuditState d k)]

/-- Output probability distribution of Algorithm 3 (`m = 2` qudits of dimension `d`). -/
noncomputable def quditAlg3TwoQuditPMF {d : ℕ} (hd : 2 ≤ d) (k : ℕ) : PMF (Fin d × Fin d) :=
  have : NeZero d := ⟨by omega⟩
  Cslib.Quantum.measure (quditAlg3TwoQuditState d k) (norm_quditAlg3TwoQuditState hd k)

/-- **Uniform failure of Algorithm 3 (`alg:qudit-qrng-1`--`2`) for all `d ≥ 4`, `m = 2`**:
For every $d \ge 4$ and $k \in \mathbb{N}$, the probability of $|0, 0\rangle$ stays at least
$(1 - 4/d^2)^2$, so $\|Q_k - U\|_{\mathrm{TV}} \ge (1 - 4/d^2)^2 - 1/d^2 \ge 1/2$
(and $\ge 0.9116$ at $d = 10$). -/
theorem quditAlg3_two_qudit_dist_ge {d : ℕ} (hd : 4 ≤ d) (k : ℕ) :
    have : NeZero d := ⟨by omega⟩
    (1 - 4 / (d : ℝ) ^ 2) ^ 2 - 1 / (d : ℝ) ^ 2 ≤
      dist (quditAlg3TwoQuditPMF (by omega : 2 ≤ d) k) (PMF.uniformOfFintype (Fin d × Fin d)) := by
  dsimp only
  have : NeZero d := ⟨by omega⟩
  have hd0 : 0 < d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd0
  have hpow : quditAlg3TwoQuditLayer d ^ k =
      (quditAlg3LocalQFT d)ᴴ * Matrix.diagonal (fun x => quditAlg3TwoQuditEig hd0 x ^ k) *
        quditAlg3LocalQFT d := by
    induction k with
    | zero =>
      simp only [pow_zero]
      have hd1 : Matrix.diagonal (fun _ : Fin d × Fin d => (1 : ℂ)) = 1 := Matrix.diagonal_one
      rw [hd1, Matrix.mul_one, quditAlg3LocalQFT_conjTranspose_mul_self hd0]
    | succ k ih =>
      rw [pow_succ, ih, quditAlg3TwoQuditLayer_eq_conj_diag hd2 hd0]
      let d1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
        Matrix.diagonal (fun x => quditAlg3TwoQuditEig hd0 x ^ k)
      let d2 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
        Matrix.diagonal (quditAlg3TwoQuditEig hd0)
      change ((quditAlg3LocalQFT d)ᴴ * d1 * quditAlg3LocalQFT d) *
          ((quditAlg3LocalQFT d)ᴴ * d2 * quditAlg3LocalQFT d) = _
      calc
        ((quditAlg3LocalQFT d)ᴴ * d1 * quditAlg3LocalQFT d) *
              ((quditAlg3LocalQFT d)ᴴ * d2 * quditAlg3LocalQFT d)
            = (quditAlg3LocalQFT d)ᴴ * d1 * (quditAlg3LocalQFT d * (quditAlg3LocalQFT d)ᴴ) *
                d2 * quditAlg3LocalQFT d := by simp only [Matrix.mul_assoc]
        _ = (quditAlg3LocalQFT d)ᴴ * (d1 * d2) * quditAlg3LocalQFT d := by
          rw [quditAlg3LocalQFT_mul_conjTranspose_self hd0, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
        _ = (quditAlg3LocalQFT d)ᴴ *
              Matrix.diagonal (fun x => quditAlg3TwoQuditEig hd0 x ^ (k + 1)) *
              quditAlg3LocalQFT d := by
          dsimp only [d1, d2]
          rw [Matrix.diagonal_mul_diagonal]
          simp only [pow_succ]
  have hamp0 :
      (quditAlg3TwoQuditState d k).ofLp (⟨0, hd0⟩, ⟨0, hd0⟩) =
        (-1 : ℂ) ^ k +
          ((1 - 2 * (-1 : ℂ) ^ k +
              (-1 : ℂ) ^ k *
                Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((d ^ 2 : ℕ) : ℂ))) /
            ((d ^ 2 : ℕ) : ℂ)) := by
    change ((quditAlg3TwoQuditLayer d ^ k) *ᵥ (ket (⟨0, hd0⟩, ⟨0, hd0⟩)).ofLp)
        (⟨0, hd0⟩, ⟨0, hd0⟩) = _
    rw [hpow, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hq0 : ∀ x : Fin d × Fin d,
        (quditAlg3LocalQFT d *ᵥ (ket (⟨0, hd0⟩, ⟨0, hd0⟩)).ofLp) x = (d : ℂ)⁻¹ := by
      intro x
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (⟨0, hd0⟩, ⟨0, hd0⟩)]
      · simp only [quditAlg3LocalQFT, Matrix.of_apply, qftMatrix_apply, ket_apply, ↓reduceIte,
          mul_one, Nat.zero_mul, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero]
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d),
          Complex.ofReal_natCast]
      · intro w _ hw; rw [ket_apply, ite_eq_right hw, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have hq0_dag : ∀ x : Fin d × Fin d,
        (quditAlg3LocalQFT d)ᴴ (⟨0, hd0⟩, ⟨0, hd0⟩) x = (d : ℂ)⁻¹ := by
      intro x
      simp only [Matrix.conjTranspose_apply, quditAlg3LocalQFT, Matrix.of_apply, qftMatrix_apply,
        Nat.zero_mul, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one,
        RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal]
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d),
        Complex.ofReal_natCast]
    rw [Matrix.mulVec, dotProduct]
    simp_rw [Matrix.mulVec_diagonal, hq0, hq0_dag]
    have hsum :
        ∑ x : Fin d × Fin d, (d : ℂ)⁻¹ * (quditAlg3TwoQuditEig hd0 x ^ k * (d : ℂ)⁻¹) =
          ((d ^ 2 : ℕ) : ℂ)⁻¹ * ∑ x : Fin d × Fin d, quditAlg3TwoQuditEig hd0 x ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Nat.cast_pow, sq, mul_inv]
      ring
    rw [hsum]
    let p0 : Fin d × Fin d := (⟨0, hd0⟩, ⟨0, hd0⟩)
    let pLast : Fin d × Fin d := (⟨d - 1, by omega⟩, ⟨d - 1, by omega⟩)
    have hne : p0 ≠ pLast := by
      intro h; have := congrArg (fun p => p.1.1) h; simp [p0, pLast] at this; omega
    have hsum_eig :
        ∑ x : Fin d × Fin d, quditAlg3TwoQuditEig hd0 x ^ k =
          1 + (-1 : ℂ) ^ k *
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((d ^ 2 : ℕ) : ℂ)) +
            (((d ^ 2 : ℕ) : ℂ) - 2) * (-1 : ℂ) ^ k := by
      have hrewrite :
          ∑ x : Fin d × Fin d, quditAlg3TwoQuditEig hd0 x ^ k =
            ∑ x : Fin d × Fin d,
              ((-1 : ℂ) ^ k +
                (if x = p0 then 1 - (-1 : ℂ) ^ k else 0) +
                (if x = pLast then
                  (-1 : ℂ) ^ k *
                    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((d ^ 2 : ℕ) : ℂ)) -
                  (-1 : ℂ) ^ k
                else 0)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx0 : x = p0
        · rw [ite_eq_left hx0, ite_eq_right (hx0 ▸ hne)]
          have hx0' : x = (⟨0, hd0⟩, ⟨0, hd0⟩) := hx0
          simp only [quditAlg3TwoQuditEig, ite_eq_left hx0', one_pow]
          ring
        · by_cases hxl : x = pLast
          · subst hxl
            have hcond : pLast.1.1 = d - 1 ∧ pLast.2.1 = d - 1 := ⟨rfl, rfl⟩
            have hne' : pLast ≠ p0 := hne.symm
            have hne'' : pLast ≠ (⟨0, hd0⟩, ⟨0, hd0⟩) := hne'
            rw [ite_eq_right hne', ite_eq_left rfl]
            simp only [quditAlg3TwoQuditEig, ite_eq_right hne'', hcond, and_self, ↓reduceIte]
            rw [show (-Complex.exp (2 * Real.pi * Complex.I / ((d ^ 2 : ℕ) : ℂ))) ^ k =
                (-1 : ℂ) ^ k *
                  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((d ^ 2 : ℕ) : ℂ)) by
              rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul]
              congr 2; ring]
            ring
          · have hnot : ¬ (x.1.1 = d - 1 ∧ x.2.1 = d - 1) := by
              intro h; exact hxl (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
            have hx0' : x ≠ (⟨0, hd0⟩, ⟨0, hd0⟩) := hx0
            rw [ite_eq_right hx0, ite_eq_right hxl]
            simp only [quditAlg3TwoQuditEig, ite_eq_right hx0', hnot, ↓reduceIte]
            ring
      rw [hrewrite, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Nat.cast_pow, sq, Nat.cast_mul]
      ring
    rw [hsum_eig]
    have hd2_ne : ((d ^ 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hd0 2).ne'
    field_simp [hd2_ne]
    ring
  have herr_le :
      ‖((1 - 2 * (-1 : ℂ) ^ k +
          (-1 : ℂ) ^ k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((d ^ 2 : ℕ) : ℂ))) /
        ((d ^ 2 : ℕ) : ℂ))‖ ≤ 4 / (d : ℝ) ^ 2 := by
    rw [norm_div, Complex.norm_natCast, show ((d ^ 2 : ℕ) : ℝ) = (d : ℝ) ^ 2 by push_cast; rfl]
    gcongr
    have hnorm_exp :
        ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((d ^ 2 : ℕ) : ℂ))‖ = 1 := by
      have : 2 * Real.pi * Complex.I * (k : ℂ) / ((d ^ 2 : ℕ) : ℂ) =
          (((2 * Real.pi * (k : ℝ) / ((d ^ 2 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    calc
      ‖1 - 2 * (-1 : ℂ) ^ k +
          (-1 : ℂ) ^ k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((d ^ 2 : ℕ) : ℂ))‖
          ≤ ‖(1 : ℂ) - 2 * (-1 : ℂ) ^ k‖ +
            ‖(-1 : ℂ) ^ k *
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((d ^ 2 : ℕ) : ℂ))‖ :=
        norm_add_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖2 * (-1 : ℂ) ^ k‖) +
            ‖(-1 : ℂ) ^ k‖ *
              ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((d ^ 2 : ℕ) : ℂ))‖ := by
        gcongr
        · exact norm_sub_le _ _
        · rw [norm_mul]
      _ = 4 := by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, hnorm_exp]
        norm_num
  have hnorm_ge : 1 - 4 / (d : ℝ) ^ 2 ≤
      ‖(quditAlg3TwoQuditState d k).ofLp (⟨0, hd0⟩, ⟨0, hd0⟩)‖ := by
    have hrev := norm_sub_norm_le ((-1 : ℂ) ^ k)
      (-((1 - 2 * (-1 : ℂ) ^ k +
          (-1 : ℂ) ^ k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((d ^ 2 : ℕ) : ℂ))) /
        ((d ^ 2 : ℕ) : ℂ)))
    rw [sub_neg_eq_add, ← hamp0, norm_neg, norm_pow, norm_neg, norm_one, one_pow] at hrev
    linarith
  have hnonneg : 0 ≤ 1 - 4 / (d : ℝ) ^ 2 := by
    have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith
  have hprob_ge : (1 - 4 / (d : ℝ) ^ 2) ^ 2 ≤
      (quditAlg3TwoQuditPMF hd2 k (⟨0, hd0⟩, ⟨0, hd0⟩)).toReal := by
    rw [quditAlg3TwoQuditPMF, Cslib.Quantum.measure_apply, ENNReal.toReal_ofReal (sq_nonneg _)]
    exact pow_le_pow_left₀ hnonneg hnorm_ge 2
  have hdist := abs_toOuterMeasure_toReal_sub_le_dist
    (quditAlg3TwoQuditPMF hd2 k) (PMF.uniformOfFintype (Fin d × Fin d))
    ({(⟨0, hd0⟩, ⟨0, hd0⟩)} : Set (Fin d × Fin d))
  have hp : ((quditAlg3TwoQuditPMF hd2 k).toOuterMeasure
      ({(⟨0, hd0⟩, ⟨0, hd0⟩)} : Set (Fin d × Fin d))).toReal =
      (quditAlg3TwoQuditPMF hd2 k (⟨0, hd0⟩, ⟨0, hd0⟩)).toReal := by
    rw [toOuterMeasure_apply_toReal, Finset.sum_eq_single (⟨0, hd0⟩, ⟨0, hd0⟩)]
    · simp
    · intro a _ ha; rw [ite_eq_right (by simpa using ha)]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hu : ((PMF.uniformOfFintype (Fin d × Fin d)).toOuterMeasure
      ({(⟨0, hd0⟩, ⟨0, hd0⟩)} : Set (Fin d × Fin d))).toReal = 1 / (d : ℝ) ^ 2 := by
    rw [toOuterMeasure_apply_toReal, Finset.sum_eq_single (⟨0, hd0⟩, ⟨0, hd0⟩)]
    · simp [PMF.uniformOfFintype_apply, sq, one_div]
    · intro a _ ha; rw [ite_eq_right (by simpa using ha)]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hp, hu] at hdist
  have hle_abs := le_abs_self
    ((quditAlg3TwoQuditPMF hd2 k (⟨0, hd0⟩, ⟨0, hd0⟩)).toReal - 1 / (d : ℝ) ^ 2)
  linarith

theorem quditAlg3_two_qudit_dist_ge_half {d : ℕ} (hd : 4 ≤ d) (k : ℕ) :
    have : NeZero d := ⟨by omega⟩
    (1 / 2 : ℝ) ≤
      dist (quditAlg3TwoQuditPMF (by omega : 2 ≤ d) k) (PMF.uniformOfFintype (Fin d × Fin d)) := by
  dsimp only
  have : NeZero d := ⟨by omega⟩
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (1 / 2 : ℝ) ≤ (1 - 4 / (d : ℝ) ^ 2) ^ 2 - 1 / (d : ℝ) ^ 2 := by
    have hd16 : (16 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    set u : ℝ := 1 / (d : ℝ) ^ 2
    have hinv : u ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hd16
    have hpos : 0 < u := by positivity
    have h4 : 4 / (d : ℝ) ^ 2 = 4 * u := by dsimp [u]; ring
    rw [h4]
    nlinarith
  have hge := quditAlg3_two_qudit_dist_ge hd k
  dsimp only at hge
  exact h1.trans hge

/-! ### Refutations of Proposition 1 (`prop:termination`, `main.tex:1316-1326`) -/

/-- **Disproof of Proposition 1 (`prop:termination`, `main.tex:1316-1326`), qubit case**:
For `n = 3 ≥ 2` and `ε = 1 / 10 > 0`, NO iteration count `k : ℕ` achieves
`‖Q_k - U‖_TV ≤ ε` (so the termination loop never terminates). -/
theorem termination_qubit_refuted :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ k : ℕ, ε < dist (qubitOutputPMF n k) (PMF.uniformOfFintype (Fin (2 ^ n))) := by
  refine ⟨3, by omega, 1 / 10, by norm_num, fun k => ?_⟩
  have h := qubitOutputPMF_three_dist_ge_one_eighth k
  change (1 / 8 : ℝ) ≤ dist (qubitOutputPMF 3 k) (PMF.uniformOfFintype (Fin (2 ^ 3))) at h
  linarith

/-- **Disproof of Proposition 1 (`prop:termination`, `main.tex:1316-1326`), qudit expected
case**: for `d = 2, m = 1` and `ε = 1 / 5 > 0`, for EVERY `λ > 0` and EVERY `k : ℕ`,
`ε < 𝔼[‖Q_k - U‖_TV]`. -/
theorem termination_qudit_expected_refuted :
    ∃ ε : ℝ, 0 < ε ∧ ∀ lam : ℝ, 0 < lam → ∀ k : ℕ, ε < expectedQuditTV 2 1 lam k :=
  ⟨1 / 5, by norm_num, fun lam hlam k =>
    lt_of_lt_of_le (by norm_num) (qudit_expected_tv_ge_quarter_two hlam k)⟩

/-- **Disproof of Proposition 1 (`prop:termination`, `main.tex:1316-1326`), Algorithm 3
qudit case**: for EVERY `d ≥ 4`, `m = 2`, and `ε = 1 / 4 > 0`, NO `k : ℕ` achieves
`‖Q_k - U‖_TV ≤ ε`. -/
theorem termination_qudit_alg3_refuted :
    ∀ (d : ℕ) (hd : 4 ≤ d),
      have : NeZero d := ⟨by omega⟩
      ∃ ε : ℝ, 0 < ε ∧
        ∀ k : ℕ, ε <
          dist (quditAlg3TwoQuditPMF (by omega : 2 ≤ d) k)
            (PMF.uniformOfFintype (Fin d × Fin d)) := by
  intro d hd
  dsimp only
  have : NeZero d := ⟨by omega⟩
  refine ⟨1 / 4, by norm_num, fun k => ?_⟩
  have hge := quditAlg3_two_qudit_dist_ge_half hd k
  dsimp only at hge
  exact lt_of_lt_of_le (by norm_num) hge

/-- Non-vacuity witness for Algorithm 3 and Proposition 1 (`d = 10, m = 2` benchmark of §4.3). -/
theorem quditAlg3_standing_hyps_nonvacuity :
    (4 : ℕ) ≤ 10 ∧ (0 : ℝ) < 1 / 4 ∧ ‖quditAlg3TwoQuditState 10 0‖ = 1 :=
  ⟨by omega, by norm_num, norm_quditAlg3TwoQuditState (by omega) 0⟩

end Papers.arxiv_2606_13034
