module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domenico D'Alessandro, Phattharaporn
   Singkanipa, Daniel Lidar, "Proof of the Error Scaling for Universally Robust Dynamical
   Decoupling Sequences", arXiv:2604.25807 (v1), https://arxiv.org/abs/2604.25807v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2604_25807.Defs
import Mathlib.Data.Int.Interval

/-!
# Alternating Linear Forms, Signature Decomposition, and Trace Reduction

Formalization of Section III.B, Appendices A–B, and the Section IV trace reduction from:

* Domenico D'Alessandro, Phattharaporn Singkanipa, and Daniel Lidar,
  *Proof of the Error Scaling for Universally Robust Dynamical Decoupling Sequences*,
  `arXiv:2604.25807v1` (2026), <https://arxiv.org/abs/2604.25807v1>.

All declarations live strictly inside `namespace Papers.arxiv_2604_25807`.

## Main declarations

* `blockEnd`, `genAltForm_eq_block_sum`, `genAltForm_const_one`: block endpoints and
  recursive block decomposition of $\mathcal{L}_r(X)$ (Appendix A).
* `tildePTerm_revCompl`, `tildeP_sub_eq_rot_genAltForm_revChi`, `genAltForm_revChi_eq`,
  `tildeP_sub_eq_signature`: Lemma 1 (`TTlemma`), expressing $\tilde P_{n-2k}$ via
  $\mathcal{L}_r(X_C)$, $\mathcal{L}_r(X_D)$, and the signature $S(r)$.
* `altForm_succ_range`, `genAltForm_natVec`: Lemma 2 (`Nicelemma`, Appendix B), evaluating
  $\mathcal{L}_r(X_N) = \frac{S(r)-n}{2} + W(r)$.
* `genAltForm_revDelta_urPhase_eq_natVec`, `genAltForm_revDelta_urPhase_eq`: Lemma 3
  (`lem:LrXD`), evaluating $\mathcal{L}_r(X_D)$ for the UR$n$ phase prescription.
* `rotMatrix_urPhi_half_n_sub_two`, `tildeP_urPhase_eq`: Corollary 1 (`cor:PTbasic3`),
  rewriting $\tilde P_{n-2k}$ in terms of $\eta$, $S(r)$, and $W(r)$.
* `tildeP_urPhase_n_eq`, `hsInner_tildeP_urPhase_eq_fourierSum`,
  `hsInner_tildeP_urPhase_eq_of_fourier`: Section IV trace expansion of
  $\mathrm{Tr}(\tilde P_n^\dagger \tilde P_{n-2k})$ in terms of the Fourier sums $A_s^{(k)}$.

## Source correspondence

* Appendix A (`app:Altrecurs`, `eq:Altrecurs`): `blockEnd`, `genAltForm_eq_block_sum`.
* Section III.B (`subsec:L-func`, `TTlemma`, `eq:PTbasic2`): `genAltForm_const_one`,
  `tildePTerm_revCompl`, `tildeP_sub_eq_rot_genAltForm_revChi`, `genAltForm_revChi_eq`,
  `tildeP_sub_eq_signature`.
* Appendix B (`app:Nicelemma`, `Nicelemma`, `eq:nicelemmaeq`): `altForm_succ_range`,
  `genAltForm_natVec`.
* Section III.B (`lem:LrXD`, `eq:plu7`, `eq:LrXD-final`, `cor:PTbasic3`, `eq:PTbasic3`):
  `genAltForm_revDelta_urPhase_eq_natVec`, `genAltForm_revDelta_urPhase_eq`,
  `rotMatrix_urPhi_half_n_sub_two`, `tildeP_urPhase_eq`.
* Section IV (`subsec:main-th`, `eq:trace-As`): `tildeP_urPhase_n_eq`,
  `hsInner_tildeP_urPhase_eq_fourierSum`, `hsInner_tildeP_urPhase_eq_of_fourier`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_25807

public section

noncomputable section

open Complex Matrix

/-! ### Block endpoints and recursive decomposition -/

/-- Block endpoint $r_j$ (as a $0$-based half-open boundary in $[0, n]$) associated with a
strictly increasing sequence `r : Fin m ↪o Fin n`: $r_0 = 0$, $r_j = (r_{j-1}) + 1$ for
$1 \le j \le m$, and $r_{m+1} = n$. -/
def blockEnd {m n : ℕ} (r : Fin m ↪o Fin n) (j : Fin (m + 2)) : ℕ :=
  if hj0 : (j : ℕ) = 0 then 0
  else if hjm : (j : ℕ) ≤ m then (r ⟨(j : ℕ) - 1, by omega⟩ : ℕ) + 1
  else n

/-- Unfolding lemma for `blockEnd`. -/
lemma blockEnd_def {m n : ℕ} (r : Fin m ↪o Fin n) (j : Fin (m + 2)) :
    blockEnd r j =
      if hj0 : (j : ℕ) = 0 then 0
      else if hjm : (j : ℕ) ≤ m then (r ⟨(j : ℕ) - 1, by omega⟩ : ℕ) + 1
      else n := by
  rw [blockEnd]

@[simp]
lemma blockEnd_zero {m n : ℕ} (r : Fin m ↪o Fin n) : blockEnd r 0 = 0 := by
  simp [blockEnd_def]

lemma blockEnd_last {m n : ℕ} (r : Fin m ↪o Fin n) :
    blockEnd r (Fin.last (m + 1)) = n := by
  rw [blockEnd_def]
  simp

lemma blockEnd_succ_eq {m n : ℕ} (r : Fin m ↪o Fin n) (j : Fin m) :
    blockEnd r j.succ.castSucc = (r j : ℕ) + 1 := by
  rw [blockEnd_def]
  have hj0 : (j.succ.castSucc : ℕ) ≠ 0 := by simp
  have hjm : (j.succ.castSucc : ℕ) ≤ m := by simp
  rw [dite_eq_right hj0, dite_eq_left hjm]
  congr 2

lemma blockEnd_castSucc_succ_eq {m n : ℕ} (r : Fin m ↪o Fin n) (j : Fin m) :
    blockEnd r j.castSucc.succ = (r j : ℕ) + 1 := by
  rw [← Fin.castSucc_succ, blockEnd_succ_eq]

lemma blockEnd_le_n {m n : ℕ} (r : Fin m ↪o Fin n) (j : Fin (m + 2)) :
    blockEnd r j ≤ n := by
  rw [blockEnd_def]
  split_ifs
  · exact Nat.zero_le n
  · exact (r _).isLt
  · exact le_rfl

lemma blockEnd_mono {m n : ℕ} (r : Fin m ↪o Fin n) {a b : Fin (m + 2)} (hab : a ≤ b) :
    blockEnd r a ≤ blockEnd r b := by
  rw [blockEnd_def, blockEnd_def]
  split_ifs with ha0 ham hb0 hbm hbm'
  · exact le_rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exfalso
    have hle : (a : ℕ) ≤ (b : ℕ) := hab
    omega
  · have hle : (⟨(a : ℕ) - 1, by omega⟩ : Fin m) ≤ ⟨(b : ℕ) - 1, by omega⟩ := by
      simp only [Fin.le_def]
      have hle' : (a : ℕ) ≤ (b : ℕ) := hab
      omega
    exact Nat.add_le_add_right (r.monotone hle) 1
  · exact (r _).isLt
  · exfalso
    have hle : (a : ℕ) ≤ (b : ℕ) := hab
    omega
  · exfalso
    have hle : (a : ℕ) ≤ (b : ℕ) := hab
    omega
  · exact le_rfl

private lemma filter_lt_eq_of_block {m n : ℕ} (r : Fin m ↪o Fin n)
    (j : Fin (m + 1)) (i : Fin n)
    (hi_lo : blockEnd r j.castSucc ≤ (i : ℕ)) (hi_hi : (i : ℕ) < blockEnd r j.succ) :
    (Finset.univ.filter fun p : Fin m ↦ r p < i) =
      Finset.univ.filter fun p : Fin m ↦ (p : ℕ) < (j : ℕ) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hp
    by_contra hpj
    have hjp : (j : ℕ) ≤ (p : ℕ) := by omega
    have hle : j.succ ≤ p.castSucc.succ := by
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      omega
    have hbi : (i : ℕ) < (r p : ℕ) + 1 := by
      calc (i : ℕ) < blockEnd r j.succ := hi_hi
        _ ≤ blockEnd r p.castSucc.succ := blockEnd_mono r hle
        _ = (r p : ℕ) + 1 := blockEnd_castSucc_succ_eq r p
    have hp_lt : (r p : ℕ) < (i : ℕ) := hp
    omega
  · intro hpj
    have hle : p.castSucc.succ ≤ j.castSucc := by
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      omega
    have hbi : (r p : ℕ) + 1 ≤ (i : ℕ) := by
      calc (r p : ℕ) + 1 = blockEnd r p.castSucc.succ := (blockEnd_castSucc_succ_eq r p).symm
        _ ≤ blockEnd r j.castSucc := blockEnd_mono r hle
        _ ≤ (i : ℕ) := hi_lo
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hbi

private lemma card_filter_lt_fin {m : ℕ} (j : Fin (m + 1)) :
    (Finset.univ.filter fun p : Fin m ↦ (p : ℕ) < (j : ℕ)).card = (j : ℕ) := by
  have himg :
      (Finset.univ.filter fun p : Fin m ↦ (p : ℕ) < (j : ℕ)).image Fin.val =
        Finset.range (j : ℕ) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact hp
    · intro ha
      exact ⟨⟨a, lt_of_lt_of_le ha (Nat.le_of_lt_succ j.isLt)⟩, ha, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

private lemma block_sigma_bijective {m n : ℕ} (r : Fin m ↪o Fin n) :
    Function.Bijective
      (fun jt : Σ j : Fin (m + 1), Fin (blockEnd r j.succ - blockEnd r j.castSucc) ↦
        (⟨blockEnd r jt.1.castSucc + jt.2,
          lt_of_lt_of_le (Nat.add_comm _ _ ▸ Nat.add_lt_of_lt_sub jt.2.isLt)
            (blockEnd_le_n r jt.1.succ)⟩ : Fin n)) := by
  constructor
  · rintro ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ h
    have hval : blockEnd r j₁.castSucc + (t₁ : ℕ) = blockEnd r j₂.castSucc + (t₂ : ℕ) :=
      congrArg Fin.val h
    have hi₁ : blockEnd r j₁.castSucc + (t₁ : ℕ) < blockEnd r j₁.succ :=
      Nat.add_comm _ _ ▸ Nat.add_lt_of_lt_sub t₁.isLt
    have hi₂ : blockEnd r j₂.castSucc + (t₂ : ℕ) < blockEnd r j₂.succ :=
      Nat.add_comm _ _ ▸ Nat.add_lt_of_lt_sub t₂.isLt
    have hj_eq : j₁ = j₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : j₁.succ ≤ j₂.castSucc := by
          simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
          exact Fin.lt_def.mp hlt
        have hb := blockEnd_mono r hle
        omega
      · have hle : j₂.succ ≤ j₁.castSucc := by
          simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
          exact Fin.lt_def.mp hgt
        have hb := blockEnd_mono r hle
        omega
    subst hj_eq
    have ht_eq : (t₁ : ℕ) = (t₂ : ℕ) := by omega
    ext
    · rfl
    · exact heq_of_eq (Fin.ext ht_eq)
  · intro i
    let F : Finset (Fin m) := Finset.univ.filter fun p : Fin m ↦ r p < i
    let c : ℕ := F.card
    have hc : c ≤ m := (Finset.card_filter_le _ _).trans (by simp)
    have hF_lower : ∀ p q : Fin m, q < p → p ∈ F → q ∈ F := by
      intro p q hqp hp
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact lt_trans (r.strictMono hqp) hp
    have hmem_iff : ∀ p : Fin m, p ∈ F ↔ (p : ℕ) < c := by
      intro p
      constructor
      · intro hp
        have hsub : (Finset.univ.filter fun q : Fin m ↦ (q : ℕ) ≤ (p : ℕ)) ⊆ F := by
          intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          rcases eq_or_lt_of_le hq with hqp | hqp
          · rw [Fin.ext hqp]; exact hp
          · exact hF_lower p q hqp hp
        have hcard :
            (Finset.univ.filter fun q : Fin m ↦ (q : ℕ) ≤ (p : ℕ)).card = (p : ℕ) + 1 := by
          have himg :
              (Finset.univ.filter fun q : Fin m ↦ (q : ℕ) ≤ (p : ℕ)).image Fin.val =
                Finset.range ((p : ℕ) + 1) := by
            ext a
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨q, hq, rfl⟩; omega
            · intro ha
              exact ⟨⟨a, by omega⟩, by simp; omega, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
        have hle := Finset.card_le_card hsub
        rw [hcard] at hle
        exact hle
      · intro hpc
        by_contra hp
        have hsub : F ⊆ Finset.univ.filter fun q : Fin m ↦ (q : ℕ) < (p : ℕ) := by
          intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hqp
          have hle : p ≤ q := by simp only [Fin.le_def]; omega
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact hp hq
          · exact hp (hF_lower q p hlt hq)
        have hcard := card_filter_lt_fin p.castSucc
        simp only [Fin.val_castSucc] at hcard
        have hle := Finset.card_le_card hsub
        rw [hcard] at hle
        exact absurd hpc (not_lt.mpr hle)
    let j : Fin (m + 1) := ⟨c, Nat.lt_succ_of_le hc⟩
    have hi_lo : blockEnd r j.castSucc ≤ (i : ℕ) := by
      by_cases hc0 : c = 0
      · have hj0 : j.castSucc = 0 := Fin.ext hc0
        rw [hj0, blockEnd_zero]
        exact Nat.zero_le _
      · let p : Fin m := ⟨c - 1, by omega⟩
        have hp : p ∈ F := (hmem_iff p).mpr (by simp [p]; omega)
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hp
        have hj_eq : j.castSucc = p.succ.castSucc := by
          ext; simp [j, p]; omega
        rw [hj_eq, blockEnd_succ_eq]
        exact hp
    have hi_hi : (i : ℕ) < blockEnd r j.succ := by
      by_cases hcm : c = m
      · have hj_last : j.succ = Fin.last (m + 1) := by
          ext; simp [j, hcm]
        rw [hj_last, blockEnd_last]
        exact i.isLt
      · let p : Fin m := ⟨c, by omega⟩
        have hp : p ∉ F := by
          rw [hmem_iff p]
          simp [p]
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, not_lt] at hp
        have hj_eq : j.succ = p.succ.castSucc := by
          ext; simp [j, p]
        rw [hj_eq, blockEnd_succ_eq]
        omega
    let t : Fin (blockEnd r j.succ - blockEnd r j.castSucc) :=
      ⟨(i : ℕ) - blockEnd r j.castSucc, by omega⟩
    refine ⟨⟨j, t⟩, ?_⟩
    ext
    simp [t]
    omega

/-- Recursive block decomposition of the generalized alternating form $\mathcal{L}_r(X)$ into
alternating sums over consecutive index blocks. -/
lemma genAltForm_eq_block_sum {R : Type*} [CommRing R] {m n : ℕ}
    (r : Fin m ↪o Fin n) (x : Fin n → R) :
    genAltForm r x =
      ∑ j : Fin (m + 1), (-1 : R) ^ ((j : ℕ) + blockEnd r j.castSucc) *
        altForm (fun t : Fin (blockEnd r j.succ - blockEnd r j.castSucc) ↦
          x ⟨blockEnd r j.castSucc + t,
            lt_of_lt_of_le (Nat.add_comm _ _ ▸ Nat.add_lt_of_lt_sub t.isLt)
              (blockEnd_le_n r j.succ)⟩) := by
  let g : (Σ j : Fin (m + 1), Fin (blockEnd r j.succ - blockEnd r j.castSucc)) → Fin n :=
    fun jt ↦
      ⟨blockEnd r jt.1.castSucc + jt.2,
        lt_of_lt_of_le (Nat.add_comm _ _ ▸ Nat.add_lt_of_lt_sub jt.2.isLt)
          (blockEnd_le_n r jt.1.succ)⟩
  have hsum :
      (∑ jt : Σ j : Fin (m + 1), Fin (blockEnd r j.succ - blockEnd r j.castSucc),
          (genAltSign r (g jt) : R) * x (g jt)) =
        genAltForm r x := by
    rw [genAltForm_def]
    exact Fintype.sum_bijective g (block_sigma_bijective r) _ _ fun _ ↦ rfl
  rw [← hsum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [altForm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hi_lo : blockEnd r j.castSucc ≤ (g ⟨j, t⟩ : ℕ) := by
    simp [g]
  have hi_hi : (g ⟨j, t⟩ : ℕ) < blockEnd r j.succ := by
    dsimp only [g]
    exact Nat.add_comm _ _ ▸ Nat.add_lt_of_lt_sub t.isLt
  have hfilt := filter_lt_eq_of_block r j (g ⟨j, t⟩) hi_lo hi_hi
  have hcard :
      (Finset.univ.filter fun p : Fin m ↦ r p < g ⟨j, t⟩).card = (j : ℕ) := by
    rw [hfilt, card_filter_lt_fin]
  have hsign :
      (genAltSign r (g ⟨j, t⟩) : R) =
        (-1 : R) ^ ((j : ℕ) + blockEnd r j.castSucc) * (-1 : R) ^ (t : ℕ) := by
    rw [genAltSign_eq_pow, hcard]
    push_cast
    rw [← pow_add]
    congr 1
    simp only [g]
    omega
  rw [hsign, mul_assoc]

private lemma altForm_const_one (a : ℕ) :
    altForm (fun _ : Fin a ↦ (1 : ℝ)) = (1 - (-1 : ℝ) ^ a) / 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [altForm_def, Fin.sum_univ_castSucc]
    have hpre :
        (∑ i : Fin a, (-1 : ℝ) ^ ((i.castSucc : ℕ)) * (1 : ℝ)) =
          altForm (fun _ : Fin a ↦ (1 : ℝ)) := by
      rw [altForm_def]
      rfl
    rw [hpre, ih]
    simp only [Fin.val_last, mul_one, pow_succ]
    ring

private lemma sum_neg_one_pow_mul_sub {k : ℕ} (g : Fin (2 * k + 2) → ℝ) :
    ∑ j : Fin (2 * k + 1), (-1 : ℝ) ^ (j : ℕ) * (g j.castSucc - g j.succ) =
      g 0 - g (Fin.last (2 * k + 1)) -
        2 * ∑ j : Fin (2 * k), (-1 : ℝ) ^ (j : ℕ) * g j.castSucc.succ := by
  have hsplit :
      ∑ j : Fin (2 * k + 1), (-1 : ℝ) ^ (j : ℕ) * (g j.castSucc - g j.succ) =
        (∑ j : Fin (2 * k + 1), (-1 : ℝ) ^ (j : ℕ) * g j.castSucc) -
          (∑ j : Fin (2 * k + 1), (-1 : ℝ) ^ (j : ℕ) * g j.succ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit]
  have h1 :
      ∑ j : Fin (2 * k + 1), (-1 : ℝ) ^ (j : ℕ) * g j.castSucc =
        g 0 - ∑ j : Fin (2 * k), (-1 : ℝ) ^ (j : ℕ) * g j.castSucc.succ := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.castSucc_zero, Fin.val_succ, pow_succ,
      Fin.castSucc_succ]
    have hneg :
        ∑ j : Fin (2 * k), (-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) * g j.castSucc.succ =
          -∑ j : Fin (2 * k), (-1 : ℝ) ^ (j : ℕ) * g j.castSucc.succ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hneg, sub_eq_add_neg]
  have h2 :
      ∑ j : Fin (2 * k + 1), (-1 : ℝ) ^ (j : ℕ) * g j.succ =
        (∑ j : Fin (2 * k), (-1 : ℝ) ^ (j : ℕ) * g j.castSucc.succ) +
          g (Fin.last (2 * k + 1)) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Fin.succ_last]
    have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by
      rw [pow_mul]
      norm_num
    rw [hpow, one_mul]
  rw [h1, h2]
  ring

/-- Evaluation of $\mathcal{L}_r(1,\dots,1) = S(r)$ for even $n$ and length $2k$. -/
lemma genAltForm_const_one {k n : ℕ} (hn_even : Even n) (r : Fin (2 * k) ↪o Fin n) :
    genAltForm r (fun _ : Fin n ↦ (1 : ℝ)) = (signature r : ℝ) := by
  rw [genAltForm_eq_block_sum]
  have hterm :
      ∑ j : Fin (2 * k + 1),
          (-1 : ℝ) ^ ((j : ℕ) + blockEnd r j.castSucc) *
            altForm (fun _ : Fin (blockEnd r j.succ - blockEnd r j.castSucc) ↦ (1 : ℝ)) =
        (1 / 2 : ℝ) *
          ∑ j : Fin (2 * k + 1),
            (-1 : ℝ) ^ (j : ℕ) *
              ((-1 : ℝ) ^ blockEnd r j.castSucc - (-1 : ℝ) ^ blockEnd r j.succ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [altForm_const_one]
    have hle : blockEnd r j.castSucc ≤ blockEnd r j.succ :=
      blockEnd_mono r (Fin.castSucc_le_succ j)
    have hpow :
        (-1 : ℝ) ^ blockEnd r j.castSucc *
            (-1 : ℝ) ^ (blockEnd r j.succ - blockEnd r j.castSucc) =
          (-1 : ℝ) ^ blockEnd r j.succ := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [pow_add]
    calc (-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ blockEnd r j.castSucc *
          ((1 - (-1 : ℝ) ^ (blockEnd r j.succ - blockEnd r j.castSucc)) / 2)
        = (1 / 2 : ℝ) * ((-1 : ℝ) ^ (j : ℕ) * ((-1 : ℝ) ^ blockEnd r j.castSucc -
            (-1 : ℝ) ^ blockEnd r j.castSucc *
              (-1 : ℝ) ^ (blockEnd r j.succ - blockEnd r j.castSucc))) := by ring
      _ = (1 / 2 : ℝ) * ((-1 : ℝ) ^ (j : ℕ) *
            ((-1 : ℝ) ^ blockEnd r j.castSucc - (-1 : ℝ) ^ blockEnd r j.succ)) := by
          rw [hpow]
  rw [hterm, sum_neg_one_pow_mul_sub (fun a ↦ (-1 : ℝ) ^ blockEnd r a),
    blockEnd_zero, blockEnd_last, pow_zero, hn_even.neg_one_pow, sub_self, zero_sub]
  rw [signature_eq]
  push_cast
  calc (1 / 2 : ℝ) *
        -(2 * ∑ j : Fin (2 * k), (-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ blockEnd r j.castSucc.succ)
      = ∑ j : Fin (2 * k), -((-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ ((r j : ℕ) + 1)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [blockEnd_castSucc_succ_eq]
          ring
    _ = ∑ j : Fin (2 * k), (-1 : ℝ) ^ ((j : ℕ) + (r j : ℕ)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_add, pow_succ]
          ring

/-! ### Factoring $\tilde P_{n-2k}$ via $\mathcal{L}_r$ and $S(r)$ -/

private lemma list_reverse_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).reverse = List.ofFn (fun m : Fin n ↦ f m.rev) := by
  refine List.ext_getElem ?_ ?_
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn, Fin.rev]
    congr 1
    ext
    dsimp only
    omega

private def yCount {n : ℕ} (T : Finset (Fin n)) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < i ∧ j ∈ T).card

private lemma yCount_zero {n : ℕ} (T : Finset (Fin n)) : yCount T 0 = 0 := by
  simp [yCount]

private lemma yCount_succ_mem {n : ℕ} (T : Finset (Fin n)) {i : ℕ} (hi : i < n)
    (hmem : (⟨i, hi⟩ : Fin n) ∈ T) :
    yCount T (i + 1) = yCount T i + 1 := by
  have hfilt :
      (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < i + 1 ∧ j ∈ T) =
        insert ⟨i, hi⟩ (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < i ∧ j ∈ T) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro ⟨hlt, hjT⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
      · exact Or.inr ⟨hlt', hjT⟩
      · exact Or.inl (Fin.ext heq)
    · rintro (rfl | ⟨hlt, hjT⟩)
      · exact ⟨Nat.lt_succ_self _, hmem⟩
      · exact ⟨Nat.lt_succ_of_lt hlt, hjT⟩
  have hnot :
      (⟨i, hi⟩ : Fin n) ∉ Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < i ∧ j ∈ T := by
    simp
  rw [yCount, hfilt, Finset.card_insert_of_notMem hnot, yCount]

private lemma yCount_succ_notMem {n : ℕ} (T : Finset (Fin n)) {i : ℕ} (hi : i < n)
    (hnot : (⟨i, hi⟩ : Fin n) ∉ T) :
    yCount T (i + 1) = yCount T i := by
  have hfilt :
      (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < i + 1 ∧ j ∈ T) =
        Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < i ∧ j ∈ T := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hlt, hjT⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
      · exact ⟨hlt', hjT⟩
      · exact absurd ((Fin.ext heq : j = ⟨i, hi⟩) ▸ hjT) hnot
    · intro ⟨hlt, hjT⟩
      exact ⟨Nat.lt_succ_of_lt hlt, hjT⟩
  rw [yCount, hfilt, yCount]

private lemma neg_one_pow_of_mod_two_eq_zero (c : ℕ) (hc : c % 2 = 0) :
    (-1 : ℝ) ^ c = 1 := by
  have hdiv : c = 2 * (c / 2) := by omega
  rw [hdiv, pow_mul]
  norm_num

private lemma neg_one_pow_of_mod_two_eq_one (c : ℕ) (hc : c % 2 = 1) :
    (-1 : ℝ) ^ c = -1 := by
  have hdiv : c = 2 * (c / 2) + 1 := by omega
  rw [hdiv, pow_add, pow_mul]
  norm_num

private lemma prod_ofFn_rot_modY (α β : ℝ) {n : ℕ} (T : Finset (Fin n)) (x : Fin n → ℝ)
    (i : ℕ) (hi : i ≤ n) :
    (List.ofFn fun t : Fin i ↦
        if ⟨t, lt_of_lt_of_le t.isLt hi⟩ ∈ T
        then rotMatrix (x ⟨t, lt_of_lt_of_le t.isLt hi⟩) * modY α β
        else rotMatrix (x ⟨t, lt_of_lt_of_le t.isLt hi⟩)).prod =
      ((-1 : ℂ) ^ (yCount T i / 2)) •
        (rotMatrix (∑ t : Fin i, (-1 : ℝ) ^ (yCount T t) * x ⟨t, lt_of_lt_of_le t.isLt hi⟩) *
          if yCount T i % 2 = 1 then modY α β else 1) := by
  induction i with
  | zero =>
    simp [yCount_zero]
  | succ i ih =>
    have hi_le : i ≤ n := Nat.le_of_succ_le hi
    have hi_lt : i < n := hi
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih hi_le]
    let j₀ : Fin n := ⟨i, hi_lt⟩
    have hsum :
        (∑ t : Fin (i + 1),
            (-1 : ℝ) ^ (yCount T t) * x ⟨t, lt_of_lt_of_le t.isLt hi⟩) =
          (∑ t : Fin i, (-1 : ℝ) ^ (yCount T t) * x ⟨t, lt_of_lt_of_le t.isLt hi_le⟩) +
            (-1 : ℝ) ^ (yCount T i) * x j₀ := by
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [hsum]
    set A : ℝ := ∑ t : Fin i, (-1 : ℝ) ^ (yCount T t) * x ⟨t, lt_of_lt_of_le t.isLt hi_le⟩
    by_cases hmem : j₀ ∈ T
    · rw [ite_eq_left hmem, yCount_succ_mem T hi_lt hmem]
      rcases Nat.mod_two_eq_zero_or_one (yCount T i) with hmod | hmod
      · have hmod1 : (yCount T i + 1) % 2 = 1 := by omega
        have hdiv1 : (yCount T i + 1) / 2 = yCount T i / 2 := by omega
        rw [ite_eq_right (by omega), ite_eq_left hmod1, hdiv1,
          neg_one_pow_of_mod_two_eq_zero _ hmod, one_mul, mul_one,
          Matrix.smul_mul, ← mul_assoc, ← rotMatrix_add]
      · have hmod0 : (yCount T i + 1) % 2 = 0 := by omega
        have hdiv1 : (yCount T i + 1) / 2 = yCount T i / 2 + 1 := by omega
        rw [ite_eq_left hmod, ite_eq_right (by omega), hdiv1,
          neg_one_pow_of_mod_two_eq_one _ hmod, neg_one_mul, mul_one,
          Matrix.smul_mul]
        have hmat :
            rotMatrix A * modY α β * (rotMatrix (x j₀) * modY α β) =
              (-1 : ℂ) • rotMatrix (A + -x j₀) := by
          calc rotMatrix A * modY α β * (rotMatrix (x j₀) * modY α β)
              = rotMatrix A * (modY α β * rotMatrix (x j₀) * modY α β) := by
                  simp only [mul_assoc]
            _ = rotMatrix A * (rotMatrix (-x j₀) * (modY α β * modY α β)) := by
                  rw [modY_mul_rot, mul_assoc]
            _ = rotMatrix A * (rotMatrix (-x j₀) * (-1)) := by rw [modY_mul_self]
            _ = -(rotMatrix A * rotMatrix (-x j₀)) := by
                  rw [mul_neg, mul_one, mul_neg]
            _ = (-1 : ℂ) • rotMatrix (A + -x j₀) := by
                  rw [← rotMatrix_add, neg_one_smul]
        rw [hmat, smul_smul, pow_succ]
    · rw [ite_eq_right hmem, yCount_succ_notMem T hi_lt hmem]
      rcases Nat.mod_two_eq_zero_or_one (yCount T i) with hmod | hmod
      · rw [ite_eq_right (by omega), neg_one_pow_of_mod_two_eq_zero _ hmod, one_mul,
          mul_one, Matrix.smul_mul, ← rotMatrix_add, mul_one]
      · rw [ite_eq_left hmod, neg_one_pow_of_mod_two_eq_one _ hmod, neg_one_mul,
          Matrix.smul_mul, mul_assoc, modY_mul_rot, ← mul_assoc, ← rotMatrix_add]

/-- Single-term rotation evaluation for $\tilde P_{n-2k}$: the complement of the reversed
image of `r : Fin (2 * k) ↪o Fin n` yields `(-1)^(n/2 + k) R(L_r(X_C))`. -/
lemma tildePTerm_revCompl (α β : ℝ) {k n : ℕ} (φ : Fin n → ℝ)
    (hn_even : Even n) (hk : 2 * k ≤ n) (r : Fin (2 * k) ↪o Fin n) :
    tildePTerm α β φ
        (Finset.univ \ (Finset.univ.map r.toEmbedding).map Fin.revPerm.toEmbedding) =
      ((-1 : ℂ) ^ (n / 2 + k)) • rotMatrix (genAltForm r (revChi α φ)) := by
  let S : Finset (Fin n) :=
    Finset.univ \ (Finset.univ.map r.toEmbedding).map Fin.revPerm.toEmbedding
  let T : Finset (Fin n) := Finset.univ \ Finset.univ.map r.toEmbedding
  have hmem_iff : ∀ m : Fin n, m.rev ∈ S ↔ m ∈ T := by
    intro m
    simp only [S, T, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, Fin.revPerm_apply, RelEmbedding.coe_toEmbedding, not_exists, not_and]
    constructor
    · intro h j hjm
      exact h (r j) ⟨j, rfl⟩ (congrArg Fin.rev hjm)
    · intro h x ⟨j, hjx⟩ hx
      exact h j (Fin.rev_inj.mp (hjx.symm ▸ hx))
  have hlist :
      (List.ofFn fun j : Fin n ↦
          if j ∈ S then rotMatrix (effAngle α φ j) * modY α β
          else rotMatrix (effAngle α φ j)).reverse =
        List.ofFn fun m : Fin n ↦
          if m ∈ T then rotMatrix (revChi α φ m) * modY α β else rotMatrix (revChi α φ m) := by
    rw [list_reverse_ofFn]
    refine List.ofFn_inj.mpr ?_
    ext m i j
    simp only [revChi_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((hmem_iff m).mp h1) h2
    · exact absurd ((hmem_iff m).mpr h2) h1
    · rfl
  rw [tildePTerm_def, hlist]
  have hprod := prod_ofFn_rot_modY α β T (revChi α φ) n le_rfl
  have hprod' :
      (List.ofFn fun m : Fin n ↦
          if m ∈ T then rotMatrix (revChi α φ m) * modY α β else rotMatrix (revChi α φ m)).prod =
        ((-1 : ℂ) ^ (yCount T n / 2)) •
          (rotMatrix (∑ t : Fin n, (-1 : ℝ) ^ (yCount T t) * revChi α φ t) *
            if yCount T n % 2 = 1 then modY α β else 1) := by
    simpa only [Fin.eta] using hprod
  rw [hprod']
  have hT_card : yCount T n = n - 2 * k := by
    have hfilt :
        (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < n ∧ j ∈ T) = T := by
      ext j
      simp
    rw [yCount, hfilt]
    have hsub : Finset.univ.map r.toEmbedding ⊆ (Finset.univ : Finset (Fin n)) :=
      Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Finset.card_map,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have hn_even' : n % 2 = 0 := Nat.even_iff.mp hn_even
  have hy_even : yCount T n % 2 = 0 := by rw [hT_card]; omega
  have hy_div : yCount T n / 2 = n / 2 - k := by rw [hT_card]; omega
  have hpow_eq : (-1 : ℂ) ^ (yCount T n / 2) = (-1 : ℂ) ^ (n / 2 + k) := by
    rw [hy_div]
    have hadd : n / 2 + k = (n / 2 - k) + 2 * k := by omega
    rw [hadd, pow_add, pow_mul]
    norm_num
  have hsign_eq :
      ∑ t : Fin n, (-1 : ℝ) ^ (yCount T t) * revChi α φ t = genAltForm r (revChi α φ) := by
    rw [genAltForm_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 1
    have hpart :
        (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (t : ℕ)) =
          (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (t : ℕ) ∧ j ∈ T) ∪
            (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (t : ℕ) ∧ j ∉ T) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      tauto
    have hdisj :
        Disjoint
          (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (t : ℕ) ∧ j ∈ T)
          (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (t : ℕ) ∧ j ∉ T) :=
      Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ h2.2 h1.2
    have hcard_lt : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (t : ℕ)).card = (t : ℕ) := by
      simpa only [Fin.val_castSucc] using card_filter_lt_fin t.castSucc
    have hcard_notT :
        (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (t : ℕ) ∧ j ∉ T).card =
          (Finset.univ.filter fun p : Fin (2 * k) ↦ r p < t).card := by
      symm
      refine Finset.card_bij (fun p _ ↦ r p) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, Finset.mem_sdiff,
          not_not, Finset.mem_map, RelEmbedding.coe_toEmbedding] at hp ⊢
        exact ⟨hp, p, rfl⟩
      · intro p₁ _ p₂ _ h
        exact r.injective h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, Finset.mem_sdiff,
          not_not, Finset.mem_map, RelEmbedding.coe_toEmbedding] at hj
        rcases hj.2 with ⟨p, rfl⟩
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hj.1⟩, rfl⟩
    have hsum_card :
        (t : ℕ) =
          yCount T t + (Finset.univ.filter fun p : Fin (2 * k) ↦ r p < t).card := by
      calc (t : ℕ)
          = (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (t : ℕ)).card := hcard_lt.symm
        _ = (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (t : ℕ) ∧ j ∈ T).card +
              (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (t : ℕ) ∧ j ∉ T).card := by
            rw [hpart, Finset.card_union_of_disjoint hdisj]
        _ = yCount T t + (Finset.univ.filter fun p : Fin (2 * k) ↦ r p < t).card := by
            rw [yCount, hcard_notT]
    rw [genAltSign_eq_pow]
    push_cast
    conv_rhs =>
      rw [hsum_card, show yCount T t + (Finset.univ.filter fun p : Fin (2 * k) ↦ r p < t).card +
          (Finset.univ.filter fun p : Fin (2 * k) ↦ r p < t).card =
        yCount T t + 2 * (Finset.univ.filter fun p : Fin (2 * k) ↦ r p < t).card by omega,
        pow_add, pow_mul]
      norm_num
  rw [hpow_eq, ite_eq_right (by omega), mul_one, hsign_eq]

/-- Expression of $\tilde P_{n-2k}$ as a sum over strictly increasing sequences of length $2k$
on the reversed shifted angles $X_C$. -/
lemma tildeP_sub_eq_rot_genAltForm_revChi (α β : ℝ) {k n : ℕ} (φ : Fin n → ℝ)
    (hn_even : Even n) (hk : 2 * k ≤ n) :
    tildeP α β φ (n - 2 * k) =
      ((-1 : ℂ) ^ (n / 2 + k)) •
        ∑ r ∈ incSeqs n (2 * k), rotMatrix (genAltForm r (revChi α φ)) := by
  rw [tildeP_def, Finset.smul_sum]
  refine (Finset.sum_bij
    (fun r _ ↦ Finset.univ \ (Finset.univ.map r.toEmbedding).map Fin.revPerm.toEmbedding)
    ?_ ?_ ?_ ?_).symm
  · intro r _
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hsub :
        (Finset.univ.map r.toEmbedding).map Fin.revPerm.toEmbedding ⊆
          (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Finset.card_map, Finset.card_map,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  · intro r₁ _ r₂ _ h
    have heq1 :
        (Finset.univ.map r₁.toEmbedding).map Fin.revPerm.toEmbedding =
          (Finset.univ.map r₂.toEmbedding).map Fin.revPerm.toEmbedding := by
      have h1 :
          Finset.univ \
              (Finset.univ \ (Finset.univ.map r₁.toEmbedding).map Fin.revPerm.toEmbedding) =
            Finset.univ \
              (Finset.univ \ (Finset.univ.map r₂.toEmbedding).map Fin.revPerm.toEmbedding) :=
        congrArg (Finset.univ \ ·) h
      rwa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _),
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] at h1
    have heq2 : Finset.univ.map r₁.toEmbedding = Finset.univ.map r₂.toEmbedding :=
      Finset.map_injective Fin.revPerm.toEmbedding heq1
    ext i
    have hcard : (Finset.univ.map r₁.toEmbedding).card = 2 * k := by simp
    have h_o1 : (Finset.univ.map r₁.toEmbedding).orderEmbOfFin hcard = r₁ := by
      symm
      apply Finset.orderEmbOfFin_unique'
      intro j
      exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
    have h_o2 : (Finset.univ.map r₁.toEmbedding).orderEmbOfFin hcard = r₂ := by
      symm
      apply Finset.orderEmbOfFin_unique'
      intro j
      rw [heq2]
      exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
    exact congrArg Fin.val (congrArg (fun f : Fin (2 * k) ↪o Fin n ↦ f i) (h_o1.symm.trans h_o2))
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    let U : Finset (Fin n) := (Finset.univ \ S).map Fin.revPerm.toEmbedding
    have hU : U.card = 2 * k := by
      rw [Finset.card_map, Finset.card_sdiff_of_subset hS.1, Finset.card_univ, Fintype.card_fin,
        hS.2]
      omega
    let r : Fin (2 * k) ↪o Fin n := U.orderEmbOfFin hU
    refine ⟨r, mem_incSeqs r, ?_⟩
    have himg : Finset.univ.map r.toEmbedding = U := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
        exact Finset.orderEmbOfFin_mem U hU i
      · rw [hU, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have himg_rev :
        (Finset.univ.map r.toEmbedding).map Fin.revPerm.toEmbedding = Finset.univ \ S := by
      rw [himg]
      ext x
      simp only [U, Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding, Fin.revPerm_apply]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        simpa using hz
      · intro hx
        exact ⟨x.rev, ⟨x, hx, rfl⟩, Fin.rev_rev x⟩
    rw [himg_rev, Finset.sdiff_sdiff_eq_self hS.1]
  · intro r _
    exact (tildePTerm_revCompl α β φ hn_even hk r).symm

/-- Linearity decomposition $\mathcal{L}_r(X_C) = 2\alpha S(r) + \mathcal{L}_r(X_D)$. -/
lemma genAltForm_revChi_eq (α : ℝ) {k n : ℕ} (φ : Fin n → ℝ)
    (hn_even : Even n) (r : Fin (2 * k) ↪o Fin n) :
    genAltForm r (revChi α φ) =
      2 * α * (signature r : ℝ) + genAltForm r (revDelta φ) := by
  have hfn : revChi α φ = (2 * α) • (fun _ : Fin n ↦ (1 : ℝ)) + revDelta φ := by
    ext j
    simp [revChi_apply, effAngle_def, revDelta_apply]
    ring
  rw [hfn, genAltForm_add, genAltForm_smul, genAltForm_const_one hn_even r]

/-- Factorization of $\tilde P_{n-2k}$ via $R(2\alpha S(r))$ and $R(\mathcal{L}_r(X_D))$. -/
lemma tildeP_sub_eq_signature (α β : ℝ) {k n : ℕ} (φ : Fin n → ℝ)
    (hn_even : Even n) (hk : 2 * k ≤ n) :
    tildeP α β φ (n - 2 * k) =
      ((-1 : ℂ) ^ (n / 2 + k)) •
        ∑ r ∈ incSeqs n (2 * k),
          rotMatrix (2 * α * (signature r : ℝ)) * rotMatrix (genAltForm r (revDelta φ)) := by
  rw [tildeP_sub_eq_rot_genAltForm_revChi α β φ hn_even hk]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [genAltForm_revChi_eq α φ hn_even r, rotMatrix_add]

/-! ### Evaluation of $\mathcal{L}_r(X_N)$ -/

/-- Closed form for the alternating sum $\sum_{s=0}^{a-1} (-1)^s (s + 1)$. -/
lemma altForm_succ_range (a : ℕ) :
    ∑ s ∈ Finset.range a, (-1 : ℝ) ^ s * ((s : ℝ) + 1) =
      (-1 : ℝ) ^ a * (((-1 : ℝ) ^ a - 1 - 2 * (a : ℝ)) / 4) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    ring

private lemma altForm_natVec_block (a b : ℕ) (hab : a ≤ b) :
    altForm (fun t : Fin (b - a) ↦ (((a + t : ℕ) + 1 : ℕ) : ℝ)) =
      (1 - (-1 : ℝ) ^ (b - a)) / 4 + ((a : ℝ) - (b : ℝ) * (-1 : ℝ) ^ (b - a)) / 2 := by
  have hsplit :
      altForm (fun t : Fin (b - a) ↦ (((a + t : ℕ) + 1 : ℕ) : ℝ)) =
        (a : ℝ) * altForm (fun _ : Fin (b - a) ↦ (1 : ℝ)) +
          ∑ s ∈ Finset.range (b - a), (-1 : ℝ) ^ s * ((s : ℝ) + 1) := by
    rw [altForm_def, altForm_def, Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun s ↦ (-1 : ℝ) ^ s * (((a + s : ℕ) + 1 : ℕ) : ℝ)),
      Fin.sum_univ_eq_sum_range (fun s ↦ (a : ℝ) * ((-1 : ℝ) ^ s * (1 : ℝ))),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    push_cast
    ring
  rw [hsplit, altForm_const_one, altForm_succ_range]
  have hsq : (-1 : ℝ) ^ (b - a) * (-1 : ℝ) ^ (b - a) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hcast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab
  rw [hcast]
  calc (a : ℝ) * ((1 - (-1 : ℝ) ^ (b - a)) / 2) +
        (-1 : ℝ) ^ (b - a) * (((-1 : ℝ) ^ (b - a) - 1 - 2 * ((b : ℝ) - (a : ℝ))) / 4)
      = ((a : ℝ) - (a : ℝ) * (-1 : ℝ) ^ (b - a)) / 2 +
          (((-1 : ℝ) ^ (b - a) * (-1 : ℝ) ^ (b - a)) - (-1 : ℝ) ^ (b - a) -
            2 * ((b : ℝ) - (a : ℝ)) * (-1 : ℝ) ^ (b - a)) / 4 := by ring
    _ = ((a : ℝ) - (a : ℝ) * (-1 : ℝ) ^ (b - a)) / 2 +
          (1 - (-1 : ℝ) ^ (b - a) - 2 * ((b : ℝ) - (a : ℝ)) * (-1 : ℝ) ^ (b - a)) / 4 := by
          rw [hsq]
    _ = (1 - (-1 : ℝ) ^ (b - a)) / 4 + ((a : ℝ) - (b : ℝ) * (-1 : ℝ) ^ (b - a)) / 2 := by
          ring

/-- Evaluation of $\mathcal{L}_r(X_N) = \frac{S(r)-n}{2} + W(r)$ for even $n$. -/
lemma genAltForm_natVec {k n : ℕ} (hn_even : Even n) (r : Fin (2 * k) ↪o Fin n) :
    genAltForm r (natVec n) = ((signature r : ℝ) - (n : ℝ)) / 2 + (weightedSignature r : ℝ) := by
  rw [genAltForm_eq_block_sum]
  have hterm :
      ∑ j : Fin (2 * k + 1),
          (-1 : ℝ) ^ ((j : ℕ) + blockEnd r j.castSucc) *
            altForm (fun t : Fin (blockEnd r j.succ - blockEnd r j.castSucc) ↦
              natVec n ⟨blockEnd r j.castSucc + t,
                lt_of_lt_of_le (Nat.add_comm _ _ ▸ Nat.add_lt_of_lt_sub t.isLt)
                  (blockEnd_le_n r j.succ)⟩) =
        (1 / 4 : ℝ) *
            (∑ j : Fin (2 * k + 1), (-1 : ℝ) ^ (j : ℕ) *
              ((-1 : ℝ) ^ blockEnd r j.castSucc - (-1 : ℝ) ^ blockEnd r j.succ)) +
          (1 / 2 : ℝ) *
            (∑ j : Fin (2 * k + 1), (-1 : ℝ) ^ (j : ℕ) *
              ((-1 : ℝ) ^ blockEnd r j.castSucc * (blockEnd r j.castSucc : ℝ) -
                (-1 : ℝ) ^ blockEnd r j.succ * (blockEnd r j.succ : ℝ))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfun :
        (fun t : Fin (blockEnd r j.succ - blockEnd r j.castSucc) ↦
            natVec n ⟨blockEnd r j.castSucc + t,
              lt_of_lt_of_le (Nat.add_comm _ _ ▸ Nat.add_lt_of_lt_sub t.isLt)
                (blockEnd_le_n r j.succ)⟩) =
          (fun t : Fin (blockEnd r j.succ - blockEnd r j.castSucc) ↦
            (((blockEnd r j.castSucc + t : ℕ) + 1 : ℕ) : ℝ)) := by
      ext t
      simp [natVec_apply]
    have hle : blockEnd r j.castSucc ≤ blockEnd r j.succ :=
      blockEnd_mono r (Fin.castSucc_le_succ j)
    have hpow :
        (-1 : ℝ) ^ blockEnd r j.castSucc *
            (-1 : ℝ) ^ (blockEnd r j.succ - blockEnd r j.castSucc) =
          (-1 : ℝ) ^ blockEnd r j.succ := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hfun, altForm_natVec_block _ _ hle, pow_add]
    calc (-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ blockEnd r j.castSucc *
          ((1 - (-1 : ℝ) ^ (blockEnd r j.succ - blockEnd r j.castSucc)) / 4 +
            ((blockEnd r j.castSucc : ℝ) -
              (blockEnd r j.succ : ℝ) *
                (-1 : ℝ) ^ (blockEnd r j.succ - blockEnd r j.castSucc)) / 2)
        = (1 / 4 : ℝ) * ((-1 : ℝ) ^ (j : ℕ) * ((-1 : ℝ) ^ blockEnd r j.castSucc -
            (-1 : ℝ) ^ blockEnd r j.castSucc *
              (-1 : ℝ) ^ (blockEnd r j.succ - blockEnd r j.castSucc))) +
          (1 / 2 : ℝ) * ((-1 : ℝ) ^ (j : ℕ) *
            ((-1 : ℝ) ^ blockEnd r j.castSucc * (blockEnd r j.castSucc : ℝ) -
              (-1 : ℝ) ^ blockEnd r j.castSucc *
                (-1 : ℝ) ^ (blockEnd r j.succ - blockEnd r j.castSucc) *
                (blockEnd r j.succ : ℝ))) := by ring
      _ = (1 / 4 : ℝ) * ((-1 : ℝ) ^ (j : ℕ) *
            ((-1 : ℝ) ^ blockEnd r j.castSucc - (-1 : ℝ) ^ blockEnd r j.succ)) +
          (1 / 2 : ℝ) * ((-1 : ℝ) ^ (j : ℕ) *
            ((-1 : ℝ) ^ blockEnd r j.castSucc * (blockEnd r j.castSucc : ℝ) -
              (-1 : ℝ) ^ blockEnd r j.succ * (blockEnd r j.succ : ℝ))) := by
          rw [hpow]
  rw [hterm, sum_neg_one_pow_mul_sub (fun a ↦ (-1 : ℝ) ^ blockEnd r a),
    sum_neg_one_pow_mul_sub (fun a ↦ (-1 : ℝ) ^ blockEnd r a * (blockEnd r a : ℝ)),
    blockEnd_zero, blockEnd_last, pow_zero, hn_even.neg_one_pow, Nat.cast_zero, mul_zero,
    one_mul, sub_self, zero_sub, zero_sub]
  have hs1 :
      (1 / 4 : ℝ) *
          -(2 * ∑ j : Fin (2 * k), (-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ blockEnd r j.castSucc.succ) =
        (signature r : ℝ) / 2 := by
    rw [signature_eq]
    push_cast
    rw [Finset.sum_div]
    calc (1 / 4 : ℝ) *
          -(2 * ∑ j : Fin (2 * k), (-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ blockEnd r j.castSucc.succ)
        = ∑ j : Fin (2 * k), -((-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ ((r j : ℕ) + 1)) / 2 := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [blockEnd_castSucc_succ_eq]
          ring
      _ = ∑ j : Fin (2 * k), (-1 : ℝ) ^ ((j : ℕ) + (r j : ℕ)) / 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_add, pow_succ]
          ring
  have hs2 :
      (1 / 2 : ℝ) *
          (-(n : ℝ) -
            2 * ∑ j : Fin (2 * k),
              (-1 : ℝ) ^ (j : ℕ) *
                ((-1 : ℝ) ^ blockEnd r j.castSucc.succ * (blockEnd r j.castSucc.succ : ℝ))) =
        -(n : ℝ) / 2 + (weightedSignature r : ℝ) := by
    rw [weightedSignature_eq]
    push_cast
    have hsum :
        (∑ j : Fin (2 * k),
            (-1 : ℝ) ^ (j : ℕ) *
              ((-1 : ℝ) ^ blockEnd r j.castSucc.succ * (blockEnd r j.castSucc.succ : ℝ))) =
          -∑ j : Fin (2 * k), (-1 : ℝ) ^ ((j : ℕ) + (r j : ℕ)) * (((r j : ℕ) : ℝ) + 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [blockEnd_castSucc_succ_eq, pow_add, pow_succ]
      push_cast
      ring
    rw [hsum]
    ring
  rw [hs1, hs2]
  ring

/-! ### Evaluation of $\mathcal{L}_r(X_D)$ and UR$n$ factorization of $\tilde P_{n-2k}$ -/

private lemma two_dvd_mul_pred (m : ℕ) : 2 ∣ m * (m - 1) := by
  rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact ⟨q * (q + q - 1), by ring⟩
  · exact ⟨(2 * q + 1) * q, by rw [Nat.add_sub_cancel]; ring⟩

private lemma cast_mul_pred_div_two (m : ℕ) :
    ((m * (m - 1) / 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  rw [Nat.cast_div (two_dvd_mul_pred m) (by norm_num)]
  rcases m with _ | m
  · simp
  · push_cast
    ring

private lemma revDelta_urPhase_zero {n : ℕ} (plus : Bool) (φ₂ : ℝ) (hn : 2 ≤ n) :
    revDelta (urPhase n plus φ₂) ⟨0, by omega⟩ =
      ((n - 1 : ℕ) : ℝ) * φ₂ + (((n - 1) * (n - 2) / 2 : ℕ) : ℝ) * urPhi n plus := by
  rw [revDelta_apply, phaseDiff_def]
  have hrev_val : ((⟨0, by omega⟩ : Fin n).rev : ℕ) = n - 1 := by simp
  have hnot : ¬ ((⟨0, by omega⟩ : Fin n).rev : ℕ) + 1 < n := by omega
  rw [dite_eq_right hnot, sub_zero, urPhase_def, hrev_val]
  rfl

private lemma revDelta_urPhase_of_pos {n : ℕ} (plus : Bool) (φ₂ : ℝ) (j : Fin n)
    (hj : 0 < (j : ℕ)) :
    revDelta (urPhase n plus φ₂) j =
      -(φ₂ + (n : ℝ) * urPhi n plus) + natVec n j * urPhi n plus := by
  rw [revDelta_apply, phaseDiff_def]
  have hlt : (j.rev : ℕ) + 1 < n := by simp; omega
  rw [dite_eq_left hlt, urPhase_def, urPhase_def]
  simp only [Fin.val_rev, cast_mul_pred_div_two]
  have hj_le : (j : ℕ) + 1 ≤ n := j.isLt
  have hsub1 : ((n - ((j : ℕ) + 1) : ℕ) : ℝ) = (n : ℝ) - ((j : ℕ) + 1 : ℝ) := by
    rw [Nat.cast_sub hj_le]
    push_cast
    ring
  have hsub2 : ((n - ((j : ℕ) + 1) + 1 : ℕ) : ℝ) = (n : ℝ) - (j : ℕ) := by
    rw [Nat.cast_add, Nat.cast_sub hj_le]
    push_cast
    ring
  rw [hsub1, hsub2, natVec_apply]
  ring

/-- Evaluation of $\mathcal{L}_r(X_D)$ in terms of $S(r)$ and $\mathcal{L}_r(X_N)$ for
UR$n$ phases with even $n \ge 2$. -/
lemma genAltForm_revDelta_urPhase_eq_natVec {k n : ℕ} (plus : Bool) (φ₂ : ℝ)
    (hn_even : Even n) (hn : 2 ≤ n) (r : Fin (2 * k) ↪o Fin n) :
    genAltForm r (revDelta (urPhase n plus φ₂)) =
      (n : ℝ) * φ₂ + ((n * (n - 1) : ℕ) : ℝ) / 2 * urPhi n plus -
        (φ₂ + (n : ℝ) * urPhi n plus) * (signature r : ℝ) +
        urPhi n plus * genAltForm r (natVec n) := by
  let c0 : ℝ := (n : ℝ) * φ₂ + ((n * (n - 1) : ℕ) : ℝ) / 2 * urPhi n plus
  let lin : Fin n → ℝ := fun j ↦ -(φ₂ + (n : ℝ) * urPhi n plus) + urPhi n plus * natVec n j
  let spike : Fin n → ℝ := fun j ↦ if j = ⟨0, by omega⟩ then c0 else 0
  have hdec : revDelta (urPhase n plus φ₂) = lin + spike := by
    ext j
    simp only [Pi.add_apply, lin, spike]
    by_cases hj : j = ⟨0, by omega⟩
    · subst hj
      rw [ite_eq_left rfl, revDelta_urPhase_zero plus φ₂ hn, natVec_apply]
      simp only [Nat.cast_zero, zero_add, mul_one, c0]
      have hsub2 : n - 2 = (n - 1) - 1 := by omega
      rw [hsub2, cast_mul_pred_div_two]
      have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
      have hmul : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        rw [Nat.cast_mul, hsub1]
      rw [hsub1, hmul]
      ring
    · have hj_pos : 0 < (j : ℕ) := by
        rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | hpos
        · exact absurd (Fin.ext h0) hj
        · exact hpos
      rw [ite_eq_right hj, add_zero, revDelta_urPhase_of_pos plus φ₂ j hj_pos]
      ring
  have hlin :
      genAltForm r lin =
        -(φ₂ + (n : ℝ) * urPhi n plus) * (signature r : ℝ) +
          urPhi n plus * genAltForm r (natVec n) := by
    have hlin_eq :
        lin = (-(φ₂ + (n : ℝ) * urPhi n plus)) • (fun _ : Fin n ↦ (1 : ℝ)) +
          urPhi n plus • natVec n := by
      ext j
      simp [lin]
    rw [hlin_eq, genAltForm_add, genAltForm_smul, genAltForm_smul,
      genAltForm_const_one hn_even r]
  have hspike : genAltForm r spike = c0 := by
    rw [genAltForm_def]
    have hsingle :
        ∑ j : Fin n, (genAltSign r j : ℝ) * spike j =
          (genAltSign r ⟨0, by omega⟩ : ℝ) * spike ⟨0, by omega⟩ := by
      refine Finset.sum_eq_single (⟨0, by omega⟩ : Fin n) ?_ ?_
      · intro j _ hj
        simp [spike, hj]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have : NeZero n := ⟨by omega⟩
    have hzero : genAltSign r ⟨0, by omega⟩ = 1 := genAltSign_zero r
    rw [hsingle, hzero]
    simp [spike]
  rw [hdec, genAltForm_add, hlin, hspike]
  simp only [c0]
  ring

/-- Explicit evaluation of $\mathcal{L}_r(X_D)$ in terms of $S(r)$ and $W(r)$ for UR$n$
phases with even $n \ge 2$. -/
lemma genAltForm_revDelta_urPhase_eq {k n : ℕ} (plus : Bool) (φ₂ : ℝ)
    (hn_even : Even n) (hn : 2 ≤ n) (r : Fin (2 * k) ↪o Fin n) :
    genAltForm r (revDelta (urPhase n plus φ₂)) =
      (n : ℝ) * φ₂ + ((n * (n - 2) : ℕ) : ℝ) / 2 * urPhi n plus -
        (φ₂ + (n : ℝ) * urPhi n plus - urPhi n plus / 2) * (signature r : ℝ) +
        urPhi n plus * (weightedSignature r : ℝ) := by
  rw [genAltForm_revDelta_urPhase_eq_natVec plus φ₂ hn_even hn r, genAltForm_natVec hn_even r]
  have hm1 : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hm2 : ((n * (n - 2) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 2) := by
    rw [Nat.cast_mul, Nat.cast_sub hn]
    push_cast
    ring
  rw [hm1, hm2]
  ring

/-- Periodicity property for the UR$n$ phase angle: $R\!\left(\frac{n(n-2)}{2}\Phi\right) = 1$. -/
lemma rotMatrix_urPhi_half_n_sub_two {n : ℕ} (plus : Bool)
    (hn_even : Even n) (hn : 4 ≤ n) :
    rotMatrix (((n * (n - 2) / 2 : ℕ) : ℝ) * urPhi n plus) = 1 := by
  by_cases hdiv : 4 ∣ n
  · rcases hdiv with ⟨m, rfl⟩
    have hm : 1 ≤ m := by omega
    have hnat : 4 * m * (4 * m - 2) / 2 = 4 * m * (2 * m - 1) := by
      have hfac : 4 * m * (4 * m - 2) = 4 * m * (2 * m - 1) * 2 := by
        rw [show 4 * m - 2 = 2 * (2 * m - 1) by omega]
        ring
      rw [hfac, Nat.mul_div_cancel _ (by decide)]
    let z : ℤ := (if plus then 1 else -1) * (2 * (m : ℤ) - 1)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hang :
        ((4 * m * (4 * m - 2) / 2 : ℕ) : ℝ) * urPhi (4 * m) plus =
          0 + (z : ℝ) * (4 * Real.pi) := by
      rw [hnat, urPhi_four_mul]
      push_cast [z]
      rw [hsub]
      cases plus <;> simp <;> field_simp; ring
    rw [hang, rotMatrix_add_four_pi_mul_int 0 z, rotMatrix_zero]
  · let m : ℕ := n / 4
    have hn_mod : n % 4 = 2 := by
      rcases hn_even with ⟨t, rfl⟩
      omega
    have hm_eq : n = 4 * m + 2 := by omega
    have hm : 1 ≤ m := by omega
    have hnat : (4 * m + 2) * (4 * m + 2 - 2) / 2 = 4 * m * (2 * m + 1) := by
      have hfac : (4 * m + 2) * (4 * m + 2 - 2) = 4 * m * (2 * m + 1) * 2 := by
        rw [show 4 * m + 2 - 2 = 4 * m by omega]
        ring
      rw [hfac, Nat.mul_div_cancel _ (by decide)]
    let z : ℤ := (if plus then 1 else -1) * (2 * (m : ℤ) ^ 2)
    have hden : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    have hang :
        (((4 * m + 2) * (4 * m + 2 - 2) / 2 : ℕ) : ℝ) * urPhi (4 * m + 2) plus =
          0 + (z : ℝ) * (4 * Real.pi) := by
      rw [hnat, urPhi_four_mul_add_two]
      push_cast [z]
      cases plus <;> simp <;> field_simp
    rw [hm_eq, hang, rotMatrix_add_four_pi_mul_int 0 z, rotMatrix_zero]

/-- UR$n$ signature and weighted-signature factorization of $\tilde P_{n-2k}$ for even
$n \ge 4$ and $2k \le n$. -/
lemma tildeP_urPhase_eq (α β : ℝ) {k n : ℕ} (plus : Bool) (φ₂ : ℝ)
    (hn_even : Even n) (hn : 4 ≤ n) (hk : 2 * k ≤ n) :
    tildeP α β (urPhase n plus φ₂) (n - 2 * k) =
      ((-1 : ℂ) ^ (n / 2 + k)) •
        ∑ r ∈ incSeqs n (2 * k),
          rotMatrix (etaAngle n plus α φ₂ * (signature r : ℝ)) *
            rotMatrix ((n : ℝ) * φ₂ + urPhi n plus * (weightedSignature r : ℝ)) := by
  rw [tildeP_sub_eq_signature α β (urPhase n plus φ₂) hn_even hk]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hdvd : 2 ∣ n * (n - 2) := by
    rcases hn_even with ⟨t, rfl⟩
    exact ⟨t * (t + t - 2), by ring⟩
  have hcast_div : ((n * (n - 2) / 2 : ℕ) : ℝ) = ((n * (n - 2) : ℕ) : ℝ) / 2 := by
    rw [Nat.cast_div hdvd (by norm_num)]
    norm_num
  rw [← rotMatrix_add, genAltForm_revDelta_urPhase_eq plus φ₂ hn_even (by omega) r]
  have hang :
      2 * α * (signature r : ℝ) +
          ((n : ℝ) * φ₂ + ((n * (n - 2) : ℕ) : ℝ) / 2 * urPhi n plus -
            (φ₂ + (n : ℝ) * urPhi n plus - urPhi n plus / 2) * (signature r : ℝ) +
            urPhi n plus * (weightedSignature r : ℝ)) =
        ((n * (n - 2) / 2 : ℕ) : ℝ) * urPhi n plus +
          (etaAngle n plus α φ₂ * (signature r : ℝ) +
            ((n : ℝ) * φ₂ + urPhi n plus * (weightedSignature r : ℝ))) := by
    rw [hcast_div, etaAngle_def]
    ring
  rw [hang, rotMatrix_add, rotMatrix_urPhi_half_n_sub_two plus hn_even hn, one_mul, rotMatrix_add]

/-! ### Trace expansion in Fourier sums -/

/-- Evaluation of the $l = n$ operator $\tilde P_n = (-1)^{n/2} R(n\varphi_2)$ for UR$n$
phases. -/
lemma tildeP_urPhase_n_eq (α β : ℝ) {n : ℕ} (plus : Bool) (φ₂ : ℝ)
    (hn_even : Even n) (hn : 4 ≤ n) :
    tildeP α β (urPhase n plus φ₂) n = ((-1 : ℂ) ^ (n / 2)) • rotMatrix ((n : ℝ) * φ₂) := by
  have h := tildeP_urPhase_eq α β plus φ₂ hn_even hn (k := 0) (by omega)
  simp only [Nat.mul_zero, Nat.sub_zero, add_zero] at h
  let r0 : Fin 0 ↪o Fin n := ⟨⟨Fin.elim0, fun {a} ↦ a.elim0⟩, fun {a} ↦ a.elim0⟩
  have hinc : incSeqs n 0 = {r0} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨mem_incSeqs r0, fun r _ ↦ ?_⟩
    ext i
    exact i.elim0
  have hs0 : signature r0 = 0 := by
    rw [signature_eq]
    exact Fin.sum_univ_zero _
  have hw0 : weightedSignature r0 = 0 := by
    rw [weightedSignature_eq]
    exact Fin.sum_univ_zero _
  rw [h, hinc, Finset.sum_singleton, hs0, hw0]
  simp

private lemma trace_rotMatrix_two_mul (n : ℕ) (plus : Bool) (η : ℝ) (m w : ℤ) :
    (rotMatrix (η * ((2 * m : ℤ) : ℝ) + urPhi n plus * (w : ℝ))).trace =
      Complex.exp (Complex.I * ((η : ℂ) * (m : ℂ))) * (omega n plus) ^ w +
        Complex.exp (-(Complex.I * ((η : ℂ) * (m : ℂ)))) * (omega n plus) ^ (-w) := by
  rw [Matrix.trace_fin_two, rotMatrix_apply_zero_zero, rotMatrix_apply_one_one]
  have harg1 :
      Complex.I * ((((η * ((2 * m : ℤ) : ℝ) + urPhi n plus * (w : ℝ)) : ℝ) : ℂ) / 2) =
        Complex.I * ((η : ℂ) * (m : ℂ)) + (w : ℂ) * (Complex.I * ((urPhi n plus : ℂ) / 2)) := by
    push_cast
    ring
  have harg2 :
      -(Complex.I * ((η : ℂ) * (m : ℂ)) + (w : ℂ) * (Complex.I * ((urPhi n plus : ℂ) / 2))) =
        -(Complex.I * ((η : ℂ) * (m : ℂ))) +
          ((-w : ℤ) : ℂ) * (Complex.I * ((urPhi n plus : ℂ) / 2)) := by
    push_cast
    ring
  rw [harg1, harg2, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul, Complex.exp_int_mul,
    ← omega_def]

private lemma sum_Icc_neg_to_pos (k : ℕ) (h : ℤ → ℂ) :
    ∑ m ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), h m =
      h 0 + ∑ a ∈ Finset.Icc 1 k, (h (a : ℤ) + h (-(a : ℤ))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc_int :
        Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
          insert (-((k + 1 : ℕ) : ℤ))
            (insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hIcc_nat : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext a
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 :
        -((k + 1 : ℕ) : ℤ) ∉
          insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) (k : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot2 : ((k + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    have hnot3 : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc_int, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih,
      hIcc_nat, Finset.sum_insert hnot3]
    ring

/-- Expansion of $\mathrm{Tr}(\tilde P_n^\dagger \tilde P_{n-2k})$ in terms of the
signature-restricted Fourier sums $A_s^{(k)}$. -/
lemma hsInner_tildeP_urPhase_eq_fourierSum (α β : ℝ) {k n : ℕ} (plus : Bool) (φ₂ : ℝ)
    (hn_even : Even n) (hn : 4 ≤ n) (hk2 : k ≤ n / 2) :
    hsInner (tildeP α β (urPhase n plus φ₂) n)
        (tildeP α β (urPhase n plus φ₂) (n - 2 * k)) =
      (-1 : ℂ) ^ k * (fourierSum n k plus 0 + star (fourierSum n k plus 0)) +
        (-1 : ℂ) ^ k * ∑ a ∈ Finset.Icc 1 k,
          (Complex.exp (Complex.I * ((etaAngle n plus α φ₂ : ℂ) * (a : ℂ))) *
              (fourierSum n k plus (2 * a : ℤ) +
                star (fourierSum n k plus (-(2 * a : ℤ)))) +
            Complex.exp (-(Complex.I * ((etaAngle n plus α φ₂ : ℂ) * (a : ℂ)))) *
              (star (fourierSum n k plus (2 * a : ℤ)) +
                fourierSum n k plus (-(2 * a : ℤ)))) := by
  have hk_le : 2 * k ≤ n := by omega
  rw [hsInner_def, tildeP_urPhase_n_eq α β plus φ₂ hn_even hn,
    tildeP_urPhase_eq α β plus φ₂ hn_even hn hk_le,
    Matrix.conjTranspose_smul, rotMatrix_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.mul_sum]
  have hstar_pow : star ((-1 : ℂ) ^ (n / 2)) = (-1 : ℂ) ^ (n / 2) := by
    rw [star_pow, star_neg, star_one]
  have hpow_mul : (-1 : ℂ) ^ (n / 2) * (-1 : ℂ) ^ (n / 2 + k) = (-1 : ℂ) ^ k := by
    rw [← pow_add, show n / 2 + (n / 2 + k) = 2 * (n / 2) + k by omega, pow_add, pow_mul]
    norm_num
  rw [hstar_pow, hpow_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
  have hsum_simp :
      (∑ r ∈ incSeqs n (2 * k),
          (rotMatrix (-((n : ℝ) * φ₂)) *
            (rotMatrix (etaAngle n plus α φ₂ * (signature r : ℝ)) *
              rotMatrix ((n : ℝ) * φ₂ + urPhi n plus * (weightedSignature r : ℝ)))).trace) =
        ∑ r ∈ incSeqs n (2 * k),
          (rotMatrix (etaAngle n plus α φ₂ * (signature r : ℝ) +
            urPhi n plus * (weightedSignature r : ℝ))).trace := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← rotMatrix_add, ← rotMatrix_add]
    congr 2
    ring
  rw [hsum_simp]
  have hfib :
      (∑ r ∈ incSeqs n (2 * k),
          (rotMatrix (etaAngle n plus α φ₂ * (signature r : ℝ) +
            urPhi n plus * (weightedSignature r : ℝ))).trace) =
        ∑ m ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
          ∑ r ∈ (incSeqs n (2 * k)).filter (fun r ↦ signature r / 2 = m),
            (rotMatrix (etaAngle n plus α φ₂ * (signature r : ℝ) +
              urPhi n plus * (weightedSignature r : ℝ))).trace := by
    refine (Finset.sum_fiberwise_of_maps_to (g := fun r ↦ signature r / 2) ?_ _).symm
    intro r _
    rcases abs_le.mp (abs_signature_le r) with ⟨hlo, hhi⟩
    simp only [Finset.mem_Icc]
    omega
  rw [hfib]
  have hinner :
      ∀ m ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
        (∑ r ∈ (incSeqs n (2 * k)).filter (fun r ↦ signature r / 2 = m),
            (rotMatrix (etaAngle n plus α φ₂ * (signature r : ℝ) +
              urPhi n plus * (weightedSignature r : ℝ))).trace) =
          Complex.exp (Complex.I * ((etaAngle n plus α φ₂ : ℂ) * (m : ℂ))) *
              fourierSum n k plus (2 * m) +
            Complex.exp (-(Complex.I * ((etaAngle n plus α φ₂ : ℂ) * (m : ℂ)))) *
              star (fourierSum n k plus (2 * m)) := by
    intro m _
    have hfilt_eq :
        (incSeqs n (2 * k)).filter (fun r ↦ signature r / 2 = m) =
          (incSeqs n (2 * k)).filter (fun r ↦ signature r = 2 * m) := by
      ext r
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ ↦ ?_
      rcases even_signature r with ⟨t, ht⟩
      constructor
      · intro h
        have ht' : signature r = 2 * t := by omega
        rw [ht', Int.mul_ediv_cancel_left t (by norm_num)] at h
        omega
      · intro h
        rw [h, Int.mul_ediv_cancel_left m (by norm_num)]
    rw [hfilt_eq]
    have hcongr :
        (∑ r ∈ (incSeqs n (2 * k)).filter (fun r ↦ signature r = 2 * m),
            (rotMatrix (etaAngle n plus α φ₂ * (signature r : ℝ) +
              urPhi n plus * (weightedSignature r : ℝ))).trace) =
          ∑ r ∈ (incSeqs n (2 * k)).filter (fun r ↦ signature r = 2 * m),
            (Complex.exp (Complex.I * ((etaAngle n plus α φ₂ : ℂ) * (m : ℂ))) *
                (omega n plus) ^ (weightedSignature r) +
              Complex.exp (-(Complex.I * ((etaAngle n plus α φ₂ : ℂ) * (m : ℂ)))) *
                (omega n plus) ^ (-weightedSignature r)) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_filter] at hr
      rw [hr.2]
      exact trace_rotMatrix_two_mul n plus (etaAngle n plus α φ₂) m (weightedSignature r)
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← fourierSum_def, ← star_fourierSum]
  rw [Finset.sum_congr rfl hinner,
    sum_Icc_neg_to_pos k (fun m ↦
      Complex.exp (Complex.I * ((etaAngle n plus α φ₂ : ℂ) * (m : ℂ))) *
          fourierSum n k plus (2 * m) +
        Complex.exp (-(Complex.I * ((etaAngle n plus α φ₂ : ℂ) * (m : ℂ)))) *
          star (fourierSum n k plus (2 * m)))]
  simp only [Int.cast_zero, mul_zero, Complex.exp_zero, one_mul, neg_zero]
  rw [mul_add]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  push_cast
  ring_nf

/-- Deduction of the trace cancellation condition $\mathrm{Tr}(\tilde P_n^\dagger \tilde P_{n-2k})
= 2\binom{n/2}{k}$ from the Fourier identities $A_0^{(k)} = (-1)^k \binom{n/2}{k}$ and
$A_{2a}^{(k)} = -(A_{-2a}^{(k)})^*$. -/
lemma hsInner_tildeP_urPhase_eq_of_fourier (α β : ℝ) {k n : ℕ} (plus : Bool) (φ₂ : ℝ)
    (hn_even : Even n) (hn : 4 ≤ n) (hk2 : k ≤ n / 2)
    (h0 : fourierSum n k plus 0 = (-1 : ℂ) ^ k * (Nat.choose (n / 2) k : ℂ))
    (hnonzero : ∀ a ∈ Finset.Icc 1 k,
      fourierSum n k plus (2 * a : ℤ) = -star (fourierSum n k plus (-(2 * a : ℤ)))) :
    hsInner (tildeP α β (urPhase n plus φ₂) n)
        (tildeP α β (urPhase n plus φ₂) (n - 2 * k)) =
      2 * (Nat.choose (n / 2) k : ℂ) := by
  rw [hsInner_tildeP_urPhase_eq_fourierSum α β plus φ₂ hn_even hn hk2]
  have hsum_zero :
      (∑ a ∈ Finset.Icc 1 k,
          (Complex.exp (Complex.I * ((etaAngle n plus α φ₂ : ℂ) * (a : ℂ))) *
              (fourierSum n k plus (2 * a : ℤ) +
                star (fourierSum n k plus (-(2 * a : ℤ)))) +
            Complex.exp (-(Complex.I * ((etaAngle n plus α φ₂ : ℂ) * (a : ℂ)))) *
              (star (fourierSum n k plus (2 * a : ℤ)) +
                fourierSum n k plus (-(2 * a : ℤ))))) = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have h1 := hnonzero a ha
    have h2 : star (fourierSum n k plus (2 * a : ℤ)) = -fourierSum n k plus (-(2 * a : ℤ)) := by
      have hs := congrArg star h1
      simpa only [star_neg, star_star] using hs
    rw [h2, h1]
    ring
  rw [hsum_zero, mul_zero, add_zero, h0]
  have hstar0 :
      star ((-1 : ℂ) ^ k * (Nat.choose (n / 2) k : ℂ)) =
        (-1 : ℂ) ^ k * (Nat.choose (n / 2) k : ℂ) := by
    simp [star_pow]
  rw [hstar0]
  have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc (-1 : ℂ) ^ k *
        ((-1 : ℂ) ^ k * (Nat.choose (n / 2) k : ℂ) +
          (-1 : ℂ) ^ k * (Nat.choose (n / 2) k : ℂ))
      = 2 * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k * (Nat.choose (n / 2) k : ℂ)) := by ring
    _ = 2 * (Nat.choose (n / 2) k : ℂ) := by rw [hsq, one_mul]

end

end

end Papers.arxiv_2604_25807
