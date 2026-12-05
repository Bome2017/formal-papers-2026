module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiyu Wu and Hengyun Yang, "Local Derivations
   on a Block-type Lie Algebra", arXiv:2607.23102, https://arxiv.org/abs/2607.23102. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23102.Derivations

/-!
# Axis Normalization for Local Derivations on the Block-Type Lie Algebra

This module normalizes an arbitrary local Lie derivation `Δ` on the Block-type Lie algebra
`Papers.arxiv_2607_23102.BlockTypeLie K` over a field `K` of characteristic zero along both
coordinate axes `{L_{0,i} | i ∈ ℕ}` and `{L_{α,0} | α ∈ ℤ}` by subtracting suitable global Lie
derivations.

## Main declarations

* `Papers.arxiv_2607_23102.BlockTypeLie.coeff_basisElem_zero_left_eq_zero_of_zero_zero`,
  `Papers.arxiv_2607_23102.BlockTypeLie.basisElem_zero_left_eq_coeff_smul_of_zero_zero`,
  `Papers.arxiv_2607_23102.BlockTypeLie.exists_der_sub_basisElem_zero_left`: after subtracting a
  global derivation, a local derivation vanishes on every vertical axis basis element
  `basisElem 0 i`.
* `Papers.arxiv_2607_23102.BlockTypeLie.exists_of_coeff_basisElem_zero_right_ne_zero`,
  `Papers.arxiv_2607_23102.BlockTypeLie.coeff_basisElem_zero_right_eq_zero`,
  `Papers.arxiv_2607_23102.BlockTypeLie.exists_finset_basisElem_zero_right`: if
  `Δ (basisElem 0 0) = 0`, then `Δ (basisElem α 0)` is supported only on `(s * α, k)` with
  `1 ≤ s ≤ k + 1`.
* `Papers.arxiv_2607_23102.BlockTypeLie.coeff_basisElem_zero_right_eq_zero_of_ne`,
  `Papers.arxiv_2607_23102.BlockTypeLie.exists_finset_basisElem_zero_right_diag`: if
  `Δ (basisElem 0 0) = 0`, then `Δ (basisElem α 0)` is supported only on `(α, k)`.
* `Papers.arxiv_2607_23102.BlockTypeLie.exists_der_sub_zero_left_and_ge_two`: normalization
  vanishing on `basisElem 0 i` (`i : ℕ`) and `basisElem α 0` (`2 ≤ α`).
* `Papers.arxiv_2607_23102.BlockTypeLie.exists_der_sub_zero_left_and_pos`: normalization
  vanishing on `basisElem 0 i` (`i : ℕ`) and `basisElem α 0` (`1 ≤ α`).
* `Papers.arxiv_2607_23102.BlockTypeLie.exists_der_sub_axes`: full axis normalization vanishing
  on all `basisElem 0 i` (`i : ℕ`) and all `basisElem α 0` (`α : ℤ`).

## Source correspondence

In `local_derivations_on_a_Block-type_Lie_algebra.tex`:
* `lem1`: `Papers.arxiv_2607_23102.BlockTypeLie.coeff_basisElem_zero_left_eq_zero_of_zero_zero`,
  `Papers.arxiv_2607_23102.BlockTypeLie.basisElem_zero_left_eq_coeff_smul_of_zero_zero`,
  `Papers.arxiv_2607_23102.BlockTypeLie.exists_der_sub_basisElem_zero_left`.
* `lem2`: `Papers.arxiv_2607_23102.BlockTypeLie.exists_of_coeff_basisElem_zero_right_ne_zero`,
  `Papers.arxiv_2607_23102.BlockTypeLie.coeff_basisElem_zero_right_eq_zero`,
  `Papers.arxiv_2607_23102.BlockTypeLie.exists_finset_basisElem_zero_right`.
* `lem3`: `Papers.arxiv_2607_23102.BlockTypeLie.coeff_basisElem_zero_right_eq_zero_of_ne`,
  `Papers.arxiv_2607_23102.BlockTypeLie.exists_finset_basisElem_zero_right_diag`.
* `lem4`: `Papers.arxiv_2607_23102.BlockTypeLie.exists_der_sub_zero_left_and_ge_two` (generalizes
  `lem4` by omitting the redundant `Δ(L_{0,0}) = 0` hypothesis).
* `lem5`: `Papers.arxiv_2607_23102.BlockTypeLie.exists_der_sub_zero_left_and_pos`.
* `lem6`: `Papers.arxiv_2607_23102.BlockTypeLie.exists_der_sub_axes`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_23102

namespace BlockTypeLie

section Helpers

private lemma support_zero {R : Type*} [CommRing R] : (0 : BlockTypeLie R).support = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
    have h := (mem_support_iff (0 : BlockTypeLie R) p.1 p.2).mp hp; simp at h

private lemma coeff_smul_basisElem_of_ne {R : Type*} [CommRing R] (c : R)
    {α μ : ℤ} {i r : ℕ} (hne : ¬ (α = μ ∧ i = r)) :
    (c • (basisElem α i : BlockTypeLie R)).coeff μ r = 0 := by
  rw [coeff_smul, coeff_basisElem, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]

private lemma not_mul_eq_mul_of_coprime {p a b c : ℕ}
    (hc0 : 0 < c) (hcp : c < p) (hcop : Nat.Coprime p b) : c * b ≠ a * p := fun heq ↦ by
  have hle : p ≤ c := Nat.le_of_dvd hc0 (hcop.dvd_of_dvd_mul_right ⟨a, by rw [heq, mul_comm]⟩)
  omega

private lemma exists_min_max_nat {P : ℕ → Prop} (N : ℕ) (hbound : ∀ s, N < s → ¬ P s)
    (hEx : ∃ s, P s) :
    ∃ p q : ℕ, p ≤ q ∧ P p ∧ P q ∧ (∀ s, s < p → ¬ P s) ∧ (∀ s, q < s → ¬ P s) := by
  classical
  let S : Finset ℕ := (Finset.range (N + 1)).filter P
  obtain ⟨s₀, hs₀⟩ := hEx
  have hs₀_le : s₀ ≤ N := by by_contra hlt; exact hbound s₀ (by omega) hs₀
  have hS_ne : S.Nonempty := ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs₀⟩⟩
  refine ⟨S.min' hS_ne, S.max' hS_ne, Finset.min'_le S _ (Finset.max'_mem S hS_ne),
    (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2,
    (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2, fun s hsp hsP ↦ ?_, fun s hqs hsP ↦ ?_⟩
  · have hp_lt : S.min' hS_ne ≤ N := Nat.lt_succ_iff.mp
      (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).1)
    have hps := Finset.min'_le S s (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsP⟩)
    omega
  · have hs_le : s ≤ N := by by_contra hlt; exact hbound s (by omega) hsP
    have hsq := Finset.le_max' S s (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsP⟩)
    omega

private lemma exists_min_max_int {P : ℤ → Prop} (N : ℕ)
    (hbound : ∀ s : ℤ, (N : ℤ) < |s| → ¬ P s) (hEx : ∃ s, P s) :
    ∃ l m : ℤ, l ≤ m ∧ P l ∧ P m ∧ (∀ s, s < l → ¬ P s) ∧ (∀ s, m < s → ¬ P s) := by
  classical
  let box : Finset ℤ := (Finset.range (2 * N + 1)).image (fun i : ℕ ↦ (i : ℤ) - (N : ℤ))
  have hmem_box : ∀ s : ℤ, |s| ≤ (N : ℤ) → s ∈ box := fun s hs ↦ by
    have hab := abs_le.mp hs
    exact Finset.mem_image.mpr ⟨(s + (N : ℤ)).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  let S : Finset ℤ := box.filter P
  obtain ⟨s₀, hs₀⟩ := hEx
  have hs₀_abs : |s₀| ≤ (N : ℤ) := by by_contra hlt; exact hbound s₀ (by omega) hs₀
  have hS_ne : S.Nonempty := ⟨s₀, Finset.mem_filter.mpr ⟨hmem_box s₀ hs₀_abs, hs₀⟩⟩
  refine ⟨S.min' hS_ne, S.max' hS_ne, Finset.min'_le S _ (Finset.max'_mem S hS_ne),
    (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2,
    (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2, fun s hsl hsP ↦ ?_, fun s hms hsP ↦ ?_⟩
  · have hs_abs : |s| ≤ (N : ℤ) := by by_contra hlt; exact hbound s (by omega) hsP
    have hls := Finset.min'_le S s (Finset.mem_filter.mpr ⟨hmem_box s hs_abs, hsP⟩); omega
  · have hs_abs : |s| ≤ (N : ℤ) := by by_contra hlt; exact hbound s (by omega) hsP
    have hsm := Finset.le_max' S s (Finset.mem_filter.mpr ⟨hmem_box s hs_abs, hsP⟩); omega

private lemma nat_rec_vanish_below {K : Type*} [Field K] (a b : ℕ → K) (lam mu x : K)
    (hx : x ≠ 0) (hmu : mu ≠ 0) (p : ℕ)
    (hrec : ∀ s : ℕ, a s = (if 1 ≤ s then lam * b (s - 1) else 0) + mu * x * b s)
    (ha : ∀ s, s < p → a s = 0) : ∀ s, s < p → b s = 0 := fun s hsp ↦ by
  induction s with
  | zero =>
    have h0 := hrec 0; rw [ha 0 hsp] at h0
    simp only [show ¬ 1 ≤ 0 by omega, ↓reduceIte, zero_add] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (mul_ne_zero hmu hx)
  | succ s ih =>
    have h1 := hrec (s + 1)
    simp only [Nat.add_sub_cancel, show 1 ≤ s + 1 by omega, ↓reduceIte] at h1
    rw [ha (s + 1) hsp, ih (by omega), mul_zero, zero_add] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero hmu hx)

private lemma nat_rec_vanish_above {K : Type*} [Field K] (a b : ℕ → K) (lam mu x : K)
    (hlam : lam ≠ 0) (q M : ℕ)
    (hrec : ∀ s : ℕ, a s = (if 1 ≤ s then lam * b (s - 1) else 0) + mu * x * b s)
    (ha : ∀ s, q < s → a s = 0) (hbM : ∀ s, M < s → b s = 0) : ∀ s, q ≤ s → b s = 0 := by
  have hstep : ∀ t s : ℕ, q ≤ s → M + 1 ≤ s + t → b s = 0 := fun t ↦ by
    induction t with
    | zero => intro s _ hsM; exact hbM s (by omega)
    | succ t ih =>
      intro s hqs hsM; have h1 := hrec (s + 1)
      simp only [Nat.add_sub_cancel, show 1 ≤ s + 1 by omega, ↓reduceIte] at h1
      rw [ha (s + 1) (by omega), ih (s + 1) (by omega) (by omega), mul_zero, add_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hlam
  exact fun s hqs ↦ hstep (M + 1) s hqs (by omega)

private lemma nat_rec_elim_eq_zero {K : Type*} [Field K] [CharZero K]
    (a : ℕ → K) (lam mu : K) (hlam : lam ≠ 0) (hmu : mu ≠ 0) {p q : ℕ} (hpq : p ≤ q)
    (hrec : ∀ x : K, x ≠ 0 → ∃ b : ℕ → K,
      (∀ s, a s = (if 1 ≤ s then lam * b (s - 1) else 0) + mu * x * b s) ∧
      (∀ s, s < p → b s = 0) ∧ (∀ s, q ≤ s → b s = 0)) : a p = 0 := by
  rcases eq_or_lt_of_le hpq with rfl | hpq_lt
  · obtain ⟨b, hbrec, hblt, hbge⟩ := hrec (1 : K) one_ne_zero
    have hp := hbrec p; rw [hbge p (le_refl p), mul_zero, add_zero] at hp
    split_ifs at hp with hp1
    · rw [hblt (p - 1) (by omega), mul_zero] at hp; exact hp
    · exact hp
  · let n : ℕ := q - p
    have hinf : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
    have helim := @coeff_elimination K _ hinf n (by omega) (fun r ↦ a (p + r))
      (fun _ ↦ lam) (fun _ ↦ mu) (fun _ _ _ ↦ hlam) (fun _ _ ↦ hmu) (fun x hx ↦ by
        obtain ⟨b, hbrec, hblt, hbge⟩ := hrec x hx
        refine ⟨fun r ↦ b (p + r), ?_, ?_, ?_⟩
        · have hb0 := hbrec p
          split_ifs at hb0 with hp1
          · rw [hblt (p - 1) (by omega), mul_zero, zero_add] at hb0; exact hb0
          · rw [zero_add] at hb0; exact hb0
        · intro r hr1 _; have hbr := hbrec (p + r)
          simp only [show 1 ≤ p + r by omega, ↓reduceIte,
            show p + r - 1 = p + (r - 1) by omega] at hbr
          exact hbr
        · have hbq := hbrec q
          simp only [show 1 ≤ q by omega, ↓reduceIte, hbge q (le_refl q), mul_zero, add_zero] at hbq
          dsimp only; rw [show p + n = q by omega, show p + (n - 1) = q - 1 by omega]; exact hbq)
    simpa using helim 0 (Nat.zero_le n)

private lemma int_rec_vanish_below {K : Type*} [Field K] (c b lam mu : ℤ → K) (x : K) (hx : x ≠ 0)
    (l B : ℤ) (hrec : ∀ s : ℤ, c s = lam s * b (s - 1) + mu s * x * b s)
    (hc : ∀ s, s < l → c s = 0) (hmu : ∀ s, s < l → mu s ≠ 0)
    (hbB : ∀ s, B < |s| → b s = 0) : ∀ s, s < l → b s = 0 := by
  let B' : ℤ := max B 0 + 1
  have hup : ∀ n : ℕ, ∀ s : ℤ, s < l → s ≤ -B' + (n : ℤ) → b s = 0 := fun n ↦ by
    induction n with
    | zero => intro s _ hsB; apply hbB s; rw [abs_of_neg (by omega)]; omega
    | succ n ih =>
      intro s hsl hsB; have hrec_s := hrec s
      rw [hc s hsl, ih (s - 1) (by omega) (by omega), mul_zero, zero_add] at hrec_s
      exact (mul_eq_zero.mp hrec_s.symm).resolve_left (mul_ne_zero (hmu s hsl) hx)
  exact fun s hsl ↦ hup (s + B').toNat s hsl (by omega)

private lemma int_rec_vanish_above {K : Type*} [Field K] (c b lam mu : ℤ → K) (x : K)
    (m B : ℤ) (hrec : ∀ s : ℤ, c s = lam s * b (s - 1) + mu s * x * b s)
    (hc : ∀ s, m < s → c s = 0) (hlam : ∀ s, m < s → lam s ≠ 0)
    (hbB : ∀ s, B < |s| → b s = 0) : ∀ s, m ≤ s → b s = 0 := by
  let B' : ℤ := max B 0 + 1
  have hdown : ∀ n : ℕ, ∀ s : ℤ, m ≤ s → B' ≤ s + (n : ℤ) → b s = 0 := fun n ↦ by
    induction n with
    | zero => intro s _ hsB; apply hbB s; rw [abs_of_nonneg (by omega)]; omega
    | succ n ih =>
      intro s hms hsB; have hrec_s := hrec (s + 1); have hsub : s + 1 - 1 = s := by omega
      rw [hc (s + 1) (by omega), ih (s + 1) (by omega) (by omega), hsub, mul_zero,
        add_zero] at hrec_s
      exact (mul_eq_zero.mp hrec_s.symm).resolve_left (hlam (s + 1) (by omega))
  exact fun s hms ↦ hdown (B' - s).toNat s hms (by omega)

private lemma int_rec_elim_eq_zero {K : Type*} [Field K] [CharZero K]
    (c lam mu : ℤ → K) {L M : ℤ} (hLM : L ≤ M)
    (hlam : ∀ s, L < s → s ≤ M → lam s ≠ 0) (hmu : ∀ s, L ≤ s → s < M → mu s ≠ 0)
    (h : ∀ x : K, x ≠ 0 → ∃ b : ℤ → K,
      (∀ s, c s = lam s * b (s - 1) + mu s * x * b s) ∧
      (lam L = 0 ∨ b (L - 1) = 0) ∧ (mu M = 0 ∨ b M = 0)) :
    ∀ s, L ≤ s → s ≤ M → c s = 0 := by
  rcases eq_or_lt_of_le hLM with rfl | hLM_lt
  · intro s hs1 hs2; obtain rfl : s = L := le_antisymm hs2 hs1
    obtain ⟨b, hrec, hL, hM⟩ := h (1 : K) one_ne_zero
    have h1 : lam s * b (s - 1) = 0 := hL.elim (by simp [·]) (by simp [·])
    have h2 : mu s * (1 : K) * b s = 0 := hM.elim (by simp [·]) (by simp [·])
    rw [hrec s, h1, h2, add_zero]
  · have hinf : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
    refine @coeff_elimination_int K _ hinf L M hLM_lt c lam mu hlam hmu fun x hx ↦ ?_
    obtain ⟨b, hrec, hL, hM⟩ := h x hx
    refine ⟨b, ?_, fun s _ _ ↦ hrec s, ?_⟩
    · have h1 : lam L * b (L - 1) = 0 := hL.elim (by simp [·]) (by simp [·])
      have hL_eq := hrec L; rw [h1, zero_add] at hL_eq; exact hL_eq
    · have h2 : mu M * x * b M = 0 := hM.elim (by simp [·]) (by simp [·])
      have hM_eq := hrec M; rw [h2, add_zero] at hM_eq; exact hM_eq

private lemma coeff_linear_fst_eq_zero_of_step {K : Type*} [Field K] (v : BlockTypeLie K)
    (γ₀ δ : ℤ) (hδ : δ ≠ 0) (k : ℕ)
    (hstep : ∀ s : ℕ, v.coeff (γ₀ + (s : ℤ) * δ) k ≠ 0 →
      v.coeff (γ₀ + ((s + 1 : ℕ) : ℤ) * δ) k ≠ 0) : v.coeff γ₀ k = 0 := by
  by_contra h0
  have hne : ∀ s : ℕ, v.coeff (γ₀ + (s : ℤ) * δ) k ≠ 0 := fun s ↦ by
    induction s with | zero => simpa using h0 | succ s ih => exact hstep s ih
  obtain ⟨N, hN⟩ := exists_coeff_eq_zero_of_fst_abs_gt v
  let s : ℕ := N + γ₀.natAbs + 1
  have h_abs_s : (s : ℤ) ≤ |(s : ℤ) * δ| := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg s)]
    exact le_mul_of_one_le_right (Int.natCast_nonneg s) (Int.one_le_abs hδ)
  have h_tri : |(s : ℤ) * δ| - |γ₀| ≤ |γ₀ + (s : ℤ) * δ| := by
    simpa [sub_neg_eq_add, add_comm] using abs_sub_abs_le_abs_sub ((s : ℤ) * δ) (-γ₀)
  have hγ₀_le : |γ₀| ≤ (γ₀.natAbs : ℤ) := by rw [← Int.natCast_natAbs]
  exact hne s (hN (γ₀ + (s : ℤ) * δ) k (by omega))

private lemma coeff_neg_fst_eq_zero_of_snd_step {K : Type*} [Field K] (v : BlockTypeLie K)
    (i : ℕ) (hi : 1 ≤ i)
    (hstep : ∀ γ : ℤ, γ < 0 → ∀ k : ℕ, v.coeff γ k ≠ 0 →
      ∃ γ' : ℤ, γ' < 0 ∧ v.coeff γ' (k + i) ≠ 0) :
    ∀ γ : ℤ, γ < 0 → ∀ k : ℕ, v.coeff γ k = 0 := by
  obtain ⟨N, hN⟩ := exists_coeff_eq_zero_of_snd_gt v
  have hrec : ∀ d : ℕ, ∀ γ : ℤ, γ < 0 → ∀ k : ℕ, N + 1 ≤ k + d → v.coeff γ k = 0 := fun d ↦ by
    induction d with
    | zero => intro γ _ k hk; exact hN γ k (by omega)
    | succ d ih =>
      intro γ hγ k hk; by_contra hne
      obtain ⟨γ', hγ', hne'⟩ := hstep γ hγ k hne; exact hne' (ih γ' hγ' (k + i) (by omega))
  exact fun γ hγ k ↦ hrec (N + 1) γ hγ k (by omega)

private lemma int_mul_add_ne_zero {α j : ℤ} (hj1 : 1 ≤ j) (hj2 : j < α) (s : ℤ) :
    j + s * α ≠ 0 := by
  rcases le_or_gt 0 s with hs | hs
  · have hmul : 0 ≤ s * α := mul_nonneg hs (by omega); omega
  · have hmul : s * α ≤ (-1) * α := mul_le_mul_of_nonneg_right (by omega) (by omega); omega

private lemma local_coeff_basisElem_zero_left_add_smul {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ) (h00 : Δ (basisElem 0 0) = 0) (i : ℕ) (x : K) :
    ∃ (v : BlockTypeLie K) (d : K), ∀ γ : ℤ, ∀ r : ℕ,
      (Δ (basisElem 0 i)).coeff γ r =
        (if i ≤ r then (-((((i : ℤ) + 1) * γ : ℤ) : K)) * v.coeff γ (r - i) else 0) +
          x * (-(γ : K) * v.coeff γ r) + d * ((i : K) * if 0 = γ ∧ i = r then 1 else 0) := by
  let u : BlockTypeLie K := basisElem 0 i + x • basisElem 0 0
  obtain ⟨v, d, hv⟩ := exists_ad_add_smul_outerDerD0 hΔ u
  refine ⟨v, d, fun γ r ↦ ?_⟩
  have hlin : Δ u = Δ (basisElem 0 i) := by
    dsimp only [u]; rw [map_add, map_smul, h00, smul_zero, add_zero]
  rw [show (Δ (basisElem 0 i)).coeff γ r = (⁅v, u⁆ + d • outerDerD0 K u).coeff γ r by
    rw [← hlin, hv]]
  dsimp only [u]
  rw [lie_add, lie_smul, map_add, map_smul, outerDerD0_basisElem, outerDerD0_basisElem]
  simp only [Nat.cast_zero, zero_smul, smul_zero, add_zero, coeff_add, coeff_smul,
    coeff_lie_basisElem_zero_left, coeff_basisElem, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
    zero_add, one_mul]

private lemma local_coeff_basisElem_zero_right_shifted_rec {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ) (h00 : Δ (basisElem 0 0) = 0)
    {α j : ℤ} (hα : 1 ≤ α) (hj0 : 0 ≤ j) (hj_lt : j < α) (k : ℕ) (x : K) :
    ∃ (b : ℤ → K) (B : ℤ),
      (∀ s : ℤ, (Δ (basisElem α 0)).coeff (j + s * α) k =
        ((((k : ℤ) + 2 - s) * α - j : ℤ) : K) * b (s - 1) +
          (-((j + s * α : ℤ) : K)) * x * b s) ∧
      (∀ s : ℤ, B < |s| → b s = 0) := by
  let u : BlockTypeLie K := basisElem α 0 + x • basisElem 0 0
  obtain ⟨v, _, hv⟩ := exists_ad_add_smul_outerDerD0 hΔ u
  have hlin : Δ u = Δ (basisElem α 0) := by
    dsimp only [u]; rw [map_add, map_smul, h00, smul_zero, add_zero]
  obtain ⟨M, hM⟩ := exists_coeff_eq_zero_of_fst_abs_gt v
  refine ⟨fun s ↦ v.coeff (j + s * α) k, (M : ℤ) + α, fun s ↦ ?_, fun s hs ↦ ?_⟩
  · have hcoeff := congrArg (fun y : BlockTypeLie K ↦ y.coeff (j + s * α) k) hv
    rw [hlin] at hcoeff; dsimp only [u] at hcoeff
    rw [lie_add, lie_smul, map_add, map_smul, outerDerD0_basisElem, outerDerD0_basisElem] at hcoeff
    simp only [Nat.cast_zero, zero_smul, smul_zero, add_zero, coeff_add, coeff_smul,
      coeff_lie_basisElem_zero_right] at hcoeff
    rw [show j + s * α - α = j + (s - 1) * α by ring,
      show ((k : ℤ) + 1) * α - (j + (s - 1) * α) = ((k : ℤ) + 2 - s) * α - j by ring,
      show ((k : ℤ) + 1) * 0 - (j + s * α - 0) = -(j + s * α) by ring, sub_zero,
      Int.cast_neg] at hcoeff
    rw [hcoeff]; ring
  · apply hM (j + s * α) k
    have h_abs_s : |s| ≤ |s * α| := by
      rw [abs_mul, abs_of_pos (by omega : 0 < α)]; exact le_mul_of_one_le_right (abs_nonneg s) hα
    have h_tri : |s * α| - |j| ≤ |j + s * α| := by
      simpa [sub_neg_eq_add, add_comm] using abs_sub_abs_le_abs_sub (s * α) (-j)
    have hj_abs : |j| < α := by rw [abs_of_nonneg hj0]; exact hj_lt
    omega

private lemma local_coeff_basisElem_zero_right_pair {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ) (α β : ℤ) (x : K) :
    ∃ v : BlockTypeLie K, ∀ γ : ℤ, ∀ k : ℕ,
      (Δ (basisElem α 0)).coeff γ k + x * (Δ (basisElem β 0)).coeff γ k =
        ((((k : ℤ) + 2) * α - γ : ℤ) : K) * v.coeff (γ - α) k +
          x * (((((k : ℤ) + 2) * β - γ : ℤ) : K) * v.coeff (γ - β) k) := by
  let u : BlockTypeLie K := basisElem α 0 + x • basisElem β 0
  obtain ⟨v, _, hv⟩ := exists_ad_add_smul_outerDerD0 hΔ u
  refine ⟨v, fun γ k ↦ ?_⟩
  have heq := congrArg (fun y : BlockTypeLie K ↦ y.coeff γ k) hv
  dsimp only [u] at heq
  rw [map_add, map_smul, map_add, map_smul, outerDerD0_basisElem, outerDerD0_basisElem] at heq
  simp only [Nat.cast_zero, zero_smul, smul_zero, add_zero, lie_add, lie_smul, coeff_add,
    coeff_smul, coeff_lie_basisElem_zero_right] at heq
  rw [show ((k : ℤ) + 1) * α - (γ - α) = ((k : ℤ) + 2) * α - γ by ring,
    show ((k : ℤ) + 1) * β - (γ - β) = ((k : ℤ) + 2) * β - γ by ring] at heq
  exact heq

private lemma coeff_pair_vanish_left {K : Type*} [Field K] [CharZero K] (v : BlockTypeLie K)
    (k : ℕ) (c₁ c₂ : ℤ → K) (α β : ℤ) {x : K}
    (hv : ∀ γ : ℤ, c₁ γ + x * c₂ γ =
      ((((k : ℤ) + 2) * α - γ : ℤ) : K) * v.coeff (γ - α) k +
        x * (((((k : ℤ) + 2) * β - γ : ℤ) : K) * v.coeff (γ - β) k))
    (γ₀ δ : ℤ) (hδ : δ ≠ 0) (γs : ℕ → ℤ) (hc₁ : ∀ s, c₁ (γs s) = 0) (hc₂ : ∀ s, c₂ (γs s) = 0)
    (h1 : ∀ s : ℕ, γs s - α = γ₀ + (s : ℤ) * δ)
    (h2 : ∀ s : ℕ, γs s - β = γ₀ + ((s + 1 : ℕ) : ℤ) * δ)
    (hA : ∀ s : ℕ, ((k : ℤ) + 2) * α - γs s ≠ 0) : v.coeff γ₀ k = 0 := by
  refine coeff_linear_fst_eq_zero_of_step v γ₀ δ hδ k fun s hs hnext ↦ ?_
  have hstep := hv (γs s)
  rw [hc₁ s, hc₂ s, mul_zero, add_zero, h1 s, h2 s, hnext, mul_zero, mul_zero, add_zero] at hstep
  exact hs ((mul_eq_zero.mp hstep.symm).resolve_left (Int.cast_ne_zero.mpr (hA s)))

private lemma coeff_pair_vanish_right {K : Type*} [Field K] [CharZero K] (v : BlockTypeLie K)
    (k : ℕ) (c₁ c₂ : ℤ → K) (α β : ℤ) {x : K} (hx : x ≠ 0)
    (hv : ∀ γ : ℤ, c₁ γ + x * c₂ γ =
      ((((k : ℤ) + 2) * α - γ : ℤ) : K) * v.coeff (γ - α) k +
        x * (((((k : ℤ) + 2) * β - γ : ℤ) : K) * v.coeff (γ - β) k))
    (γ₀ δ : ℤ) (hδ : δ ≠ 0) (γs : ℕ → ℤ) (hc₁ : ∀ s, c₁ (γs s) = 0) (hc₂ : ∀ s, c₂ (γs s) = 0)
    (h1 : ∀ s : ℕ, γs s - α = γ₀ + ((s + 1 : ℕ) : ℤ) * δ)
    (h2 : ∀ s : ℕ, γs s - β = γ₀ + (s : ℤ) * δ)
    (hB : ∀ s : ℕ, ((k : ℤ) + 2) * β - γs s ≠ 0) : v.coeff γ₀ k = 0 := by
  refine coeff_linear_fst_eq_zero_of_step v γ₀ δ hδ k fun s hs hnext ↦ ?_
  have hstep := hv (γs s)
  rw [hc₁ s, hc₂ s, mul_zero, add_zero, h1 s, h2 s, hnext, mul_zero, zero_add] at hstep
  exact hs ((mul_eq_zero.mp ((mul_eq_zero.mp hstep.symm).resolve_left hx)).resolve_left
    (Int.cast_ne_zero.mpr (hB s)))

private lemma coeff_sum_smul_basisElem_nat {R : Type*} [CommRing R]
    (Kset : Finset ℕ) (c : ℕ → R) (α μ : ℤ) (r : ℕ) :
    (∑ k ∈ Kset, c k • (basisElem α k : BlockTypeLie R)).coeff μ r =
      if μ = α ∧ r ∈ Kset then c r else 0 := by
  classical
  rw [coeff_sum]
  split_ifs with h
  · rcases h with ⟨rfl, hr⟩
    rw [Finset.sum_eq_single r]
    · simp
    · intro k _ hk; rw [coeff_smul, coeff_basisElem]; simp [hk]
    · intro hnot; exact False.elim (hnot hr)
  · exact Finset.sum_eq_zero fun k hk ↦
      coeff_smul_basisElem_of_ne (c k) fun hc ↦ h ⟨hc.1.symm, hc.2 ▸ hk⟩

private lemma sum_lieDerivation_apply {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {ι : Type*} (s : Finset ι) (f : ι → LieDerivation R L L) (x : L) :
    (∑ k ∈ s, f k) x = ∑ k ∈ s, f k x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end Helpers

section Lemma31

/-- If a local derivation `Δ` on `BlockTypeLie K` satisfies `Δ (basisElem 0 0) = 0`,
then for every `i : ℕ`, `(Δ (basisElem 0 i)).coeff μ k = 0` whenever `μ ≠ 0 ∨ k ≠ i`. -/
theorem coeff_basisElem_zero_left_eq_zero_of_zero_zero {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ) (h00 : Δ (basisElem 0 0) = 0)
    {i : ℕ} {μ : ℤ} {k : ℕ} (h : μ ≠ 0 ∨ k ≠ i) :
    (Δ (basisElem 0 i)).coeff μ k = 0 := by
  by_cases hi0 : i = 0
  · subst hi0; simp [h00]
  have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero hi0
  by_cases hμ0 : μ = 0
  · subst hμ0; have hki : k ≠ i := h.resolve_left (not_not.mpr rfl)
    obtain ⟨v, d, hv⟩ := local_coeff_basisElem_zero_left_add_smul hΔ h00 i (1 : K)
    have h0k := hv 0 k
    simp only [Int.cast_zero, mul_zero, neg_zero, zero_mul, ite_self, zero_add,
      true_and, hki.symm, ↓reduceIte] at h0k
    exact h0k
  · have hμK : -(μ : K) ≠ 0 := neg_ne_zero.mpr (Int.cast_ne_zero.mpr hμ0)
    have hlamK : (-((((i : ℤ) + 1) * μ : ℤ) : K)) ≠ 0 :=
      neg_ne_zero.mpr (Int.cast_ne_zero.mpr (mul_ne_zero (by omega) hμ0))
    let j : ℕ := k % i; let s₀ : ℕ := k / i
    have hj_lt : j < i := Nat.mod_lt k hi_pos
    have hk_eq : j + s₀ * i = k := by rw [mul_comm s₀ i]; exact Nat.mod_add_div k i
    let a : ℕ → K := fun s ↦ (Δ (basisElem 0 i)).coeff μ (j + s * i)
    by_contra hne
    have hne_s₀ : a s₀ ≠ 0 := by simpa [a, hk_eq] using hne
    obtain ⟨N, hN⟩ := exists_coeff_eq_zero_of_snd_gt (Δ (basisElem 0 i))
    have hbound : ∀ s, N < s → ¬ (a s ≠ 0) := fun s hs h0 ↦ h0 (hN μ (j + s * i) (by nlinarith))
    obtain ⟨p, q, hpq, hap, haq, hlt_p, hgt_q⟩ := exists_min_max_nat N hbound ⟨s₀, hne_s₀⟩
    refine hap (nat_rec_elim_eq_zero a (-((((i : ℤ) + 1) * μ : ℤ) : K)) (-(μ : K))
      hlamK hμK hpq fun x hx ↦ ?_)
    obtain ⟨v, _, hv⟩ := local_coeff_basisElem_zero_left_add_smul hΔ h00 i x
    let b : ℕ → K := fun s ↦ v.coeff μ (j + s * i)
    have hbrec : ∀ s : ℕ, a s =
        (if 1 ≤ s then (-((((i : ℤ) + 1) * μ : ℤ) : K)) * b (s - 1) else 0) +
          (-(μ : K)) * x * b s := fun s ↦ by
      have hvs := hv μ (j + s * i)
      simp only [show ¬ (0 = μ ∧ i = j + s * i) from fun hc ↦ hμ0 hc.1.symm, ↓reduceIte,
        mul_zero, add_zero] at hvs
      rw [show a s = (Δ (basisElem 0 i)).coeff μ (j + s * i) from rfl, hvs]
      congr 1
      · by_cases hs1 : 1 ≤ s
        · have hsub : j + s * i - i = j + (s - 1) * i := by
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0) with ⟨m, rfl⟩
            rw [Nat.add_one_mul, ← add_assoc, Nat.add_sub_cancel, Nat.succ_sub_one]
          simp only [hs1, ↓reduceIte, show i ≤ j + s * i by nlinarith, hsub, b]
        · have hs0 : s = 0 := by omega
          subst hs0; simp [hj_lt]
      · ring
    obtain ⟨M, hM⟩ := exists_coeff_eq_zero_of_snd_gt v
    exact ⟨b, hbrec,
      nat_rec_vanish_below a b _ _ x hx hμK p hbrec (fun s hs ↦ by_contra (hlt_p s hs)),
      nat_rec_vanish_above a b _ _ x hlamK q M hbrec (fun s hs ↦ by_contra (hgt_q s hs))
        (fun s hs ↦ hM μ (j + s * i) (by nlinarith))⟩

/-- If a local derivation `Δ` on `BlockTypeLie K` satisfies `Δ (basisElem 0 0) = 0`,
then for every `i : ℕ`, `Δ (basisElem 0 i)` is a scalar multiple of `basisElem 0 i`. -/
theorem basisElem_zero_left_eq_coeff_smul_of_zero_zero {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ) (h00 : Δ (basisElem 0 0) = 0) (i : ℕ) :
    Δ (basisElem 0 i) = (Δ (basisElem 0 i)).coeff 0 i • basisElem 0 i := by
  apply ext_coeff; intro μ k; rw [coeff_smul, coeff_basisElem]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; simp
  · have hne : μ ≠ 0 ∨ k ≠ i := by
      by_contra hnot; push Not at hnot; exact h ⟨hnot.1.symm, hnot.2.symm⟩
    rw [coeff_basisElem_zero_left_eq_zero_of_zero_zero hΔ h00 hne, mul_zero]

/-- **Vertical axis normalization**: for any local derivation `Δ` on
`BlockTypeLie K`, there exists a global Lie derivation `D` such that `Δ - D` vanishes
on every `basisElem 0 i` (`i : ℕ`). -/
theorem exists_der_sub_basisElem_zero_left {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ) :
    ∃ D : LieDerivation K (BlockTypeLie K) (BlockTypeLie K),
      ∀ i : ℕ, (Δ - (D : BlockTypeLie K →ₗ[K] BlockTypeLie K)) (basisElem 0 i) = 0 := by
  obtain ⟨D₀, hD₀⟩ := LieDerivation.isLocalDerivation_iff.mp hΔ (basisElem 0 0)
  let Δ₁ : BlockTypeLie K →ₗ[K] BlockTypeLie K := Δ - (D₀ : BlockTypeLie K →ₗ[K] BlockTypeLie K)
  have hΔ₁ : LieDerivation.IsLocalDerivation Δ₁ := hΔ.sub_derivation D₀
  have h1_00 : Δ₁ (basisElem 0 0) = 0 := by simp [Δ₁, hD₀]
  let c : ℕ → K := fun i ↦ (Δ₁ (basisElem 0 i)).coeff 0 i
  have hΔ₁_diag : ∀ i : ℕ, Δ₁ (basisElem 0 i) = c i • basisElem 0 i :=
    fun i ↦ basisElem_zero_left_eq_coeff_smul_of_zero_zero hΔ₁ h1_00 i
  let D : LieDerivation K (BlockTypeLie K) (BlockTypeLie K) := D₀ + c 1 • outerDerD0 K
  let Δ₂ : BlockTypeLie K →ₗ[K] BlockTypeLie K := Δ - (D : BlockTypeLie K →ₗ[K] BlockTypeLie K)
  have hΔ₂ : LieDerivation.IsLocalDerivation Δ₂ := hΔ.sub_derivation D
  have hΔ₂_eq : ∀ u : BlockTypeLie K, Δ₂ u = Δ₁ u - c 1 • outerDerD0 K u := fun u ↦ by
    change Δ u - (D₀ u + c 1 • outerDerD0 K u) = (Δ u - D₀ u) - c 1 • outerDerD0 K u; abel
  refine ⟨D, fun i ↦ ?_⟩
  rcases Nat.lt_trichotomy i 1 with hi0 | rfl | hi2
  · have hi : i = 0 := by omega
    subst hi
    rw [hΔ₂_eq, h1_00, outerDerD0_basisElem, Nat.cast_zero, zero_smul, smul_zero, sub_zero]
  · rw [hΔ₂_eq, hΔ₁_diag 1, outerDerD0_basisElem, Nat.cast_one, one_smul, sub_self]
  · let w : BlockTypeLie K := basisElem 0 i + basisElem 0 1
    have hΔ₂w : Δ₂ w = (c i - (i : K) * c 1) • basisElem 0 i := by
      dsimp only [w]
      rw [map_add, hΔ₂_eq, hΔ₂_eq, hΔ₁_diag i, hΔ₁_diag 1, outerDerD0_basisElem,
        outerDerD0_basisElem, Nat.cast_one, one_smul, sub_self, add_zero, smul_smul, mul_comm,
        ← sub_smul]
    obtain ⟨z, d', hz⟩ := exists_ad_add_smul_outerDerD0 hΔ₂ w
    have hcoeff01 := congrArg (fun x : BlockTypeLie K ↦ x.coeff 0 1) hz
    have hlhs01 : (Δ₂ w).coeff 0 1 = 0 := by
      rw [hΔ₂w, coeff_smul, coeff_basisElem]; simp [show i ≠ 1 by omega]
    have hrhs01 : (⁅z, w⁆ + d' • outerDerD0 K w).coeff 0 1 = d' := by
      dsimp only [w]
      simp only [lie_add, map_add, coeff_add, coeff_smul, outerDerD0_basisElem,
        coeff_lie_basisElem_zero_left, coeff_basisElem, show ¬ i ≤ 1 by omega, ↓reduceIte,
        Int.cast_zero, mul_zero, neg_zero, zero_mul, zero_add, Nat.cast_one]
      simp [show i ≠ 1 by omega]
    have hd' : d' = 0 := by rw [← hlhs01, hcoeff01, hrhs01]
    have hcoeff0i := congrArg (fun x : BlockTypeLie K ↦ x.coeff 0 i) hz
    have hlhs0i : (Δ₂ w).coeff 0 i = c i - (i : K) * c 1 := by
      rw [hΔ₂w, coeff_smul, coeff_basisElem_self, mul_one]
    have hrhs0i : (⁅z, w⁆ + d' • outerDerD0 K w).coeff 0 i = 0 := by
      dsimp only [w]
      rw [hd', zero_smul, add_zero, lie_add, coeff_add, coeff_lie_basisElem_zero_left,
        coeff_lie_basisElem_zero_left]; simp
    have hci : c i - (i : K) * c 1 = 0 := by rw [← hlhs0i, hcoeff0i, hrhs0i]
    rw [hΔ₂_eq, hΔ₁_diag i, outerDerD0_basisElem, smul_smul, mul_comm (c 1), ← sub_smul, hci,
      zero_smul]

end Lemma31

section Lemma32

private lemma exists_of_coeff_basisElem_zero_right_ne_zero_pos_aux {K : Type*} [Field K]
    [CharZero K] {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ) (h00 : Δ (basisElem 0 0) = 0)
    {α μ : ℤ} (j s₀ : ℤ) (hα : 1 ≤ α) (hj0 : 0 ≤ j) (hj_lt : j < α) (hμ_eq : j + s₀ * α = μ)
    {k : ℕ} (h : (Δ (basisElem α 0)).coeff μ k ≠ 0) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ k + 1 ∧ μ = (s : ℤ) * α := by
  let v_α : BlockTypeLie K := Δ (basisElem α 0)
  let c : ℤ → K := fun s ↦ v_α.coeff (j + s * α) k
  have hc_s₀ : c s₀ ≠ 0 := by simpa [c, v_α, hμ_eq] using h
  obtain ⟨N, hN⟩ := exists_coeff_eq_zero_of_fst_abs_gt v_α
  have hbound : ∀ s : ℤ, ((N + α.toNat : ℕ) : ℤ) < |s| → ¬ (c s ≠ 0) := fun s hs h0 ↦ by
    apply h0 (hN (j + s * α) k ?_)
    have h_abs_s : |s| ≤ |s * α| := by
      rw [abs_mul, abs_of_pos (by omega : 0 < α)]; exact le_mul_of_one_le_right (abs_nonneg s) hα
    have h_tri : |s * α| - |j| ≤ |j + s * α| := by
      simpa [sub_neg_eq_add, add_comm] using abs_sub_abs_le_abs_sub (s * α) (-j)
    have hj_abs : |j| < α := by rw [abs_of_nonneg hj0]; exact hj_lt
    omega
  obtain ⟨l, m, hlm, hcl, hcm, hlt_l, hgt_m⟩ :=
    exists_min_max_int (N + α.toNat) hbound ⟨s₀, hc_s₀⟩
  have hj0_eq : j = 0 := by
    by_contra hj_ne; have hj1 : 1 ≤ j := by omega
    let lam : ℤ → K := fun s ↦ ((((k : ℤ) + 2 - s) * α - j : ℤ) : K)
    let mu' : ℤ → K := fun s ↦ (-((j + s * α : ℤ) : K))
    have hlam_ne : ∀ s : ℤ, lam s ≠ 0 := fun s ↦ Int.cast_ne_zero.mpr (by
      rw [show ((k : ℤ) + 2 - s) * α - j = -(j + (s - (k : ℤ) - 2) * α) by ring, neg_ne_zero]
      exact int_mul_add_ne_zero hj1 hj_lt _)
    have hmu_ne : ∀ s : ℤ, mu' s ≠ 0 := fun s ↦
      neg_ne_zero.mpr (Int.cast_ne_zero.mpr (int_mul_add_ne_zero hj1 hj_lt s))
    have helim := int_rec_elim_eq_zero c lam mu' hlm (fun s _ _ ↦ hlam_ne s)
      (fun s _ _ ↦ hmu_ne s) fun x hx ↦ by
      obtain ⟨b, B, hbrec, hbB⟩ :=
        local_coeff_basisElem_zero_right_shifted_rec hΔ h00 hα hj0 hj_lt k x
      exact ⟨b, hbrec,
        Or.inr (int_rec_vanish_below c b lam mu' x hx l B hbrec (fun s hs ↦ by_contra (hlt_l s hs))
          (fun s _ ↦ hmu_ne s) hbB (l - 1) (by omega)),
        Or.inr (int_rec_vanish_above c b lam mu' x m B hbrec (fun s hs ↦ by_contra (hgt_m s hs))
          (fun s _ ↦ hlam_ne s) hbB m (le_refl m))⟩
    exact hcl (helim l (le_refl l) hlm)
  let lam0 : ℤ → K := fun s ↦ ((((k : ℤ) + 2 - s) * α : ℤ) : K)
  let mu0 : ℤ → K := fun s ↦ (-((s * α : ℤ) : K))
  have hrec0 : ∀ x : K, ∃ b : ℤ → K, ∃ B : ℤ,
      (∀ s : ℤ, c s = lam0 s * b (s - 1) + mu0 s * x * b s) ∧ (∀ s : ℤ, B < |s| → b s = 0) :=
    fun x ↦ by
      obtain ⟨b, B, hbrec, hbB⟩ :=
        local_coeff_basisElem_zero_right_shifted_rec hΔ h00 hα hj0 hj_lt k x
      refine ⟨b, B, fun s ↦ ?_, hbB⟩
      have hs := hbrec s; dsimp only [c, v_α, lam0, mu0]
      rw [hj0_eq, zero_add] at hs ⊢; simpa using hs
  have hl_pos : 1 ≤ l := by
    by_contra hl_le; have hl0 : l ≤ 0 := by omega
    have helim := int_rec_elim_eq_zero c lam0 mu0 hl0
      (fun s _ hs0 ↦ Int.cast_ne_zero.mpr (mul_ne_zero (by omega) (by omega)))
      (fun s _ hs0 ↦ neg_ne_zero.mpr (Int.cast_ne_zero.mpr (mul_ne_zero (by omega) (by omega))))
      fun x hx ↦ by
        obtain ⟨b, B, hbrec, hbB⟩ := hrec0 x
        exact ⟨b, hbrec, Or.inr (int_rec_vanish_below c b lam0 mu0 x hx l B hbrec
          (fun s hs ↦ by_contra (hlt_l s hs))
          (fun s hs ↦ neg_ne_zero.mpr (Int.cast_ne_zero.mpr (mul_ne_zero (by omega) (by omega))))
          hbB (l - 1) (by omega)), Or.inl (by simp [mu0])⟩
    exact hcl (helim l (le_refl l) hl0)
  have hm_le : m ≤ (k : ℤ) + 1 := by
    by_contra hm_gt; have hm_ge : (k : ℤ) + 2 ≤ m := by omega
    have helim := int_rec_elim_eq_zero c lam0 mu0 hm_ge
      (fun s hs1 _ ↦ Int.cast_ne_zero.mpr (mul_ne_zero (by omega) (by omega)))
      (fun s hs1 _ ↦ neg_ne_zero.mpr (Int.cast_ne_zero.mpr (mul_ne_zero (by omega) (by omega))))
      fun x _ ↦ by
        obtain ⟨b, B, hbrec, hbB⟩ := hrec0 x
        exact ⟨b, hbrec, Or.inl (by simp [lam0]), Or.inr (int_rec_vanish_above c b lam0 mu0 x m B
          hbrec (fun s hs ↦ by_contra (hgt_m s hs))
          (fun s hs ↦ Int.cast_ne_zero.mpr (mul_ne_zero (by omega) (by omega))) hbB m (le_refl m))⟩
    exact hcm (helim m hm_ge (le_refl m))
  have hs₀_ge : l ≤ s₀ := by by_contra hlt; exact hlt_l s₀ (by omega) hc_s₀
  have hs₀_le : s₀ ≤ m := by by_contra hlt; exact hgt_m s₀ (by omega) hc_s₀
  refine ⟨s₀.toNat, by omega, by omega, ?_⟩
  rw [show (s₀.toNat : ℤ) = s₀ from Int.toNat_of_nonneg (by omega), ← hμ_eq, hj0_eq, zero_add]

/-- Coordinate support restriction for `Δ (basisElem α 0)`: if `Δ` is a local derivation of
`BlockTypeLie K` satisfying `Δ (basisElem 0 0) = 0` and
`(Δ (basisElem α 0)).coeff μ k ≠ 0`, then `μ = (s : ℤ) * α` for some `1 ≤ s ≤ k + 1`. -/
theorem exists_of_coeff_basisElem_zero_right_ne_zero {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ) (h00 : Δ (basisElem 0 0) = 0)
    {α μ : ℤ} {k : ℕ} (h : (Δ (basisElem α 0)).coeff μ k ≠ 0) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ k + 1 ∧ μ = (s : ℤ) * α := by
  rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
  · let Δ' := (reflectionAut K).toLinearEquiv.conj Δ
    have hΔ' : LieDerivation.IsLocalDerivation Δ' := isLocalDerivation_conj_reflectionAut K hΔ
    have h00' : Δ' (basisElem 0 0) = 0 := by
      dsimp only [Δ']; rw [conj_reflectionAut_basisElem, neg_zero, h00, map_zero, neg_zero]
    have hcoeff' : (Δ' (basisElem (-α) 0)).coeff (-μ) k ≠ 0 := by
      dsimp only [Δ']; rw [coeff_conj_reflectionAut_basisElem, neg_neg, neg_neg]; exact h
    obtain ⟨s, hs1, hsk, hμ⟩ :=
      exists_of_coeff_basisElem_zero_right_ne_zero_pos_aux hΔ' h00' ((-μ) % (-α)) ((-μ) / (-α))
        (by omega) (Int.emod_nonneg (-μ) (by omega)) (Int.emod_lt_of_pos (-μ) (by omega))
        (by have hdiv := Int.mul_ediv_add_emod (-μ) (-α)
            rw [mul_comm (-α), add_comm] at hdiv; exact hdiv) hcoeff'
    refine ⟨s, hs1, hsk, ?_⟩
    calc μ = -(-μ) := (neg_neg μ).symm
      _ = -((s : ℤ) * (-α)) := by rw [hμ]
      _ = (s : ℤ) * α := by ring
  · exfalso; rw [h00, coeff_zero] at h; exact h rfl
  · exact exists_of_coeff_basisElem_zero_right_ne_zero_pos_aux hΔ h00 (μ % α) (μ / α)
      (by omega) (Int.emod_nonneg μ (by omega)) (Int.emod_lt_of_pos μ hα_pos)
      (by have hdiv := Int.mul_ediv_add_emod μ α; rw [mul_comm α, add_comm] at hdiv; exact hdiv) h

/-- Contrapositive coordinate form of `exists_of_coeff_basisElem_zero_right_ne_zero`:
if `Δ (basisElem 0 0) = 0` and `μ` is not of the form `(s : ℤ) * α` for `1 ≤ s ≤ k + 1`, then
`(Δ (basisElem α 0)).coeff μ k = 0`. -/
theorem coeff_basisElem_zero_right_eq_zero {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ) (h00 : Δ (basisElem 0 0) = 0)
    {α μ : ℤ} {k : ℕ} (hμ : ∀ s : ℕ, 1 ≤ s → s ≤ k + 1 → μ ≠ (s : ℤ) * α) :
    (Δ (basisElem α 0)).coeff μ k = 0 := by
  by_contra hne
  obtain ⟨s, hs1, hsk, rfl⟩ := exists_of_coeff_basisElem_zero_right_ne_zero hΔ h00 hne
  exact hμ s hs1 hsk rfl

/-- Finite-sum horizontal support restriction: if `Δ` is a local derivation on
`BlockTypeLie K` satisfying `Δ (basisElem 0 0) = 0`, then for every `α : ℤ` there exist
`Kset : Finset ℕ` and `c : ℤ → ℕ → K` such that `Δ (basisElem α 0)` is the double finite sum of
`c (s * α) k • basisElem (s * α) k` over `k ∈ Kset` and `s ∈ Finset.Icc 1 (k + 1)`. -/
theorem exists_finset_basisElem_zero_right {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ) (h00 : Δ (basisElem 0 0) = 0) (α : ℤ) :
    ∃ (Kset : Finset ℕ) (c : ℤ → ℕ → K),
      Δ (basisElem α 0) =
        ∑ k ∈ Kset, ∑ s ∈ Finset.Icc 1 (k + 1),
          c ((s : ℤ) * α) k • basisElem ((s : ℤ) * α) k := by
  classical
  let Kset : Finset ℕ := (Δ (basisElem α 0)).support.image Prod.snd
  let c : ℤ → ℕ → K := fun μ k ↦ (Δ (basisElem α 0)).coeff μ k
  refine ⟨Kset, c, ?_⟩
  apply ext_coeff; intro μ r
  by_cases hα0 : α = 0
  · subst hα0; simp [Kset, h00, support_zero]
  rw [coeff_sum]
  by_cases hr : r ∈ Kset
  · rw [Finset.sum_eq_single r]
    · rw [coeff_sum]
      by_cases hhit : ∃ s : ℕ, 1 ≤ s ∧ s ≤ r + 1 ∧ μ = (s : ℤ) * α
      · obtain ⟨s, hs1, hsr, rfl⟩ := hhit
        rw [Finset.sum_eq_single s]
        · simp [c]
        · intro s' _ hs'
          exact coeff_smul_basisElem_of_ne _ fun hc ↦
            hs' (Int.ofNat.inj (mul_right_cancel₀ hα0 hc.1))
        · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨hs1, hsr⟩))
      · rw [coeff_basisElem_zero_right_eq_zero hΔ h00 (fun s hs1 hsr heq ↦
          hhit ⟨s, hs1, hsr, heq⟩)]
        symm
        exact Finset.sum_eq_zero fun s hs ↦
          coeff_smul_basisElem_of_ne _ fun hc ↦
            hhit ⟨s, (Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2, hc.1.symm⟩
    · intro k _ hkr; rw [coeff_sum]
      exact Finset.sum_eq_zero fun s _ ↦ coeff_smul_basisElem_of_ne _ fun hc ↦ hkr hc.2
    · intro hnot; exact False.elim (hnot hr)
  · have hzero : (Δ (basisElem α 0)).coeff μ r = 0 := by
      by_contra hne
      exact hr (Finset.mem_image.mpr ⟨(μ, r), (mem_support_iff _ μ r).mpr hne, rfl⟩)
    rw [hzero]; symm
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [coeff_sum]
      exact Finset.sum_eq_zero fun s _ ↦ coeff_smul_basisElem_of_ne _ fun hc ↦ hr (hc.2 ▸ hk)

end Lemma32

section Lemma33

private lemma coeff_basisElem_zero_right_eq_zero_of_lt_or_gt {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ) (h00 : Δ (basisElem 0 0) = 0)
    {α γ : ℤ} (hα : 1 ≤ α) {k : ℕ} (hγ : γ < α ∨ ((k : ℤ) + 1) * α < γ) :
    (Δ (basisElem α 0)).coeff γ k = 0 := by
  by_contra hne
  obtain ⟨l, hl1, hlk, rfl⟩ := exists_of_coeff_basisElem_zero_right_ne_zero hΔ h00 hne
  have hl1' : (1 : ℤ) ≤ l := by omega
  have hlk' : (l : ℤ) ≤ (k : ℤ) + 1 := by omega
  rcases hγ with hlt | hgt <;> nlinarith

private lemma lem3_claims12 {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ) (h00 : Δ (basisElem 0 0) = 0)
    {α β : ℤ} (hα : 1 ≤ α) {k : ℕ} (hβ : ((k : ℤ) + 2) * α < β) {x : K} (hx : x ≠ 0) :
    ∃ v : BlockTypeLie K,
      (∀ γ : ℤ, (Δ (basisElem α 0)).coeff γ k + x * (Δ (basisElem β 0)).coeff γ k =
        ((((k : ℤ) + 2) * α - γ : ℤ) : K) * v.coeff (γ - α) k +
          x * (((((k : ℤ) + 2) * β - γ : ℤ) : K) * v.coeff (γ - β) k)) ∧
      (∀ γ : ℤ, γ < 0 → v.coeff γ k = 0) ∧
      (∀ γ : ℤ, v.coeff γ k ≠ 0 → ∃ r m : ℕ, r + m ≤ k + 1 ∧ γ = (r : ℤ) * β + (m : ℤ) * α) := by
  have hβ1 : 1 ≤ β := by nlinarith
  have hα_lt_β : α < β := by nlinarith
  obtain ⟨v, hv⟩ := local_coeff_basisElem_zero_right_pair hΔ α β x
  have hv' : ∀ γ : ℤ, (Δ (basisElem α 0)).coeff γ k + x * (Δ (basisElem β 0)).coeff γ k =
      ((((k : ℤ) + 2) * α - γ : ℤ) : K) * v.coeff (γ - α) k +
        x * (((((k : ℤ) + 2) * β - γ : ℤ) : K) * v.coeff (γ - β) k) := fun γ ↦ hv γ k
  have hc1 : ∀ γ : ℤ, γ < 0 → v.coeff γ k = 0 := fun γ hγ ↦ by
    refine coeff_pair_vanish_left v k _ _ α β hv' γ (α - β) (by omega)
      (fun t ↦ γ + ((t : ℤ) + 1) * α - (t : ℤ) * β)
      (fun t ↦ coeff_basisElem_zero_right_eq_zero_of_lt_or_gt hΔ h00 hα (Or.inl (by
        have ht : (0 : ℤ) ≤ t := Int.natCast_nonneg t; nlinarith)))
      (fun t ↦ coeff_basisElem_zero_right_eq_zero_of_lt_or_gt hΔ h00 hβ1 (Or.inl (by
        have ht : (0 : ℤ) ≤ t := Int.natCast_nonneg t; nlinarith)))
      (fun t ↦ by ring) (fun t ↦ by push_cast; ring) (fun t ↦ by
        have ht : (0 : ℤ) ≤ t := Int.natCast_nonneg t; nlinarith)
  have hc2 : ∀ γ : ℤ, v.coeff γ k ≠ 0 →
      ∃ r m : ℕ, r + m ≤ k + 1 ∧ γ = (r : ℤ) * β + (m : ℤ) * α := by
    intro γ hγ; by_contra hno
    have hγ_nn : 0 ≤ γ := by by_contra hlt; exact hγ (hc1 γ (by omega))
    refine hγ (coeff_pair_vanish_right v k _ _ α β hx hv' γ (β - α) (by omega)
      (fun t ↦ γ + ((t : ℤ) + 1) * β - (t : ℤ) * α)
      (fun t ↦ coeff_basisElem_zero_right_eq_zero_of_lt_or_gt hΔ h00 hα (Or.inr (by
        have ht : (0 : ℤ) ≤ t := Int.natCast_nonneg t; nlinarith)))
      (fun t ↦ by
        by_contra hne'
        obtain ⟨l, _, hlk, hle⟩ := exists_of_coeff_basisElem_zero_right_ne_zero hΔ h00 hne'
        by_cases hlt : t + 1 ≤ l
        · refine hno ⟨l - t - 1, t, by omega, ?_⟩
          rw [show ((l - t - 1 : ℕ) : ℤ) = (l : ℤ) - (t : ℤ) - 1 by omega]; linarith
        · have hlt' : (l : ℤ) ≤ (t : ℤ) := by omega
          have hlk' : (l : ℤ) ≤ (k : ℤ) + 1 := by omega
          have ht : (0 : ℤ) ≤ t := Int.natCast_nonneg t; nlinarith)
      (fun t ↦ by push_cast; ring) (fun t ↦ by ring) (fun t heq0 ↦ by
        by_cases htk : t ≤ k + 1
        · refine hno ⟨k + 1 - t, t, by omega, ?_⟩
          rw [show ((k + 1 - t : ℕ) : ℤ) = (k : ℤ) + 1 - (t : ℤ) by omega]; linarith
        · have h1 : β - α ≤ ((t : ℤ) - ((k : ℤ) + 1)) * (β - α) :=
            le_mul_of_one_le_left (by omega) (by omega)
          nlinarith))
  exact ⟨v, hv', hc1, hc2⟩

private lemma coeff_basisElem_zero_right_eq_zero_of_ne_pos {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ) (h00 : Δ (basisElem 0 0) = 0)
    {α μ : ℤ} (hα : 1 ≤ α) {k : ℕ} (hμα : μ ≠ α) :
    (Δ (basisElem α 0)).coeff μ k = 0 := by
  by_contra hne
  obtain ⟨s₀, hs₀1, hs₀k, rfl⟩ := exists_of_coeff_basisElem_zero_right_ne_zero hΔ h00 hne
  have hs₀2 : 2 ≤ s₀ := by
    by_contra hlt; have hs1 : s₀ = 1 := by omega
    rw [hs1] at hμα; simp at hμα
  let β : ℤ := ((k : ℤ) + 2) * α + 1
  have hβ_gt : ((k : ℤ) + 2) * α < β := by omega
  have hβ1 : 1 ≤ β := by nlinarith
  let c : ℤ → K := fun γ ↦ (Δ (basisElem α 0)).coeff γ k
  let d' : ℤ → K := fun γ ↦ (Δ (basisElem β 0)).coeff γ k
  let A : K := (((((k : ℤ) + 2 - s₀) : ℤ) * α : ℤ) : K)
  let B : K := (((((k : ℤ) + 2 - s₀) : ℤ) * β : ℤ) : K)
  let lam : ℕ → K := fun r ↦ (((((k : ℤ) + 2 - s₀ + r) * α - (r : ℤ) * β : ℤ) : K))
  let mu : ℕ → K := fun r ↦ (((((k : ℤ) + 2 - r) * β - ((s₀ : ℤ) - r) * α : ℤ) : K))
  have hB_ne : B ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
  have hlam_ne : ∀ r : ℕ, 1 ≤ r → r ≤ s₀ - 1 → lam r ≠ 0 := fun r hr1 hrs ↦
    Int.cast_ne_zero.mpr (by
      have h1 : β ≤ (r : ℤ) * β := le_mul_of_one_le_left (by omega) (by omega)
      have h2 : ((k : ℤ) + 2 - s₀ + r) * α ≤ ((k : ℤ) + 1) * α :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      nlinarith)
  have hmu_ne : ∀ r : ℕ, 1 ≤ r → r ≤ s₀ - 1 → mu r ≠ 0 := fun r hr1 hrs ↦
    Int.cast_ne_zero.mpr (by
      have h1 : 2 * β ≤ ((k : ℤ) + 2 - r) * β := mul_le_mul_of_nonneg_right (by omega) (by omega)
      have h2 : ((s₀ : ℤ) - r) * α ≤ (k : ℤ) * α := mul_le_mul_of_nonneg_right (by omega) (by omega)
      nlinarith)
  let P : K := ∏ r ∈ Finset.Icc 1 (s₀ - 1), -(mu r / lam r)
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r hr ↦ by
    rw [Finset.mem_Icc] at hr
    exact neg_ne_zero.mpr (div_ne_zero (hmu_ne r hr.1 hr.2) (hlam_ne r hr.1 hr.2))
  have hconst_eq : ∀ x : K, x ≠ 0 →
      A * d' ((s₀ : ℤ) * β) = B * P * x ^ (s₀ - 1) * c ((s₀ : ℤ) * α) := fun x hx ↦ by
    obtain ⟨v, hv', hc1, hc2⟩ := lem3_claims12 hΔ h00 hα hβ_gt hx
    have h_sα_sub_β : v.coeff ((s₀ : ℤ) * α - β) k = 0 := hc1 _ (by nlinarith)
    have h_sβ_sub_α : v.coeff ((s₀ : ℤ) * β - α) k = 0 := by
      by_contra hne'; obtain ⟨r, m, hrm, heq⟩ := hc2 _ hne'
      have hrm' : (r : ℤ) + (m : ℤ) ≤ (k : ℤ) + 1 := by omega
      have hr_nn : (0 : ℤ) ≤ r := Int.natCast_nonneg r
      have hm_nn : (0 : ℤ) ≤ m := Int.natCast_nonneg m
      rcases le_or_gt (s₀ : ℤ) r with hrs | hrs
      · nlinarith
      · have h1 : β ≤ ((s₀ : ℤ) - r) * β := le_mul_of_one_le_left (by omega) (by omega)
        have h2 : ((m : ℤ) + 1) * α ≤ ((k : ℤ) + 2) * α :=
          mul_le_mul_of_nonneg_right (by omega) (by omega)
        nlinarith
    have hc_eq : c ((s₀ : ℤ) * α) = A * v.coeff (((s₀ - 1 : ℕ) : ℤ) * α) k := by
      have hd0 : d' ((s₀ : ℤ) * α) = 0 :=
        coeff_basisElem_zero_right_eq_zero_of_lt_or_gt hΔ h00 hβ1 (Or.inl (by nlinarith))
      have h0 := hv' ((s₀ : ℤ) * α); dsimp only [c, d'] at hd0 ⊢
      rw [hd0, mul_zero, add_zero, h_sα_sub_β, mul_zero, mul_zero, add_zero] at h0
      rw [show (s₀ : ℤ) * α - α = ((s₀ - 1 : ℕ) : ℤ) * α by
        rw [show ((s₀ - 1 : ℕ) : ℤ) = (s₀ : ℤ) - 1 by omega]; ring,
        show ((k : ℤ) + 2) * α - (s₀ : ℤ) * α = ((k : ℤ) + 2 - s₀) * α by ring] at h0; exact h0
    have hd_eq : d' ((s₀ : ℤ) * β) = B * v.coeff (((s₀ - 1 : ℕ) : ℤ) * β) k := by
      have hc0 : c ((s₀ : ℤ) * β) = 0 := by
        have hlt : ((k : ℤ) + 1) * α < (s₀ : ℤ) * β := by
          have hs0' : (2 : ℤ) ≤ s₀ := by omega
          nlinarith
        exact coeff_basisElem_zero_right_eq_zero_of_lt_or_gt hΔ h00 hα (Or.inr hlt)
      have hs := hv' ((s₀ : ℤ) * β); dsimp only [c, d'] at hc0 ⊢
      rw [hc0, zero_add, h_sβ_sub_α, mul_zero, zero_add] at hs
      rw [show (s₀ : ℤ) * β - β = ((s₀ - 1 : ℕ) : ℤ) * β by
        rw [show ((s₀ - 1 : ℕ) : ℤ) = (s₀ : ℤ) - 1 by omega]; ring,
        show ((k : ℤ) + 2) * β - (s₀ : ℤ) * β = ((k : ℤ) + 2 - s₀) * β by ring] at hs
      exact mul_left_cancel₀ hx hs
    let w : ℕ → K := fun r ↦ v.coeff ((r : ℤ) * β + ((s₀ - 1 - r : ℕ) : ℤ) * α) k
    have hw_step : ∀ r : ℕ, 1 ≤ r → r ≤ s₀ - 1 → w r = (-(mu r / lam r)) * x * w (r - 1) := by
      intro r hr1 hrs; let γr : ℤ := (r : ℤ) * β + ((s₀ - r : ℕ) : ℤ) * α
      have hr1' : (1 : ℤ) ≤ r := by omega
      have hsr_nn : (0 : ℤ) ≤ ((s₀ - r : ℕ) : ℤ) := Int.natCast_nonneg _
      have hc0 : c γr = 0 := coeff_basisElem_zero_right_eq_zero_of_lt_or_gt hΔ h00 hα
        (Or.inr (by dsimp only [γr]; nlinarith))
      have hd0 : d' γr = 0 := by
        by_contra hne'
        obtain ⟨l, _, hlk, hle⟩ := exists_of_coeff_basisElem_zero_right_ne_zero hΔ h00 hne'
        have hsr_pos : (0 : ℤ) < ((s₀ - r : ℕ) : ℤ) := by omega
        have hsr_le : ((s₀ - r : ℕ) : ℤ) ≤ k := by omega
        have hlk' : (l : ℤ) ≤ (k : ℤ) + 1 := by omega
        dsimp only [γr] at hle
        rcases le_or_gt (l : ℤ) r with hlr | hlr
        · nlinarith
        · have h1 : β ≤ ((l : ℤ) - r) * β := le_mul_of_one_le_left (by omega) (by omega)
          have h2 : ((s₀ - r : ℕ) : ℤ) * α ≤ ((k : ℤ) + 2) * α :=
            mul_le_mul_of_nonneg_right (by omega) (by omega)
          nlinarith
      have hmr := hv' γr; dsimp only [c, d'] at hc0 hd0; rw [hc0, hd0, mul_zero, add_zero] at hmr
      have hcast4 : ((s₀ - r : ℕ) : ℤ) = (s₀ : ℤ) - (r : ℤ) := by omega
      rw [show γr - α = (r : ℤ) * β + ((s₀ - 1 - r : ℕ) : ℤ) * α by
        dsimp only [γr]; rw [show ((s₀ - r : ℕ) : ℤ) = ((s₀ - 1 - r : ℕ) : ℤ) + 1 by omega]; ring,
        show γr - β = ((r - 1 : ℕ) : ℤ) * β + ((s₀ - 1 - (r - 1) : ℕ) : ℤ) * α by
          dsimp only [γr]
          rw [show ((s₀ - r : ℕ) : ℤ) = ((s₀ - 1 - (r - 1) : ℕ) : ℤ) by omega]
          nth_rw 1 [show (r : ℤ) = ((r - 1 : ℕ) : ℤ) + 1 by omega]; ring,
        show ((k : ℤ) + 2) * α - γr = ((k : ℤ) + 2 - s₀ + r) * α - (r : ℤ) * β by
          dsimp only [γr]; rw [hcast4]; ring,
        show ((k : ℤ) + 2) * β - γr = ((k : ℤ) + 2 - r) * β - ((s₀ : ℤ) - r) * α by
          dsimp only [γr]; rw [hcast4]; ring] at hmr
      change 0 = lam r * w r + x * (mu r * w (r - 1)) at hmr
      have hlamr := hlam_ne r hr1 hrs; field_simp [hlamr]; linear_combination -hmr
    have hw_prod : ∀ r : ℕ, r ≤ s₀ - 1 →
        w r = (∏ t ∈ Finset.Icc 1 r, -(mu t / lam t)) * x ^ r * w 0 := fun r hrs ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
        have hstep := hw_step (r + 1) (by omega) hrs; simp only [Nat.add_sub_cancel] at hstep
        rw [hstep, ih (by omega), Finset.prod_Icc_succ_top (by omega), pow_succ]; ring
    have hw_end := hw_prod (s₀ - 1) (le_refl (s₀ - 1))
    rw [show w 0 = v.coeff (((s₀ - 1 : ℕ) : ℤ) * α) k from by simp [w],
      show w (s₀ - 1) = v.coeff (((s₀ - 1 : ℕ) : ℤ) * β) k from by simp [w]] at hw_end
    rw [hd_eq, hw_end, hc_eq]; ring
  have h1' : A * d' ((s₀ : ℤ) * β) = B * P * c ((s₀ : ℤ) * α) := by
    simpa using hconst_eq (1 : K) one_ne_zero
  have h2 := hconst_eq (2 : K) two_ne_zero
  have hdiff : B * P * ((2 : K) ^ (s₀ - 1) - 1) * c ((s₀ : ℤ) * α) = 0 := by
    calc B * P * ((2 : K) ^ (s₀ - 1) - 1) * c ((s₀ : ℤ) * α)
        = B * P * (2 : K) ^ (s₀ - 1) * c ((s₀ : ℤ) * α) - B * P * c ((s₀ : ℤ) * α) := by ring
      _ = A * d' ((s₀ : ℤ) * β) - A * d' ((s₀ : ℤ) * β) := by rw [← h2, ← h1']
      _ = 0 := sub_self _
  have hpow_ne : (2 : K) ^ (s₀ - 1) - 1 ≠ 0 := fun h0 ↦ by
    have hnat : 2 ^ (s₀ - 1) = 1 :=
      Nat.cast_injective (show ((2 ^ (s₀ - 1) : ℕ) : K) = ((1 : ℕ) : K) by
        push_cast; exact sub_eq_zero.mp h0)
    have hge2 : 2 ≤ 2 ^ (s₀ - 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (s₀ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact hne ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (mul_ne_zero hB_ne hP_ne) hpow_ne))

/-- Coordinate diagonalization for `Δ (basisElem α 0)`: if `Δ` is a local derivation on
`BlockTypeLie K` satisfying `Δ (basisElem 0 0) = 0`, then
`(Δ (basisElem α 0)).coeff μ k = 0` whenever `μ ≠ α`. -/
theorem coeff_basisElem_zero_right_eq_zero_of_ne {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ) (h00 : Δ (basisElem 0 0) = 0)
    {α μ : ℤ} {k : ℕ} (hμα : μ ≠ α) :
    (Δ (basisElem α 0)).coeff μ k = 0 := by
  rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
  · let Δ' := (reflectionAut K).toLinearEquiv.conj Δ
    have hΔ' : LieDerivation.IsLocalDerivation Δ' := isLocalDerivation_conj_reflectionAut K hΔ
    have h00' : Δ' (basisElem 0 0) = 0 := by
      dsimp only [Δ']; rw [conj_reflectionAut_basisElem, neg_zero, h00, map_zero, neg_zero]
    have hconj := coeff_conj_reflectionAut_basisElem K Δ (-α) 0 (-μ) k
    simp only [neg_neg] at hconj; rw [← hconj]
    exact coeff_basisElem_zero_right_eq_zero_of_ne_pos hΔ' h00' (by omega : 1 ≤ -α)
      (by omega : -μ ≠ -α)
  · simp [h00]
  · exact coeff_basisElem_zero_right_eq_zero_of_ne_pos hΔ h00 (by omega) hμα

/-- Finite-sum horizontal diagonalization: if `Δ` is a local derivation on
`BlockTypeLie K` satisfying `Δ (basisElem 0 0) = 0`, then for every `α : ℤ` there exist
`Kset : Finset ℕ` and `c : ℕ → K` such that `Δ (basisElem α 0) = ∑ k ∈ Kset, c k • basisElem α k`.
-/
theorem exists_finset_basisElem_zero_right_diag {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ) (h00 : Δ (basisElem 0 0) = 0) (α : ℤ) :
    ∃ (Kset : Finset ℕ) (c : ℕ → K),
      Δ (basisElem α 0) = ∑ k ∈ Kset, c k • basisElem α k := by
  classical
  let Kset : Finset ℕ := (Δ (basisElem α 0)).support.image Prod.snd
  let c : ℕ → K := fun k ↦ (Δ (basisElem α 0)).coeff α k
  refine ⟨Kset, c, ?_⟩
  apply ext_coeff; intro μ r; rw [coeff_sum_smul_basisElem_nat]
  split_ifs with h
  · rcases h with ⟨rfl, _⟩; rfl
  · by_cases hμα : μ = α
    · subst hμα; have hr : r ∉ Kset := fun hr' ↦ h ⟨rfl, hr'⟩; by_contra hne
      exact hr (Finset.mem_image.mpr ⟨(μ, r), (mem_support_iff _ μ r).mpr hne, rfl⟩)
    · exact coeff_basisElem_zero_right_eq_zero_of_ne hΔ h00 hμα

end Lemma33

section Lemma34

private lemma adjacent_ratio_of_zero_left {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ) (h0 : ∀ i : ℕ, Δ (basisElem 0 i) = 0)
    {α : ℤ} (hα : 2 ≤ α) (k : ℕ) :
    ((α + 1 : ℤ) : K) * (Δ (basisElem α 0)).coeff α k =
      (α : K) * (Δ (basisElem (α + 1) 0)).coeff (α + 1) k := by
  let β : ℤ := α + 1
  let M : ℕ := max ((Δ (basisElem α 0)).support.sup Prod.snd)
    ((Δ (basisElem β 0)).support.sup Prod.snd)
  let i : ℕ := max k M + 1
  have hi_pos : 1 ≤ i := by omega
  have hMi : M < i := Nat.lt_succ_of_le (le_max_right k M)
  have hik : ¬ i ≤ k := Nat.not_le_of_gt (Nat.lt_succ_of_le (le_max_left k M))
  have h00 : Δ (basisElem 0 0) = 0 := h0 0
  let u : BlockTypeLie K := basisElem α 0 + basisElem β 0 + basisElem 0 i
  obtain ⟨v, d, hv⟩ := exists_ad_add_smul_outerDerD0 hΔ u
  have hΔu : Δ u = Δ (basisElem α 0) + Δ (basisElem β 0) := by
    dsimp only [u]; rw [map_add, map_add, h0 i, add_zero]
  have hrhs : ∀ γ : ℤ, ∀ r : ℕ,
      (Δ (basisElem α 0)).coeff γ r + (Δ (basisElem β 0)).coeff γ r =
        ((((r : ℤ) + 1) * α - (γ - α) : ℤ) : K) * v.coeff (γ - α) r +
          ((((r : ℤ) + 1) * β - (γ - β) : ℤ) : K) * v.coeff (γ - β) r +
          (if i ≤ r then (-((((i : ℤ) + 1) * γ : ℤ) : K)) * v.coeff γ (r - i) else 0) +
          d * ((i : K) * if 0 = γ ∧ i = r then 1 else 0) := fun γ r ↦ by
    have hcoeff := congrArg (fun x : BlockTypeLie K ↦ x.coeff γ r) hv
    rw [hΔu] at hcoeff; dsimp only [u] at hcoeff
    rw [lie_add, lie_add, map_add, map_add, outerDerD0_basisElem, outerDerD0_basisElem,
      outerDerD0_basisElem] at hcoeff
    simpa [coeff_lie_basisElem_zero_right, coeff_lie_basisElem_zero_left] using hcoeff
  have h_neg : ∀ γ : ℤ, γ < 0 → ∀ r : ℕ, v.coeff γ r = 0 := by
    refine coeff_neg_fst_eq_zero_of_snd_step v i (by omega) fun γ hγ r hvr ↦ ?_
    have hα_lhs : (Δ (basisElem α 0)).coeff γ (r + i) = 0 := by
      by_contra hne
      have hle : r + i ≤ M :=
        le_trans (Finset.le_sup (f := Prod.snd) ((mem_support_iff _ γ (r + i)).mpr hne))
          (le_max_left _ _)
      omega
    have hβ_lhs : (Δ (basisElem β 0)).coeff γ (r + i) = 0 := by
      by_contra hne
      have hle : r + i ≤ M :=
        le_trans (Finset.le_sup (f := Prod.snd) ((mem_support_iff _ γ (r + i)).mpr hne))
          (le_max_right _ _)
      omega
    have hstep := hrhs γ (r + i); rw [hα_lhs, hβ_lhs, add_zero] at hstep
    simp only [show ¬ (0 = γ ∧ i = r + i) by omega, ↓reduceIte, mul_zero, add_zero,
      show i ≤ r + i by omega, show r + i - i = r by omega] at hstep
    have hc3 : (-((((i : ℤ) + 1) * γ : ℤ) : K)) ≠ 0 :=
      neg_ne_zero.mpr (Int.cast_ne_zero.mpr (mul_ne_zero (by omega) (by omega)))
    by_contra hboth; push Not at hboth
    rw [hboth (γ - α) (by omega), hboth (γ - β) (by omega), mul_zero, mul_zero, add_zero,
      zero_add] at hstep
    exact hvr ((mul_eq_zero.mp hstep.symm).resolve_left hc3)
  have hv1k : v.coeff 1 k = 0 := by
    have hα_lhs :=
      coeff_basisElem_zero_right_eq_zero_of_ne hΔ h00 (by omega : (1 : ℤ) ≠ α) (k := k + i)
    have hβ_lhs :=
      coeff_basisElem_zero_right_eq_zero_of_ne hΔ h00 (by omega : (1 : ℤ) ≠ β) (k := k + i)
    have hstep := hrhs 1 (k + i)
    rw [hα_lhs, hβ_lhs, add_zero, h_neg (1 - α) (by omega) (k + i),
      h_neg (1 - β) (by omega) (k + i)] at hstep
    simp only [show ¬ (0 = (1 : ℤ) ∧ i = k + i) by omega, ↓reduceIte, mul_zero, add_zero,
      show i ≤ k + i by omega, show k + i - i = k by omega, zero_add, mul_one] at hstep
    push_cast at hstep
    exact (mul_eq_zero.mp hstep.symm).resolve_left
      (neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero i))
  have hα_eq : (Δ (basisElem α 0)).coeff α k = (((k : ℤ) + 1) * α : K) * v.coeff 0 k := by
    have hβ_lhs := coeff_basisElem_zero_right_eq_zero_of_ne hΔ h00 (by omega : α ≠ β) (k := k)
    have hstep := hrhs α k
    rw [hβ_lhs, add_zero, sub_self, show α - β = -1 by simp [β], h_neg (-1) (by omega) k] at hstep
    simpa [hik, show ¬ (0 = α ∧ i = k) by omega] using hstep
  have hβ_eq : (Δ (basisElem β 0)).coeff β k = (((k : ℤ) + 1) * β : K) * v.coeff 0 k := by
    have hα_lhs := coeff_basisElem_zero_right_eq_zero_of_ne hΔ h00 (by omega : β ≠ α) (k := k)
    have hstep := hrhs β k
    rw [hα_lhs, zero_add, show β - α = 1 by simp [β], sub_self, hv1k] at hstep
    simpa [hik, show ¬ (0 = β ∧ i = k) by omega] using hstep
  rw [hα_eq, hβ_eq]; change (β : K) * ((((k : ℤ) + 1) * α : K) * v.coeff 0 k) =
    (α : K) * ((((k : ℤ) + 1) * β : K) * v.coeff 0 k); ring

/-- **Positive horizontal axis normalization for `α ≥ 2`**: for any local derivation `Δ` on
`BlockTypeLie K`, there exists a global Lie derivation `D` such that `Δ - D` vanishes
on all `basisElem 0 i` (`i : ℕ`) and all `basisElem α 0` (`2 ≤ α`). -/
theorem exists_der_sub_zero_left_and_ge_two {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ) :
    ∃ D : LieDerivation K (BlockTypeLie K) (BlockTypeLie K),
      (∀ i : ℕ, (Δ - (D : BlockTypeLie K →ₗ[K] BlockTypeLie K)) (basisElem 0 i) = 0) ∧
      (∀ α : ℤ, 2 ≤ α → (Δ - (D : BlockTypeLie K →ₗ[K] BlockTypeLie K)) (basisElem α 0) = 0) := by
  obtain ⟨D₁, hD₁⟩ := exists_der_sub_basisElem_zero_left hΔ
  let Δ₁ : BlockTypeLie K →ₗ[K] BlockTypeLie K := Δ - (D₁ : BlockTypeLie K →ₗ[K] BlockTypeLie K)
  have hΔ₁ : LieDerivation.IsLocalDerivation Δ₁ := hΔ.sub_derivation D₁
  have h1_00 : Δ₁ (basisElem 0 0) = 0 := hD₁ 0
  have hprop : ∀ α : ℤ, 2 ≤ α → ∀ k : ℕ,
      (2 : K) * (Δ₁ (basisElem α 0)).coeff α k = (α : K) * (Δ₁ (basisElem 2 0)).coeff 2 k := by
    intro α hα k
    have hnat : ∀ n : ℕ, (2 : K) * (Δ₁ (basisElem (2 + (n : ℤ)) 0)).coeff (2 + (n : ℤ)) k =
        ((2 + (n : ℤ) : ℤ) : K) * (Δ₁ (basisElem 2 0)).coeff 2 k := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hadj := adjacent_ratio_of_zero_left hΔ₁ hD₁ (by omega : 2 ≤ 2 + (n : ℤ)) k
        rw [show (2 + (n : ℤ)) + 1 = 2 + ((n + 1 : ℕ) : ℤ) by omega] at hadj
        apply mul_left_cancel₀ (Int.cast_ne_zero.mpr (by omega : (2 + (n : ℤ)) ≠ 0))
        calc ((2 + (n : ℤ) : ℤ) : K) *
              ((2 : K) * (Δ₁ (basisElem (2 + ((n + 1 : ℕ) : ℤ)) 0)).coeff
                (2 + ((n + 1 : ℕ) : ℤ)) k)
            = (2 : K) * (((2 + (n : ℤ) + 1 : ℤ) : K) *
                (Δ₁ (basisElem (2 + (n : ℤ)) 0)).coeff (2 + (n : ℤ)) k) := by
              rw [← mul_assoc, mul_comm _ (2 : K), mul_assoc, ← hadj]; push_cast; ring
          _ = ((2 + (n : ℤ) + 1 : ℤ) : K) *
                ((2 : K) * (Δ₁ (basisElem (2 + (n : ℤ)) 0)).coeff (2 + (n : ℤ)) k) := by ring
          _ = ((2 + (n : ℤ) : ℤ) : K) *
                (((2 + ((n + 1 : ℕ) : ℤ) : ℤ) : K) * (Δ₁ (basisElem 2 0)).coeff 2 k) := by
              rw [ih]; push_cast; ring
    have h := hnat (α - 2).toNat; rwa [show 2 + ((α - 2).toNat : ℤ) = α by omega] at h
  let Kset : Finset ℕ := (Δ₁ (basisElem 2 0)).support.image Prod.snd
  let c : ℕ → K := fun k ↦ (2 : K)⁻¹ * (Δ₁ (basisElem 2 0)).coeff 2 k
  let D₂ : LieDerivation K (BlockTypeLie K) (BlockTypeLie K) :=
    ∑ k ∈ Kset, (c k / ((k : K) + 1)) • LieDerivation.ad K (BlockTypeLie K) (basisElem 0 k)
  refine ⟨D₁ + D₂, fun i ↦ ?_, fun α hα ↦ ?_⟩
  · change Δ (basisElem 0 i) - (D₁ (basisElem 0 i) + D₂ (basisElem 0 i)) = 0
    have hD₂0 : D₂ (basisElem 0 i) = 0 := by
      dsimp only [D₂]; rw [sum_lieDerivation_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [LieDerivation.ad_apply_apply, lie_basisElem]
    rw [hD₂0, add_zero]; exact hD₁ i
  · change Δ (basisElem α 0) - (D₁ (basisElem α 0) + D₂ (basisElem α 0)) = 0
    have hsub : Δ (basisElem α 0) - (D₁ (basisElem α 0) + D₂ (basisElem α 0)) =
        Δ₁ (basisElem α 0) - D₂ (basisElem α 0) := by
      dsimp only [Δ₁]; simp only [LinearMap.sub_apply, LieDerivation.coeFn_coe]; abel
    rw [hsub, sub_eq_zero]; apply ext_coeff; intro μ r
    have hD₂_apply : D₂ (basisElem α 0) = ∑ k ∈ Kset, ((α : K) * c k) • basisElem α k := by
      dsimp only [D₂]; rw [sum_lieDerivation_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [LieDerivation.smul_apply, LieDerivation.ad_apply_apply, lie_basisElem, zero_add, add_zero,
        smul_smul]
      have hk_ne : (k : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      congr 1; push_cast; field_simp [hk_ne]; ring
    rw [hD₂_apply, coeff_sum_smul_basisElem_nat]
    split_ifs with h
    · rcases h with ⟨rfl, _⟩
      have hp := hprop μ hα r; dsimp only [c]; field_simp; linear_combination hp
    · by_cases hμα : μ = α
      · subst hμα; have hr : r ∉ Kset := fun hr' ↦ h ⟨rfl, hr'⟩
        have h20 : (Δ₁ (basisElem 2 0)).coeff 2 r = 0 := by
          by_contra hne
          exact hr (Finset.mem_image.mpr ⟨(2, r), (mem_support_iff _ 2 r).mpr hne, rfl⟩)
        have hp := hprop μ hα r; rw [h20, mul_zero] at hp
        exact (mul_eq_zero.mp hp).resolve_left two_ne_zero
      · exact coeff_basisElem_zero_right_eq_zero_of_ne hΔ₁ h1_00 hμα

end Lemma34

section Lemma35

/-- **Positive horizontal axis normalization**: for any local derivation `Δ` on
`BlockTypeLie K`, there exists a global Lie derivation `D` such that `Δ - D` vanishes
on all `basisElem 0 i` (`i : ℕ`) and all `basisElem α 0` (`1 ≤ α`). -/
theorem exists_der_sub_zero_left_and_pos {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ) :
    ∃ D : LieDerivation K (BlockTypeLie K) (BlockTypeLie K),
      (∀ i : ℕ, (Δ - (D : BlockTypeLie K →ₗ[K] BlockTypeLie K)) (basisElem 0 i) = 0) ∧
      (∀ α : ℤ, 1 ≤ α → (Δ - (D : BlockTypeLie K →ₗ[K] BlockTypeLie K)) (basisElem α 0) = 0) := by
  obtain ⟨D, hD0, hD2⟩ := exists_der_sub_zero_left_and_ge_two hΔ
  let Δ₁ : BlockTypeLie K →ₗ[K] BlockTypeLie K := Δ - (D : BlockTypeLie K →ₗ[K] BlockTypeLie K)
  have hΔ₁ : LieDerivation.IsLocalDerivation Δ₁ := hΔ.sub_derivation D
  have h1_00 : Δ₁ (basisElem 0 0) = 0 := hD0 0
  refine ⟨D, hD0, fun α hα ↦ ?_⟩
  by_cases hα1 : α = 1
  · subst hα1; apply ext_coeff; intro μ k; rw [coeff_zero]
    by_cases hμ1 : μ = 1
    · subst hμ1
      let m : ℕ := k + 2; let α' : ℤ := (m : ℤ) + 1
      have hα'_ge2 : 2 ≤ α' := by dsimp only [α', m]; omega
      have hΔ₁_α' : Δ₁ (basisElem α' 0) = 0 := hD2 α' hα'_ge2
      obtain ⟨v, hv⟩ := local_coeff_basisElem_zero_right_pair hΔ₁ 1 α' (1 : K)
      have hv' : ∀ γ : ℤ, (Δ₁ (basisElem 1 0)).coeff γ k + 1 * (0 : K) =
          ((((k : ℤ) + 2) * 1 - γ : ℤ) : K) * v.coeff (γ - 1) k +
            (1 : K) * (((((k : ℤ) + 2) * α' - γ : ℤ) : K) * v.coeff (γ - α') k) := fun γ ↦ by
        have h := hv γ k; rw [hΔ₁_α', coeff_zero] at h; exact h
      have h_neg : ∀ γ : ℤ, γ < 0 → v.coeff γ k = 0 := fun γ hγ ↦ by
        refine coeff_pair_vanish_left v k _ _ 1 α' hv' γ (1 - α') (by omega)
          (fun s ↦ γ + (s : ℤ) * (1 - α') + 1)
          (fun s ↦ coeff_basisElem_zero_right_eq_zero_of_ne hΔ₁ h1_00 (by
            have hm : 0 ≤ (s : ℤ) * (α' - 1) := mul_nonneg (Int.natCast_nonneg s) (by omega)
            have hlt : γ + (s : ℤ) * (1 - α') + 1 < 1 := by linarith
            omega))
          (fun _ ↦ rfl) (fun s ↦ by ring) (fun s ↦ by push_cast; ring) (fun s ↦ by
            have hm : 0 ≤ (s : ℤ) * (α' - 1) := mul_nonneg (Int.natCast_nonneg s) (by omega)
            have hlt : 0 < ((k : ℤ) + 2) * 1 - (γ + (s : ℤ) * (1 - α') + 1) := by linarith
            omega)
      have hv0k : v.coeff 0 k = 0 := by
        refine coeff_pair_vanish_right v k _ _ 1 α' one_ne_zero hv' 0 (α' - 1) (by omega)
          (fun s ↦ ((s : ℤ) + 1) * α' - (s : ℤ))
          (fun s ↦ coeff_basisElem_zero_right_eq_zero_of_ne hΔ₁ h1_00 (by
            have hm : 0 ≤ (s : ℤ) * (α' - 1) := mul_nonneg (Int.natCast_nonneg s) (by omega)
            have heq : ((s : ℤ) + 1) * α' - (s : ℤ) = α' + (s : ℤ) * (α' - 1) := by ring
            omega))
          (fun _ ↦ rfl) (fun s ↦ by push_cast; ring) (fun s ↦ by ring) (fun s heq0 ↦ by
            have hZ : ((k : ℤ) + 1) * ((m : ℤ) + 1) = (s : ℤ) * (m : ℤ) := by
              have hα'm : α' = (m : ℤ) + 1 := rfl
              calc ((k : ℤ) + 1) * ((m : ℤ) + 1) = ((k : ℤ) + 1) * α' := by rw [hα'm]
                _ = (s : ℤ) * (α' - 1) := by linarith
                _ = (s : ℤ) * (m : ℤ) := by rw [hα'm]; ring
            have hcop : Nat.Coprime m (m + 1) := Nat.coprime_of_dvd fun p hp h1 h2 ↦
              hp.not_dvd_one ((Nat.dvd_add_right h1).mp h2)
            exact not_mul_eq_mul_of_coprime (Nat.succ_pos k) (by omega) hcop (by exact_mod_cast hZ))
      have h1 := hv' 1
      simpa [Δ₁, hv0k, h_neg (1 - α') (by omega)] using h1
    · exact coeff_basisElem_zero_right_eq_zero_of_ne hΔ₁ h1_00 hμ1
  · exact hD2 α (by omega)

end Lemma35

section Lemma36

/-- **Full axis normalization**: for any local derivation `Δ` on
`Papers.arxiv_2607_23102.BlockTypeLie K`, there exists a global Lie derivation `D` such that
`Δ - D` vanishes on all axis basis elements `basisElem 0 i` (`i : ℕ`) and `basisElem α 0`
(`α : ℤ`). -/
theorem exists_der_sub_axes {K : Type*} [Field K] [CharZero K]
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ) :
    ∃ D : LieDerivation K (BlockTypeLie K) (BlockTypeLie K),
      (∀ i : ℕ, (Δ - (D : BlockTypeLie K →ₗ[K] BlockTypeLie K)) (basisElem 0 i) = 0) ∧
      (∀ α : ℤ, (Δ - (D : BlockTypeLie K →ₗ[K] BlockTypeLie K)) (basisElem α 0) = 0) := by
  obtain ⟨D, hD0, hDpos⟩ := exists_der_sub_zero_left_and_pos hΔ
  let Δ₁ : BlockTypeLie K →ₗ[K] BlockTypeLie K := Δ - (D : BlockTypeLie K →ₗ[K] BlockTypeLie K)
  have hΔ₁ : LieDerivation.IsLocalDerivation Δ₁ := hΔ.sub_derivation D
  have h1_00 : Δ₁ (basisElem 0 0) = 0 := hD0 0
  refine ⟨D, hD0, fun α ↦ ?_⟩
  rcases lt_trichotomy α 0 with hα_neg | hα_zero | hα_pos
  · apply ext_coeff; intro μ k; rw [coeff_zero]
    by_cases hμα : μ = α
    · rw [hμα]
      let a : ℕ := α.natAbs
      have ha_pos : 1 ≤ a := Int.natAbs_pos.mpr (by omega)
      have hα_eq : α = -(a : ℤ) := by have h := Int.natAbs_eq α; omega
      obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (k + 2 + a)
      let ℓ : ℤ := (p : ℤ); let β : ℤ := ℓ + α; let b : ℕ := p - a
      have hb_eq : β = (b : ℤ) := by simp only [β, ℓ, b, hα_eq]; omega
      have hΔ₁_β : Δ₁ (basisElem β 0) = 0 := hDpos β (by omega)
      obtain ⟨v, hv⟩ := local_coeff_basisElem_zero_right_pair hΔ₁ α β (1 : K)
      have hv' : ∀ γ : ℤ, (Δ₁ (basisElem α 0)).coeff γ k + 1 * (0 : K) =
          ((((k : ℤ) + 2) * α - γ : ℤ) : K) * v.coeff (γ - α) k +
            (1 : K) * (((((k : ℤ) + 2) * β - γ : ℤ) : K) * v.coeff (γ - β) k) := fun γ ↦ by
        have h := hv γ k; rw [hΔ₁_β, coeff_zero] at h; exact h
      have hv0k : v.coeff 0 k = 0 := by
        refine coeff_pair_vanish_right v k _ _ α β one_ne_zero hv' 0 ℓ (by omega)
          (fun s ↦ α + ((s + 1 : ℕ) : ℤ) * ℓ)
          (fun s ↦ coeff_basisElem_zero_right_eq_zero_of_ne hΔ₁ h1_00 (by
            have hm : 1 ≤ ((s + 1 : ℕ) : ℤ) * ℓ :=
              one_le_mul_of_one_le_of_one_le (by omega) (by omega)
            omega))
          (fun _ ↦ rfl) (fun s ↦ by push_cast; ring) (fun s ↦ by dsimp only [β]; push_cast; ring)
          (fun s heq0 ↦ by
            have hZ : ((k : ℤ) + 1) * (b : ℤ) = (s : ℤ) * (p : ℤ) := by
              have heq1 : ((k : ℤ) + 1) * β - (s : ℤ) * ℓ = 0 := by
                push_cast at heq0 ⊢; linarith
              rw [← hb_eq]; dsimp only [ℓ] at heq1; linarith
            have hcop : Nat.Coprime p b :=
              hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
            exact not_mul_eq_mul_of_coprime (Nat.succ_pos k) (by omega) hcop (by exact_mod_cast hZ))
      have hv_nell : v.coeff (-ℓ) k = 0 := by
        refine coeff_pair_vanish_left v k _ _ α β hv' (-ℓ) (-ℓ) (by omega)
          (fun s ↦ α - ((s + 1 : ℕ) : ℤ) * ℓ)
          (fun s ↦ coeff_basisElem_zero_right_eq_zero_of_ne hΔ₁ h1_00 (by
            have hm : 1 ≤ ((s + 1 : ℕ) : ℤ) * ℓ :=
              one_le_mul_of_one_le_of_one_le (by omega) (by omega)
            omega))
          (fun _ ↦ rfl) (fun s ↦ by push_cast; ring) (fun s ↦ by dsimp only [β]; push_cast; ring)
          (fun s heq0 ↦ by
            have hZ : (((s + 1 : ℕ) : ℤ)) * (p : ℤ) = ((k : ℤ) + 1) * (a : ℤ) := by
              have heq1 : ((k : ℤ) + 1) * α + ((s + 1 : ℕ) : ℤ) * ℓ = 0 := by
                push_cast at heq0 ⊢; linarith
              calc (((s + 1 : ℕ) : ℤ)) * (p : ℤ) = (((s + 1 : ℕ) : ℤ)) * ℓ := rfl
                _ = -(((k : ℤ) + 1) * α) := eq_neg_of_add_eq_zero_right heq1
                _ = ((k : ℤ) + 1) * (a : ℤ) := by rw [hα_eq]; ring
            have hnat : (s + 1) * p = (k + 1) * a := by exact_mod_cast hZ
            have hcop : Nat.Coprime p a :=
              hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha_pos (by omega))
            exact not_mul_eq_mul_of_coprime (Nat.succ_pos k) (by omega) hcop hnat.symm)
      have hα_at := hv' α
      rw [sub_self, show α - β = -ℓ by simp [β], hv0k, hv_nell, mul_zero, mul_zero,
        add_zero, mul_zero, mul_zero, add_zero] at hα_at
      exact hα_at
    · exact coeff_basisElem_zero_right_eq_zero_of_ne hΔ₁ h1_00 hμα
  · rw [hα_zero, h1_00]
  · exact hDpos α (by omega)

end Lemma36

end BlockTypeLie

end Papers.arxiv_2607_23102

end
