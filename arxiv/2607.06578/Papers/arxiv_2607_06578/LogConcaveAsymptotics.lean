module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Durán, Mario Pérez, Juan L.
   Varona, "Zeros of GKP sequences of polynomials", arXiv:2607.06578 (v1),
   https://arxiv.org/abs/2607.06578. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2607_06578.LogConcaveTruncated
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Multiset.Sort
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Zero Asymptotics and Interlacing for Polynomials with Log-Concave Coefficients
Formalizes the zero-asymptotic theorem and consecutive-degree zero interlacing for polynomials
with log-concave coefficients from Section 5 (Theorem 5.2 / `\ref{sip}`) and Section 7
(Remarks 7.1–7.4: `\ref{taumenos}` and `\ref{RemFjgrande}`) of Durán, Pérez, and Varona, building
on the truncated-polynomial analysis in `Papers.«arxiv-2607.06578».LogConcaveTruncated`.
## Main declarations
* `Papers.«arxiv-2607.06578».asympPoly`, `Papers.«arxiv-2607.06578».zetaAbsAsc`,
  `Papers.«arxiv-2607.06578».eventually_asympPoly_simple_zeros_in_intervals`,
  `Papers.«arxiv-2607.06578».eventually_asympPoly_simple_zeros_in_intervals_of_pow_bound`,
  `Papers.«arxiv-2607.06578».tendsto_logConcavePoly_zero_ratio_of_eventually`,
  `Papers.«arxiv-2607.06578».tendsto_logConcavePoly_zero_ratio`,
  `Papers.«arxiv-2607.06578».tendsto_logConcavePoly_zero_ratio_of_eventually_pow`,
  `Papers.«arxiv-2607.06578».tendsto_logConcavePoly_zero_ratio_of_pow_bound`,
  `Papers.«arxiv-2607.06578».tendsto_logConcavePoly_zero_ratio_of_ratio_tendsto`: zero
  localization, real simplicity, and convergence of the $m$-th smallest-modulus real zero
  (Theorem 5.2 / `\ref{sip}`, Remark 7.1 / `\ref{taumenos}`, Remark 7.2 / `\ref{RemFjgrande}`,
  and Remark 7.4).
* `Papers.«arxiv-2607.06578».eventually_asympIntervalI_interlaces_decreasing`,
  `Papers.«arxiv-2607.06578».eventually_asympIntervalI_interlaces_increasing`,
  `Papers.«arxiv-2607.06578».eventually_asympPoly_first_zeros_interlace_of_decreasing`,
  `Papers.«arxiv-2607.06578».eventually_asympPoly_first_zeros_interlace_of_increasing`:
  consecutive-degree zero interlacing for `P_n` and `P_{n - 1}` when `F > 0` (Remark 7.3).
## Source correspondence
* `GKP-pol-para-arxiv.tex`:
  - Section 5, Theorem 5.2 (`\ref{sip}`, `\eqref{ht41}`, `\eqref{tauacotado}`); Section 7
    (Appendix), Remark 7.1 (`\ref{taumenos}`), proof of Theorem 5.2 (`\ref{sip}`), Remark 7.2
    (`\ref{RemFjgrande}`), Remark 7.3, and Remark 7.4.
## Formalization notes
None.
-/
@[expose] public section
noncomputable section
open Polynomial Finset Filter Topology
namespace Papers.arxiv_2607_06578
section FullAsymptoticPolys
/-- Full asymptotic polynomial `P_n(x) = ∑_{j=0}^n F(j) G(j)^{n - K} τ_j(n) x^j`
from Theorem `\ref{sip}`. -/
def asympPoly (F G : ℕ → ℝ) (K : ℝ) (τ : ℕ → ℕ → ℝ) (n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1), C (F j * G j ^ ((n : ℝ) - K) * τ j n) * X ^ j
/-- Definitional unfolding of `asympPoly`. -/
theorem asympPoly_def (F G : ℕ → ℝ) (K : ℝ) (τ : ℕ → ℕ → ℝ) (n : ℕ) :
    asympPoly F G K τ n =
      ∑ j ∈ Finset.range (n + 1), C (F j * G j ^ ((n : ℝ) - K) * τ j n) * X ^ j := rfl
/-- `asympPoly` coincides with `truncAsympPoly` at truncation degree `N = n`. -/
theorem asympPoly_eq_truncAsympPoly (F G : ℕ → ℝ) (K : ℝ) (τ : ℕ → ℕ → ℝ) (n : ℕ) :
    asympPoly F G K τ n = truncAsympPoly F G K τ n n := rfl
/-- Derivative identity for `asympPoly` used in the proof of Theorem `\ref{sip}`:
for `n ≥ 1`, `P_n'` is an `asympPoly` of degree `n - 1` with shifted parameters
`F'(j) = F(j + 1) (j + 1) G(j + 1)`, `G'(j) = G(j + 1)`, `τ'_j(n - 1) = τ_{j + 1}(n)`. -/
theorem derivative_asympPoly (F G : ℕ → ℝ) (hG : ∀ j, 0 < G j) (K : ℝ) (τ : ℕ → ℕ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    (asympPoly F G K τ n).derivative =
      asympPoly (fun j ↦ F (j + 1) * ((j : ℝ) + 1) * G (j + 1)) (fun j ↦ G (j + 1)) K
        (fun j n' ↦ τ (j + 1) (n' + 1)) (n - 1) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_sub_one, asympPoly_def, derivative_sum, derivative_C_mul_X_pow]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
  congr 1
  rw [show ((n' : ℝ) + 1 - K) = ((n' : ℝ) - K) + 1 by ring, Real.rpow_add_one (hG (j + 1)).ne']
  ring_nf
/-- Ordering relation on real numbers by absolute value, breaking ties by signed order. -/
def absOrderRel (x y : ℝ) : Prop := |x| < |y| ∨ (|x| = |y| ∧ x ≤ y)

/-- Definitional unfolding of `absOrderRel`. -/
theorem absOrderRel_def (x y : ℝ) :
    absOrderRel x y ↔ |x| < |y| ∨ (|x| = |y| ∧ x ≤ y) := Iff.rfl
/-- Decidable instance for `absOrderRel`. -/
local instance instDecidableRelAbsOrderRel : DecidableRel absOrderRel :=
  fun x y ↦ inferInstanceAs (Decidable (|x| < |y| ∨ (|x| = |y| ∧ x ≤ y)))
local instance instIsTransAbsOrderRel : IsTrans ℝ absOrderRel where
  trans _ _ _ hab hbc := by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
    exacts [Or.inl (lt_trans h1 h3), Or.inl (h3 ▸ h1), Or.inl (h1 ▸ h3),
      Or.inr ⟨h1.trans h3, le_trans h2 h4⟩]
local instance instStdAntisymmAbsOrderRel : Std.Antisymm absOrderRel where
  antisymm a b hab hba := by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hba with h3 | ⟨h3, h4⟩
    exacts [absurd (lt_trans h1 h3) (lt_irrefl _), absurd (h3 ▸ h1) (lt_irrefl _),
      absurd (h1 ▸ h3) (lt_irrefl _), le_antisymm h2 h4]
local instance instStdTotalAbsOrderRel : Std.Total absOrderRel where
  total a b := by
    rcases lt_trichotomy |a| |b| with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a b with hle | hge
      exacts [Or.inl (Or.inr ⟨heq, hle⟩), Or.inr (Or.inr ⟨heq.symm, hge⟩)]
    · exact Or.inr (Or.inl hgt)
/-- The list of real roots of `p : ℝ[X]` (counted with multiplicity) ordered by non-decreasing
absolute value (with increasing value breaking ties). -/
def absAscZeros (p : ℝ[X]) : List ℝ := p.roots.sort absOrderRel

/-- Definitional unfolding of `absAscZeros`. -/
theorem absAscZeros_def (p : ℝ[X]) : absAscZeros p = p.roots.sort absOrderRel := rfl
/-- The `m`-th real zero of `p : ℝ[X]` (1-indexed, `m ≥ 1`) ordered in increasing size of
absolute value, defaulting to `0` if `m = 0` or `m > p.roots.card`. -/
def zetaAbsAsc (p : ℝ[X]) (m : ℕ) : ℝ :=
  if hm : 1 ≤ m ∧ m ≤ (absAscZeros p).length then (absAscZeros p)[m - 1]'(by omega) else 0
/-- Definitional unfolding of `zetaAbsAsc`. -/
theorem zetaAbsAsc_def (p : ℝ[X]) (m : ℕ) :
    zetaAbsAsc p m =
      if hm : 1 ≤ m ∧ m ≤ (absAscZeros p).length then (absAscZeros p)[m - 1]'(by omega) else 0 :=
  rfl
private lemma list_count_ge_two_of_ne_getElem {α : Type*} [DecidableEq α] (L : List α)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < L.length) (hj₂ : j₂ < L.length) (hne : j₁ ≠ j₂)
    {x : α} (h1 : L[j₁] = x) (h2 : L[j₂] = x) : 2 ≤ L.count x := by
  induction L generalizing j₁ j₂ with
  | nil => simp at hj₁
  | cons a s ih =>
    rcases j₁ with _ | j₁' <;> rcases j₂ with _ | j₂'
    · exact absurd rfl hne
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
      rw [List.count_cons, beq_iff_eq.mpr h1]; simp only [↓reduceIte]
      have := List.count_pos_iff.mpr (h2 ▸ List.getElem_mem _); omega
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
      rw [List.count_cons, beq_iff_eq.mpr h2]; simp only [↓reduceIte]
      have := List.count_pos_iff.mpr (h1 ▸ List.getElem_mem _); omega
    · simp only [List.getElem_cons_succ, List.length_cons] at h1 h2 hj₁ hj₂
      have := ih (Nat.lt_of_succ_lt_succ hj₁) (Nat.lt_of_succ_lt_succ hj₂)
        (fun h ↦ hne (congrArg Nat.succ h)) h1 h2
      rw [List.count_cons]; omega
private lemma zetaAbsAsc_eq_of_isolated_zeros {p : ℝ[X]} {m : ℕ} (hm : 1 ≤ m) {z : ℕ → ℝ}
    (hz_count : ∀ k ∈ Finset.Icc 1 m, p.roots.count (z k) = 1)
    (hz_mono : ∀ k ∈ Finset.Icc 1 (m - 1), |z k| < |z (k + 1)|)
    (hz_gap : ∀ r ∈ p.roots, (∃ k ∈ Finset.Icc 1 m, r = z k) ∨ |z m| < |r|) :
    m ≤ (absAscZeros p).length ∧ ∀ k ∈ Finset.Icc 1 m, zetaAbsAsc p k = z k := by
  set L := absAscZeros p
  have hL_pair : L.Pairwise absOrderRel := Multiset.pairwise_sort p.roots absOrderRel
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ p.roots := fun _ ↦ Multiset.mem_sort absOrderRel
  have hL_count : ∀ x, L.count x = p.roots.count x := fun x ↦ by
    dsimp only [L, absAscZeros]; rw [← Multiset.coe_count, Multiset.sort_eq]
  have hz_strict : ∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 m, i < j → |z i| < |z j| := by
    intro i hi j hj hij
    obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi; obtain ⟨_, hjm⟩ := Finset.mem_Icc.mp hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have hstep : ∀ d', i + d' + 1 ≤ m → |z i| < |z (i + d' + 1)| := fun d' ↦ by
      induction d' with
      | zero => intro _; exact hz_mono i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      | succ d' ih =>
        intro hle
        rw [show i + (d' + 1) + 1 = i + d' + 1 + 1 by omega]
        exact lt_trans (ih (by omega))
          (hz_mono (i + d' + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    exact hstep d (by omega)
  have hz_inj : Set.InjOn z (Finset.Icc 1 m : Set ℕ) := fun i hi j hj heq ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd (congrArg abs heq) (hz_strict i hi j hj hlt).ne
    · rfl
    · exact absurd (congrArg abs heq) (hz_strict j hj i hi hgt).ne'
  have hz_le : ∀ {i j : ℕ} (hi : i ∈ Finset.Icc 1 m) (hj : j ∈ Finset.Icc 1 m),
      i ≤ j → |z i| ≤ |z j| := fun {i j} hi hj hij ↦
    (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_refl _) (fun h ↦ (hz_strict i hi j hj h).le)
  have hlen : m ≤ L.length := by
    have hsub : (Finset.Icc 1 m).image z ⊆ L.toFinset := fun x hx ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      rw [List.mem_toFinset, hL_mem, ← Multiset.count_pos, hz_count k hk]; exact zero_lt_one
    calc m = (Finset.Icc 1 m).card := by simp
      _ = ((Finset.Icc 1 m).image z).card := (Finset.card_image_of_injOn hz_inj).symm
      _ ≤ L.toFinset.card := Finset.card_le_card hsub
      _ ≤ L.length := List.toFinset_card_le L
  have hget_abs_mono : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
      i ≤ j → |L[i]| ≤ |L[j]| := fun hi hj hij ↦
    (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_refl _) fun hlt ↦
      (List.pairwise_iff_getElem.mp hL_pair _ _ hi hj hlt).elim le_of_lt fun h ↦ h.1.le
  refine ⟨hlen, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1; have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
  have hm_mem : m ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hm, le_refl m⟩
  have hk_len : 1 ≤ k ∧ k ≤ (absAscZeros p).length := ⟨hk1, le_trans hkm hlen⟩
  rw [zetaAbsAsc_def]; split_ifs
  set y : ℝ := L[k - 1]'(by omega)
  have hy_in_p : y ∈ p.roots := (hL_mem y).mp (List.getElem_mem _)
  have hnot_gt_zk : ¬(|z k| < |y|) := by
    intro hgt
    have hidx : ∀ i ∈ Finset.Icc 1 k, ∃ idx, ∃ (hidx : idx < k - 1),
        L[idx]'(by have : L = absAscZeros p := rfl; omega) = z i := by
      intro i hi; have hi_m := Finset.Icc_subset_Icc_right hkm hi
      obtain ⟨idx, hidx_lt, hval⟩ := List.mem_iff_getElem.mp ((hL_mem _).mpr
        (Multiset.count_pos.mp (by rw [hz_count i hi_m]; exact zero_lt_one)))
      refine ⟨idx, ?_, hval⟩; by_contra hge; push Not at hge
      have hkL : k - 1 < L.length := by omega
      have h1 := hget_abs_mono hkL hidx_lt hge
      have h2 := hz_le hi_m hk (Finset.mem_Icc.mp hi).2
      rw [hval] at h1; dsimp only [y] at hgt; linarith [h1, h2, hgt]
    choose idx hidx_lt hidx_val using fun i (hi : i ∈ Finset.Icc 1 k) ↦ hidx i hi
    have hsub : (Finset.Icc 1 k).attach.image (fun i ↦ idx i.1 i.2) ⊆ Finset.range (k - 1) := by
      intro j hj; obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (hidx_lt i hi)
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective, Finset.card_attach, Nat.card_Icc,
      Finset.card_range] at hcard_le
    · omega
    · intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
      have hidx_eq : idx i₁ hi₁ = idx i₂ hi₂ := heq
      exact Subtype.ext (hz_inj (Finset.Icc_subset_Icc_right hkm hi₁)
        (Finset.Icc_subset_Icc_right hkm hi₂)
        (by rw [← hidx_val i₁ hi₁, ← hidx_val i₂ hi₂]; simp only [hidx_eq]))
  rcases hz_gap y hy_in_p with ⟨r, hr, hy_eq⟩ | hgt_m
  · rcases lt_trichotomy r k with hrk | rfl | hkr
    · exfalso
      have hmaps : ∀ j ∈ Finset.range k,
          (if hj : j < L.length then L[j] else 0) ∈ (Finset.Icc 1 r).image z := by
        intro j hj; have hj_lt : j < k := Finset.mem_range.mp hj
        have hjL : j < L.length := by omega
        simp only [hjL, ↓reduceDIte]
        have hle_y : |L[j]| ≤ |y| := hget_abs_mono hjL (by omega) (by omega)
        rcases hz_gap L[j] ((hL_mem _).mp (List.getElem_mem _)) with ⟨i, hi, hLj_eq⟩ | hgt_m'
        · refine Finset.mem_image.mpr
            ⟨i, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, ?_⟩, hLj_eq.symm⟩
          by_contra hir; push Not at hir
          have := hz_strict r hr i hi hir; rw [hy_eq, hLj_eq] at hle_y; linarith
        · rw [hy_eq] at hle_y; have := hz_le hr hm_mem (by omega); linarith
      have hcard_lt : ((Finset.Icc 1 r).image z).card < (Finset.range k).card :=
        lt_of_le_of_lt Finset.card_image_le (by simp [hrk])
      obtain ⟨j₁, hj₁, j₂, hj₂, hj_ne, heq_L⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
      have hj₁L : j₁ < L.length := by have := Finset.mem_range.mp hj₁; omega
      have hj₂L : j₂ < L.length := by have := Finset.mem_range.mp hj₂; omega
      simp only [hj₁L, hj₂L, ↓reduceDIte] at heq_L
      have hmem_img := hmaps j₁ hj₁; simp only [hj₁L, ↓reduceDIte] at hmem_img
      obtain ⟨i, hi, hzi_eq⟩ := Finset.mem_image.mp hmem_img
      have hcnt2 : 2 ≤ L.count (z i) :=
        list_count_ge_two_of_ne_getElem L hj₁L hj₂L hj_ne hzi_eq.symm (heq_L.symm.trans hzi_eq.symm)
      have hcnt1 : L.count (z i) = 1 :=
        (hL_count _).trans (hz_count i (Finset.Icc_subset_Icc_right (by omega) hi))
      omega
    · exact hy_eq
    · exfalso; apply hnot_gt_zk; rw [hy_eq]; exact hz_strict k hk r hr hkr
  · exfalso; have := hz_le hk hm_mem hkm; exact hnot_gt_zk (lt_of_le_of_lt this hgt_m)
private lemma eventually_tail_asympPoly_le {F G : ℕ → ℝ} {K : ℝ} {τ : ℕ → ℕ → ℝ}
    (hF : ∀ j, F j ≠ 0) (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2)
    {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hF_lc : ∀ j ≥ m₀, |F (j - 1) * F (j + 1)| ≤ F j ^ 2)
    {A_τ B_τ : ℝ} (hA0 : 0 < A_τ) (hB1 : 1 ≤ B_τ)
    (hτ_bound : ∀ n j, j ≤ n → |τ j n| ≤ A_τ * B_τ ^ n)
    {m N : ℕ} (hm : m₀ ≤ m) (hN : m ≤ N) {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ)
    (hsmall : (1 + ε) * G (N + 1) * (G (m - 1) / G m) ^ (N + 1) < (1 / (2 * B_τ)) * G 0) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ x : ℝ, |x| ≤ (1 + ε) * |F (m - 1) / F m| * (G (m - 1) / G m) ^ ((n : ℝ) - K) →
        |(asympPoly F G K τ n - truncAsympPoly F G K τ n N).eval x| ≤
          (δ / 2) * G 0 ^ ((n : ℝ) - K) := by
  have hm1 : 1 ≤ m := le_trans hm₀ hm; have hFm1 := hF (m - 1); have hFm := hF m
  have hGm1 := hG (m - 1); have hGm := hG m; have hG0 := hG 0
  have hBpos : 0 < B_τ := lt_of_lt_of_le zero_lt_one hB1
  have hF_ratio_step : ∀ r ≥ m, |F (r + 1) / F r| ≤ |F r / F (r - 1)| := by
    intro r hr; have hlc := hF_lc r (le_trans hm hr)
    rw [abs_div, abs_div, div_le_div_iff₀ (abs_pos.mpr (hF r)) (abs_pos.mpr (hF (r - 1)))]
    have hsq : |F r| * |F r| = F r ^ 2 := by rw [← abs_mul, ← sq, abs_sq]
    have hpr : |F (r + 1)| * |F (r - 1)| = |F (r - 1) * F (r + 1)| := by rw [mul_comm, abs_mul]
    linarith
  have hF_bound : ∀ j ≥ m, |F j| ≤ |F m / F (m - 1)| ^ (j - m + 1) * |F (m - 1)| := by
    intro j hj; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj; induction d with
    | zero => simp [abs_div, div_mul_cancel₀ _ (abs_ne_zero.mpr hFm1)]
    | succ d ih =>
      have hstep := hF_ratio_step (m + d) (by omega)
      rw [show m + (d + 1) = m + d + 1 by omega,
        show m + d + 1 - m + 1 = (m + d - m + 1) + 1 by omega]
      have hratio_m : ∀ d', |F (m + d' + 1) / F (m + d')| ≤ |F m / F (m - 1)| := fun d' ↦ by
        induction d' with
        | zero => simpa using hF_ratio_step m (le_refl m)
        | succ d' ihd => exact le_trans (hF_ratio_step (m + (d' + 1)) (by omega)) ihd
      have hratio_m := hratio_m d
      calc |F (m + d + 1)| = |F (m + d + 1) / F (m + d)| * |F (m + d)| := by
              rw [← abs_mul, div_mul_cancel₀ _ (hF (m + d))]
        _ ≤ |F m / F (m - 1)| * (|F m / F (m - 1)| ^ (m + d - m + 1) * |F (m - 1)|) :=
              mul_le_mul hratio_m (ih (by omega)) (abs_nonneg _) (abs_nonneg _)
        _ = |F m / F (m - 1)| ^ ((m + d - m + 1) + 1) * |F (m - 1)| := by rw [pow_succ']; ring
  let B₀ : ℝ := A_τ * B_τ ^ K * |F (m - 1) / F m| ^ (m - 1) * |F (m - 1)| * (1 + ε) ^ K
  have hB₀_pos : 0 < B₀ :=
    mul_pos (mul_pos (mul_pos (mul_pos hA0 (Real.rpow_pos_of_pos hBpos K))
      (pow_pos (abs_pos.mpr (div_ne_zero hFm1 hFm)) _))
      (abs_pos.mpr hFm1)) (Real.rpow_pos_of_pos (by linarith) _)
  have hdecay : Filter.Tendsto
      (fun n : ℕ ↦ B₀ * ((n : ℝ) * (1 / 2 : ℝ) ^ ((n : ℝ) - K))) Filter.atTop (nhds 0) := by
    have hlin : (fun n : ℕ ↦ B₀ * ((n : ℝ) * (1 / 2 : ℝ) ^ ((n : ℝ) - K))) =
        (fun n : ℕ ↦ B₀ * ((1 / 2 : ℝ) ^ (-K) * ((n : ℝ) * (1 / 2 : ℝ) ^ n))) := by
      ext n; rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_natCast]; ring
    rw [hlin]
    have hpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
    simpa using (hpow.const_mul ((1 / 2 : ℝ) ^ (-K))).const_mul B₀
  refine ((hdecay.eventually (Iio_mem_nhds (div_pos hδ0 two_pos))).and
    ((Filter.eventually_ge_atTop (N + 1)).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop K))).mono fun n ⟨hB_lt, hNn, hKn⟩ x hx ↦ ?_
  rw [eval_sub, asympPoly_def, truncAsympPoly_def, ← coe_evalRingHom, map_sum, map_sum]
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
  rw [← Finset.sum_Ico_eq_sub _ (by omega : N + 1 ≤ n + 1)]
  have hterm_bound : ∀ j ∈ Finset.Ico (N + 1) (n + 1),
      |F j * G j ^ ((n : ℝ) - K) * τ j n * x ^ j| ≤
        B₀ * (1 / 2 : ℝ) ^ ((n : ℝ) - K) * G 0 ^ ((n : ℝ) - K) := by
    intro j hj; have hj_lo : N + 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hj_hi : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
    have hF_cancel : |F m / F (m - 1)| ^ (j - m + 1) * |F (m - 1)| * |F (m - 1) / F m| ^ j =
        |F (m - 1) / F m| ^ (m - 1) * |F (m - 1)| := by
      have hposF : |F (m - 1) / F m| ≠ 0 := abs_ne_zero.mpr (div_ne_zero hFm1 hFm)
      rw [show |F m / F (m - 1)| = |F (m - 1) / F m|⁻¹ by rw [abs_div, abs_div, inv_div], inv_pow,
        show |F (m - 1) / F m| ^ j = |F (m - 1) / F m| ^ (j - m + 1) * |F (m - 1) / F m| ^ (m - 1)
          by rw [← pow_add, show (j - m + 1) + (m - 1) = j by omega]]
      field_simp [hposF]
    have hG_unim : G j * (G (m - 1) / G m) ^ j ≤ G (N + 1) * (G (m - 1) / G m) ^ (N + 1) :=
      (logConcave_unimodal_strictAntiOn hG hG_lc hm1).antitoneOn
        (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hj_lo
    have hG_half : (1 + ε) * G j * (G (m - 1) / G m) ^ j ≤ (1 / (2 * B_τ)) * G 0 := by
      have := mul_le_mul_of_nonneg_left hG_unim (by linarith : 0 ≤ 1 + ε); linarith
    have hG_rpow : G j ^ ((n : ℝ) - K) * ((G (m - 1) / G m) ^ ((n : ℝ) - K)) ^ j *
        (1 + ε) ^ j ≤ ((1 / (2 * B_τ)) * G 0) ^ ((n : ℝ) - K) * (1 + ε) ^ K := by
      have h1 : ((G (m - 1) / G m) ^ ((n : ℝ) - K)) ^ j =
          ((G (m - 1) / G m) ^ j) ^ ((n : ℝ) - K) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hGm1.le hGm.le),
          ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hGm1.le hGm.le), mul_comm]
      have h2 : (1 + ε) ^ j = (1 + ε) ^ ((n : ℝ) - K) * (1 + ε) ^ ((j : ℝ) - ((n : ℝ) - K)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith : 0 < 1 + ε)]; ring_nf
      rw [h1, h2, show G j ^ ((n : ℝ) - K) * ((G (m - 1) / G m) ^ j) ^ ((n : ℝ) - K) *
            ((1 + ε) ^ ((n : ℝ) - K) * (1 + ε) ^ ((j : ℝ) - ((n : ℝ) - K))) =
          ((1 + ε) * G j * (G (m - 1) / G m) ^ j) ^ ((n : ℝ) - K) *
            (1 + ε) ^ ((j : ℝ) - ((n : ℝ) - K)) by
        rw [Real.mul_rpow (mul_nonneg (by linarith) (hG j).le)
          (pow_nonneg (div_nonneg hGm1.le hGm.le) j),
          Real.mul_rpow (by linarith) (hG j).le]; ring]
      exact mul_le_mul (Real.rpow_le_rpow (mul_nonneg (mul_nonneg (by linarith) (hG j).le)
        (pow_nonneg (div_nonneg hGm1.le hGm.le) j)) hG_half (sub_nonneg.mpr hKn))
        (Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by have hjn : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj_hi; linarith))
        (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.rpow_pos_of_pos (hG j) _)]
    have hAB_nn : 0 ≤ A_τ * B_τ ^ n := mul_nonneg hA0.le (pow_nonneg hBpos.le n)
    calc |F j| * G j ^ ((n : ℝ) - K) * |τ j n| * |x| ^ j
        ≤ (|F m / F (m - 1)| ^ (j - m + 1) * |F (m - 1)|) * G j ^ ((n : ℝ) - K) *
            (A_τ * B_τ ^ n) *
            ((1 + ε) * |F (m - 1) / F m| * (G (m - 1) / G m) ^ ((n : ℝ) - K)) ^ j :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (hF_bound j (by omega))
            (Real.rpow_pos_of_pos (hG j) _).le) (hτ_bound n j hj_hi) (abs_nonneg _)
            (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (abs_nonneg _))
              (Real.rpow_pos_of_pos (hG j) _).le))
            (pow_le_pow_left₀ (abs_nonneg _) hx j) (pow_nonneg (abs_nonneg _) j)
            (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (abs_nonneg _))
              (Real.rpow_pos_of_pos (hG j) _).le) hAB_nn)
      _ = (A_τ * B_τ ^ n) * (|F m / F (m - 1)| ^ (j - m + 1) * |F (m - 1)| *
            |F (m - 1) / F m| ^ j) *
            (G j ^ ((n : ℝ) - K) * ((G (m - 1) / G m) ^ ((n : ℝ) - K)) ^ j * (1 + ε) ^ j) := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ (A_τ * B_τ ^ n) * (|F (m - 1) / F m| ^ (m - 1) * |F (m - 1)|) *
            (((1 / (2 * B_τ)) * G 0) ^ ((n : ℝ) - K) * (1 + ε) ^ K) := by
          rw [hF_cancel]; exact mul_le_mul_of_nonneg_left hG_rpow
            (mul_nonneg hAB_nn (mul_nonneg (pow_nonneg (abs_nonneg _) _) (abs_nonneg _)))
      _ = B₀ * (1 / 2 : ℝ) ^ ((n : ℝ) - K) * G 0 ^ ((n : ℝ) - K) := by
          have hBn : B_τ ^ n = B_τ ^ K * B_τ ^ ((n : ℝ) - K) := by
            rw [← Real.rpow_natCast B_τ n, ← Real.rpow_add hBpos, add_sub_cancel]
          have hhalf_eq : B_τ ^ ((n : ℝ) - K) * (1 / (2 * B_τ)) ^ ((n : ℝ) - K) =
              (1 / 2 : ℝ) ^ ((n : ℝ) - K) := by
            rw [← Real.mul_rpow hBpos.le (by positivity)]
            congr 1; field_simp [hBpos.ne']
          rw [Real.mul_rpow (by positivity) hG0.le, hBn]
          calc A_τ * (B_τ ^ K * B_τ ^ ((n : ℝ) - K)) *
                (|F (m - 1) / F m| ^ (m - 1) * |F (m - 1)|) *
                ((1 / (2 * B_τ)) ^ ((n : ℝ) - K) * G 0 ^ ((n : ℝ) - K) * (1 + ε) ^ K)
              = (A_τ * B_τ ^ K * |F (m - 1) / F m| ^ (m - 1) * |F (m - 1)| * (1 + ε) ^ K) *
                  (B_τ ^ ((n : ℝ) - K) * (1 / (2 * B_τ)) ^ ((n : ℝ) - K)) *
                  G 0 ^ ((n : ℝ) - K) := by ring
            _ = B₀ * (1 / 2 : ℝ) ^ ((n : ℝ) - K) * G 0 ^ ((n : ℝ) - K) := by
                rw [hhalf_eq]
  have hsum_le : |∑ j ∈ Finset.Ico (N + 1) (n + 1), F j * G j ^ ((n : ℝ) - K) * τ j n * x ^ j| ≤
      (n : ℝ) * (B₀ * (1 / 2 : ℝ) ^ ((n : ℝ) - K) * G 0 ^ ((n : ℝ) - K)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm_bound).trans (by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show n + 1 - (N + 1) ≤ n by omega))
        (mul_nonneg (mul_nonneg hB₀_pos.le (Real.rpow_nonneg (by norm_num) _))
          (Real.rpow_pos_of_pos hG0 _).le)))
  calc _ ≤ (B₀ * ((n : ℝ) * (1 / 2 : ℝ) ^ ((n : ℝ) - K))) * G 0 ^ ((n : ℝ) - K) := by
          linarith [show (n : ℝ) * (B₀ * (1 / 2 : ℝ) ^ ((n : ℝ) - K) * G 0 ^ ((n : ℝ) - K)) =
            (B₀ * ((n : ℝ) * (1 / 2 : ℝ) ^ ((n : ℝ) - K))) * G 0 ^ ((n : ℝ) - K) by ring]
    _ ≤ (δ / 2) * G 0 ^ ((n : ℝ) - K) :=
        mul_le_mul_of_nonneg_right hB_lt.le (Real.rpow_pos_of_pos hG0 _).le
private lemma asympJ_endpoints_ne {F G : ℕ → ℝ} {K : ℝ} {j n : ℕ} {ε : ℝ}
    (hFj1 : F (j - 1) ≠ 0) (hFj : F j ≠ 0) (hGj1 : 0 < G (j - 1)) (hGj : 0 < G j) (hε0 : 0 < ε) :
    -(1 - ε) * (F (j - 1) / F j) * (G (j - 1) / G j) ^ ((n : ℝ) - K) ≠
      -(1 + ε) * (F (j - 1) / F j) * (G (j - 1) / G j) ^ ((n : ℝ) - K) := by
  intro heq
  have hdiff : -(1 - ε) * (F (j - 1) / F j) * (G (j - 1) / G j) ^ ((n : ℝ) - K) -
      -(1 + ε) * (F (j - 1) / F j) * (G (j - 1) / G j) ^ ((n : ℝ) - K) =
      2 * ε * (F (j - 1) / F j) * (G (j - 1) / G j) ^ ((n : ℝ) - K) := by ring
  rw [heq, sub_self] at hdiff
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hε0.ne') (div_ne_zero hFj1 hFj))
    (Real.rpow_pos_of_pos (div_pos hGj1 hGj) _).ne') hdiff.symm
private lemma eventually_asympPoly_sign_and_nonzero_outside {F G : ℕ → ℝ} {K : ℝ}
    {τ : ℕ → ℕ → ℝ} (hF : ∀ j, F j ≠ 0) (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2)
    {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hF_lc : ∀ j ≥ m₀, |F (j - 1) * F (j + 1)| ≤ F j ^ 2)
    {A_τ B_τ : ℝ} (hA0 : 0 < A_τ) (hB1 : 1 ≤ B_τ)
    (hτ_bound : ∀ n j, j ≤ n → |τ j n| ≤ A_τ * B_τ ^ n)
    (hτ_lim : ∀ j, Filter.Tendsto (fun n ↦ τ j n) Filter.atTop (nhds 1))
    {m : ℕ} (hm : m₀ ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let R := (1 + ε) * |F (m - 1) / F m| * (G (m - 1) / G m) ^ ((n : ℝ) - K)
      (∀ x ∈ Set.Ioo (-R) R \ ⋃ k ∈ Finset.Icc 1 m, asympIntervalJ F G K k n ε,
        (asympPoly F G K τ n).eval x ≠ 0) ∧
      (∀ k ∈ Finset.Icc 1 m,
        ∃ x ∈ asympIntervalJ F G K k n ε, (asympPoly F G K τ n).eval x = 0) := by
  have hm1 : 1 ≤ m := le_trans hm₀ hm; have hG0 : 0 < G 0 := hG 0
  have hBpos : 0 < B_τ := lt_of_lt_of_le zero_lt_one hB1
  have hlt_mul0 : (1 + ε) * 0 < 1 / (2 * B_τ) * G 0 := by
    rw [mul_zero]; exact mul_pos (div_pos one_pos (mul_pos two_pos hBpos)) hG0
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (((tendsto_logConcave_unimodal_zero hG hG_lc hm1).const_mul (1 + ε)).eventually
      (Iio_mem_nhds hlt_mul0))
  set N : ℕ := max m (N₀ + 1); have hmN : m ≤ N := le_max_left _ _; have hN1 := le_trans hm1 hmN
  have hsmall : (1 + ε) * G (N + 1) * (G (m - 1) / G m) ^ (N + 1) < (1 / (2 * B_τ)) * G 0 := by
    have := hN₀ (N + 1) (by omega); linarith
  obtain ⟨n₀, δ, hδ0, hQ⟩ :=
    exists_truncAsympPoly_allRealSimpleZeros_and_lower_bound (K := K) hF hG hG_lc hτ_lim hε0 hε1 hN1
  have htail := eventually_tail_asympPoly_le (K := K) hF hG hG_lc hm₀ hF_lc hA0 hB1 hτ_bound
    hm hmN hε0 hδ0 hsmall
  have hdisj_far : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ j ∈ Finset.Icc (m + 1) N, ∀ y ∈ asympIntervalJ F G K j n ε,
        (1 + ε) * |F (m - 1) / F m| * (G (m - 1) / G m) ^ ((n : ℝ) - K) < |y| := by
    have hq_lt : G (m - 1) / G m < G m / G (m + 1) := by
      have h1 := strictMono_div_succ hG hG_lc (show m - 1 < m by omega)
      simpa only [show m - 1 + 1 = m by omega] using h1
    have hGm_r : 0 < G (m - 1) / G m := div_pos (hG (m - 1)) (hG m)
    have hGm1_r : 0 < G m / G (m + 1) := div_pos (hG m) (hG (m + 1))
    set B : ℝ := ((1 + ε) / (1 - ε)) * (|F (m - 1) / F m| / |F m / F (m + 1)|)
    have hgap_m1 : ∀ᶠ n : ℕ in Filter.atTop,
        (1 + ε) * |F (m - 1) / F m| * (G (m - 1) / G m) ^ ((n : ℝ) - K) <
          (1 - ε) * |F m / F (m + 1)| * (G m / G (m + 1)) ^ ((n : ℝ) - K) := by
      refine ((tendsto_rpow_nat_sub_atTop ((one_lt_div hGm_r).mpr hq_lt) K).eventually_gt_atTop
        B).mono fun n hn ↦ ?_
      have h1mε : 0 < 1 - ε := by linarith
      have hFm1_pos : 0 < |F m / F (m + 1)| := abs_pos.mpr (div_ne_zero (hF m) (hF (m + 1)))
      rw [Real.div_rpow hGm1_r.le hGm_r.le, lt_div_iff₀ (Real.rpow_pos_of_pos hGm_r _)] at hn
      have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hn h1mε) hFm1_pos
      rw [show B * (G (m - 1) / G m) ^ ((n : ℝ) - K) * (1 - ε) * |F m / F (m + 1)| =
          (1 + ε) * |F (m - 1) / F m| * (G (m - 1) / G m) ^ ((n : ℝ) - K) by
        simp only [B]; field_simp [h1mε.ne', hFm1_pos.ne']] at hmul
      linarith
    have hle_m1 : ∀ᶠ n : ℕ in Filter.atTop,
        ∀ j ∈ Finset.Icc (m + 1) N, ∀ y ∈ asympIntervalJ F G K j n ε,
          (1 - ε) * |F m / F (m + 1)| * (G m / G (m + 1)) ^ ((n : ℝ) - K) ≤ |y| := by
      rw [Finset.eventually_all]; intro j hj
      rcases eq_or_lt_of_le (Finset.mem_Icc.mp hj).1 with rfl | hmj
      · refine Filter.Eventually.of_forall fun n y hyJ ↦ ?_
        have hI := neg_abs_mem_asympIntervalI_of_mem_asympIntervalJ (hF m) (hF (m + 1))
          (hG m) (hG (m + 1)) hyJ
        rw [asympIntervalI_eq_Ioo (K := K) (n := n) (hF m) (hF (m + 1)) (hG m) (hG (m + 1)),
          Set.mem_Ioo] at hI
        simp only [Nat.add_sub_cancel] at hI; linarith [hI.2]
      · refine (eventually_asympIntervalI_lt_of_lt (K := K) hF hG hG_lc (by omega : 1 ≤ m + 1) hmj
          hε0 hε1).mono fun n hn y hyJ ↦ ?_
        set c_m1 : ℝ := -(|F m / F (m + 1)| * (G m / G (m + 1)) ^ ((n : ℝ) - K))
        have hcm1_in : c_m1 ∈ asympIntervalI F G K (m + 1) n ε := by
          rw [asympIntervalI_eq_Ioo (K := K) (n := n) (hF m) (hF (m + 1)) (hG m) (hG (m + 1)),
            Set.mem_Ioo]
          have hscale := mul_pos (abs_pos.mpr (div_ne_zero (hF m) (hF (m + 1))))
            (Real.rpow_pos_of_pos (div_pos (hG m) (hG (m + 1))) ((n : ℝ) - K))
          simp only [c_m1, Nat.add_sub_cancel]; constructor <;> nlinarith
        have hlt := hn (-|y|) (neg_abs_mem_asympIntervalI_of_mem_asympIntervalJ (hF (j - 1)) (hF j)
          (hG (j - 1)) (hG j) hyJ) c_m1 hcm1_in
        have hscale := mul_pos (abs_pos.mpr (div_ne_zero (hF m) (hF (m + 1))))
          (Real.rpow_pos_of_pos (div_pos (hG m) (hG (m + 1))) ((n : ℝ) - K))
        simp only [c_m1] at hlt; nlinarith
    exact (hgap_m1.and hle_m1).mono fun n ⟨h1, h2⟩ j hj y hyJ ↦ lt_of_lt_of_le h1 (h2 j hj y hyJ)
  have hep_le_near : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ k ∈ Finset.Icc 1 (m - 1),
        (1 + ε) * |F (k - 1) / F k| * (G (k - 1) / G k) ^ ((n : ℝ) - K) ≤
          (1 + ε) * |F (m - 1) / F m| * (G (m - 1) / G m) ^ ((n : ℝ) - K) := by
    rw [Finset.eventually_all]; intro k hk; have hk_b := Finset.mem_Icc.mp hk
    have hq_lt : G (k - 1) / G k < G (m - 1) / G m := by
      have h1 := strictMono_div_succ hG hG_lc (show k - 1 < m - 1 by omega)
      simpa only [show k - 1 + 1 = k by omega, show m - 1 + 1 = m by omega] using h1
    have hGk : 0 < G (k - 1) / G k := div_pos (hG (k - 1)) (hG k)
    have hGm : 0 < G (m - 1) / G m := div_pos (hG (m - 1)) (hG m)
    set B : ℝ := |F (k - 1) / F k| / |F (m - 1) / F m|
    refine ((tendsto_rpow_nat_sub_atTop ((one_lt_div hGk).mpr hq_lt) K).eventually_gt_atTop B).mono
      fun n hn ↦ ?_
    have hFm_pos : 0 < |F (m - 1) / F m| := abs_pos.mpr (div_ne_zero (hF (m - 1)) (hF m))
    rw [Real.div_rpow hGm.le hGk.le, lt_div_iff₀ (Real.rpow_pos_of_pos hGk _)] at hn
    have hmul := mul_lt_mul_of_pos_right hn hFm_pos
    rw [show B * (G (k - 1) / G k) ^ ((n : ℝ) - K) * |F (m - 1) / F m| =
      |F (k - 1) / F k| * (G (k - 1) / G k) ^ ((n : ℝ) - K) by
        simp only [B]; field_simp [hFm_pos.ne']] at hmul
    calc (1 + ε) * |F (k - 1) / F k| * (G (k - 1) / G k) ^ ((n : ℝ) - K)
        = (1 + ε) * (|F (k - 1) / F k| * (G (k - 1) / G k) ^ ((n : ℝ) - K)) := by ring
      _ ≤ (1 + ε) * ((G (m - 1) / G m) ^ ((n : ℝ) - K) * |F (m - 1) / F m|) :=
          mul_le_mul_of_nonneg_left hmul.le (by linarith)
      _ = (1 + ε) * |F (m - 1) / F m| * (G (m - 1) / G m) ^ ((n : ℝ) - K) := by ring
  refine (htail.and (hdisj_far.and (hep_le_near.and
    ((eventually_asympIntervalJ_pairwiseDisjoint (K := K) hF hG hG_lc hε0 hε1 (N := N)).and
      (Filter.eventually_ge_atTop n₀))))).mono
    fun n ⟨htail_n, hfar_n, hle_n, hdisjJ_n, hn0⟩ ↦ ?_
  dsimp only; obtain ⟨_, hQ_uniq, hQ_low⟩ := hQ n hn0
  set R : ℝ := (1 + ε) * |F (m - 1) / F m| * (G (m - 1) / G m) ^ ((n : ℝ) - K)
  set Q := truncAsympPoly F G K τ n N; set P := asympPoly F G K τ n
  have hP_nonzero : ∀ x ∈ Set.Ioo (-R) R \ ⋃ k ∈ Finset.Icc 1 m, asympIntervalJ F G K k n ε,
      P.eval x ≠ 0 := by
    intro x ⟨hx_Ioo, hx_not_m⟩ hz
    have hnot_N : x ∉ ⋃ j ∈ Finset.Icc 1 N, asympIntervalJ F G K j n ε := by
      rw [Set.mem_iUnion₂]; rintro ⟨j, hj, hxj⟩; have hj_b := Finset.mem_Icc.mp hj
      by_cases hjm : j ≤ m
      · exact hx_not_m (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj_b.1, hjm⟩, hxj⟩)
      · have := hfar_n j (Finset.mem_Icc.mpr ⟨by omega, hj_b.2⟩) x hxj; linarith [abs_lt.mpr hx_Ioo]
    have hQ_ge := hQ_low x hnot_N; have hR_le := htail_n x (abs_lt.mpr hx_Ioo).le
    have hdiff_eq : P.eval x = Q.eval x + (P - Q).eval x := by simp
    rw [hz] at hdiff_eq
    have := congrArg abs (eq_neg_of_add_eq_zero_left hdiff_eq.symm); rw [abs_neg] at this
    linarith [mul_pos hδ0 (Real.rpow_pos_of_pos hG0 ((n : ℝ) - K))]
  refine ⟨hP_nonzero, fun k hk ↦ ?_⟩
  have hk_b := Finset.mem_Icc.mp hk
  have hkN : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hk_b.1, le_trans hk_b.2 hmN⟩
  let ep (s : ℝ) : ℝ := -(1 + s * ε) * (F (k - 1) / F k) * (G (k - 1) / G k) ^ ((n : ℝ) - K)
  have hJ_eq := asympIntervalJ_eq_Ioo_endpoints (K := K) (n := n)
    (hF (k - 1)) (hF k) (hG (k - 1)) (hG k) hε0
  dsimp only at hJ_eq
  have he1 : ep (-1) = -(1 - ε) * (F (k - 1) / F k) * (G (k - 1) / G k) ^ ((n : ℝ) - K) := by
    simp only [ep]; ring
  have he2 : ep 1 = -(1 + ε) * (F (k - 1) / F k) * (G (k - 1) / G k) ^ ((n : ℝ) - K) := by
    simp only [ep]; ring
  have hep_ne : ep (-1) ≠ ep 1 := by
    rw [he1, he2]; exact asympJ_endpoints_ne (hF (k - 1)) (hF k) (hG (k - 1)) (hG k) hε0
  have hep_not_in_N : ∀ s ∈ ({-1, 1} : Finset ℝ),
      ep s ∉ ⋃ j ∈ Finset.Icc 1 N, asympIntervalJ F G K j n ε := by
    intro s hs hin; rw [Set.mem_iUnion₂] at hin; obtain ⟨j, hj, hep_j⟩ := hin
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    by_cases hjk : j = k
    · subst hjk; rw [hJ_eq, ← he1, ← he2, Set.mem_Ioo] at hep_j
      rcases le_total (ep (-1)) (ep 1) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hep_j; rcases hs with rfl | rfl <;> linarith
      · rw [min_eq_right hle, max_eq_left hle] at hep_j; rcases hs with rfl | rfl <;> linarith
    · have hdisj_jk : Disjoint (Set.Ioo (min (ep (-1)) (ep 1)) (max (ep (-1)) (ep 1)))
          (asympIntervalJ F G K j n ε) := by
        rw [← he1, ← he2] at hJ_eq; rw [← hJ_eq]; exact hdisjJ_n hkN hj (Ne.symm hjk)
      have heq_j := asympIntervalJ_eq_Ioo_endpoints (K := K) (n := n)
        (hF (j - 1)) (hF j) (hG (j - 1)) (hG j) hε0
      dsimp only at heq_j; rw [heq_j] at hdisj_jk hep_j
      rcases disjoint_Ioo_le_or_le (min_lt_max.mpr hep_ne)
        (min_lt_max.mpr (asympJ_endpoints_ne (hF (j - 1)) (hF j) (hG (j - 1)) (hG j) hε0))
        hdisj_jk with hord | hord <;> rw [Set.mem_Ioo] at hep_j <;>
        rcases hs with rfl | rfl <;>
        linarith [min_le_left (ep (-1)) (ep 1), min_le_right (ep (-1)) (ep 1),
          le_max_left (ep (-1)) (ep 1), le_max_right (ep (-1)) (ep 1)]
  have hep_le_R : ∀ s ∈ ({-1, 1} : Finset ℝ), |ep s| ≤ R := by
    intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    have h1se : |1 + s * ε| ≤ 1 + ε := by
      rcases hs with rfl | rfl
      · rw [show 1 + -1 * ε = 1 - ε by ring, abs_of_pos (by linarith)]; linarith
      · rw [show 1 + 1 * ε = 1 + ε by ring, abs_of_pos (by linarith)]
    have hbound_k : |ep s| ≤ (1 + ε) * |F (k - 1) / F k| * (G (k - 1) / G k) ^ ((n : ℝ) - K) := by
      simp only [ep, abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos
        (div_pos (hG (k - 1)) (hG k)) _)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1se (abs_nonneg _))
        (Real.rpow_pos_of_pos (div_pos (hG (k - 1)) (hG k)) _).le
    exact (eq_or_lt_of_le hk_b.2).elim (fun h ↦ by subst h; exact hbound_k) fun hkm ↦
      le_trans hbound_k (hle_n k (Finset.mem_Icc.mpr ⟨hk_b.1, by omega⟩))
  have hsame_sign : ∀ s ∈ ({-1, 1} : Finset ℝ), 0 < Q.eval (ep s) * P.eval (ep s) := by
    intro s hs; have hQ_ge := hQ_low (ep s) (hep_not_in_N s hs)
    have hR_le := htail_n (ep s) (hep_le_R s hs)
    have hG0r : 0 < G 0 ^ ((n : ℝ) - K) := Real.rpow_pos_of_pos hG0 _
    rw [show P.eval (ep s) = Q.eval (ep s) + (P - Q).eval (ep s) by simp]
    have hpos_Q : 0 < |Q.eval (ep s)| := lt_of_lt_of_le (mul_pos hδ0 hG0r) hQ_ge
    have hR_lt_Q : |(P - Q).eval (ep s)| < |Q.eval (ep s)| := by linarith [mul_pos hδ0 hG0r]
    rw [abs_lt] at hR_lt_Q
    rcases lt_or_gt_of_ne (abs_pos.mp hpos_Q) with hQn | hQp
    · rw [abs_of_neg hQn] at hR_lt_Q; nlinarith
    · rw [abs_of_pos hQp] at hR_lt_Q; nlinarith
  have hQ_opp : Q.eval (ep (-1)) * Q.eval (ep 1) < 0 := by
    obtain ⟨z₀, ⟨hz₀_mem, hz₀_eval⟩, hz₀_uniq⟩ := hQ_uniq k hkN
    rw [hJ_eq, ← he1, ← he2, Set.mem_Ioo] at hz₀_mem
    have hQ0 : Q ≠ 0 := (hQ n hn0).1.1; have hQsp : Q.Splits := (hQ n hn0).1.2.1
    have hQnd : Q.roots.Nodup := (hQ n hn0).1.2.2
    have hQ_ne1 : Q.eval (ep (-1)) ≠ 0 := fun h ↦ by
      have h1 := hsame_sign (-1) (by simp); simp [h] at h1
    have hQ_ne2 : Q.eval (ep 1) ≠ 0 := fun h ↦ by
      have h1 := hsame_sign 1 (by simp); simp [h] at h1
    have hfactor : ∀ x : ℝ,
        Q.eval x = (x - z₀) * (Q.roots.erase z₀ |>.map fun r ↦ x - r).prod * Q.leadingCoeff := by
      intro x
      conv_lhs => rw [hQsp.eq_prod_roots, ← Multiset.cons_erase ((mem_roots hQ0).mpr hz₀_eval)]
      rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Multiset.map_cons,
        Multiset.prod_cons]
      simp only [Function.comp_apply, eval_sub, eval_X, eval_C]; ring
    have hrest_same : 0 < (Q.roots.erase z₀ |>.map fun r ↦ ep (-1) - r).prod *
        (Q.roots.erase z₀ |>.map fun r ↦ ep 1 - r).prod := by
      have hpair_prod : ∀ r ∈ Q.roots.erase z₀, 0 < (ep (-1) - r) * (ep 1 - r) := by
        intro r hr; have hr_in := Multiset.mem_of_mem_erase hr
        rcases lt_or_ge r (min (ep (-1)) (ep 1)) with hlt | hge
        · exact mul_pos (by linarith [min_le_left (ep (-1)) (ep 1)])
            (by linarith [min_le_right (ep (-1)) (ep 1)])
        · have hgt : max (ep (-1)) (ep 1) < r := by
            by_contra hle; push Not at hle
            have hr_ne : r ≠ z₀ := by
              rintro rfl
              have h1 : (Q.roots.erase r).count r = Q.roots.count r - 1 :=
                Multiset.count_erase_self r Q.roots
              have h2 : Q.roots.count r ≤ 1 := Multiset.nodup_iff_count_le_one.mp hQnd r
              have h3 : 0 < (Q.roots.erase r).count r := Multiset.count_pos.mpr hr
              omega
            have hr_ioo : r ∈ asympIntervalJ F G K k n ε := by
              rw [hJ_eq, ← he1, ← he2, Set.mem_Ioo]
              refine ⟨lt_of_le_of_ne hge ?_, lt_of_le_of_ne hle ?_⟩
              · rcases le_total (ep (-1)) (ep 1) with h | h
                · rw [min_eq_left h]; exact fun e ↦ hQ_ne1 (e ▸ (mem_roots hQ0).mp hr_in)
                · rw [min_eq_right h]; exact fun e ↦ hQ_ne2 (e ▸ (mem_roots hQ0).mp hr_in)
              · rcases le_total (ep (-1)) (ep 1) with h | h
                · rw [max_eq_right h]; exact fun e ↦ hQ_ne2 (e ▸ (mem_roots hQ0).mp hr_in)
                · rw [max_eq_left h]; exact fun e ↦ hQ_ne1 (e ▸ (mem_roots hQ0).mp hr_in)
            exact hr_ne (hz₀_uniq r ⟨hr_ioo, (mem_roots hQ0).mp hr_in⟩)
          exact mul_pos_of_neg_of_neg (by linarith [le_max_left (ep (-1)) (ep 1)])
            (by linarith [le_max_right (ep (-1)) (ep 1)])
      suffices hgen : ∀ S : Multiset ℝ, (∀ r ∈ S, 0 < (ep (-1) - r) * (ep 1 - r)) →
          0 < (S.map fun r ↦ ep (-1) - r).prod * (S.map fun r ↦ ep 1 - r).prod from
        hgen _ hpair_prod
      intro S hS; induction S using Multiset.induction_on with
      | empty => simp
      | cons r s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons]
        have h1 := hS r (Multiset.mem_cons_self r s)
        have h2 := ih fun w hw ↦ hS w (Multiset.mem_cons_of_mem hw)
        calc _ = ((ep (-1) - r) * (ep 1 - r)) * ((Multiset.map (fun x ↦ ep (-1) - x) s).prod *
              (Multiset.map (fun x ↦ ep 1 - x) s).prod) := by ring
          _ > 0 := mul_pos h1 h2
    have hz_opp : (ep (-1) - z₀) * (ep 1 - z₀) < 0 := by
      rcases le_total (ep (-1)) (ep 1) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hz₀_mem; nlinarith [hz₀_mem.1, hz₀_mem.2]
      · rw [min_eq_right hle, max_eq_left hle] at hz₀_mem; nlinarith [hz₀_mem.1, hz₀_mem.2]
    rw [hfactor (ep (-1)), hfactor (ep 1)]
    calc _ = ((ep (-1) - z₀) * (ep 1 - z₀)) *
          ((Multiset.map (fun r ↦ ep (-1) - r) (Q.roots.erase z₀)).prod *
            (Multiset.map (fun r ↦ ep 1 - r) (Q.roots.erase z₀)).prod) *
          Q.leadingCoeff ^ 2 := by ring
      _ < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hz_opp hrest_same)
          (sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hQ0))
  have hP_opp : P.eval (ep (-1)) * P.eval (ep 1) < 0 := by
    have hs1 := hsame_sign (-1) (by simp); have hs2 := hsame_sign 1 (by simp)
    rcases lt_or_gt_of_ne (fun h : Q.eval (ep (-1)) = 0 ↦ by simp [h] at hs1) with hQn | hQp <;>
      nlinarith
  rw [hJ_eq, ← he1, ← he2]
  rcases le_total (ep (-1)) (ep 1) with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]
    exact exists_root_Ioo_of_eval_mul_lt_zero P (lt_of_le_of_ne hle hep_ne) hP_opp
  · rw [min_eq_right hle, max_eq_left hle]
    exact exists_root_Ioo_of_eval_mul_lt_zero P (lt_of_le_of_ne hle hep_ne.symm)
      (mul_comm (P.eval (ep (-1))) (P.eval (ep 1)) ▸ hP_opp)
private lemma deriv_asymp_scale_eq {F G : ℕ → ℝ} (hG : ∀ j, 0 < G j) (K : ℝ)
    {k n : ℕ} (hk : 1 ≤ k) (hn1 : 1 ≤ n) :
    let F' : ℕ → ℝ := fun j ↦ F (j + 1) * ((j : ℝ) + 1) * G (j + 1)
    let G' : ℕ → ℝ := fun j ↦ G (j + 1)
    |F' (k - 1) / F' k| * (G' (k - 1) / G' k) ^ (((n - 1 : ℕ) : ℝ) - K) =
      |F k / F (k + 1)| * ((k : ℝ) / ((k : ℝ) + 1)) * (G k / G (k + 1)) ^ ((n : ℝ) - K) := by
  dsimp only; have hsub : k - 1 + 1 = k := by omega
  have hnat : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hsub
  have hexp : (((n - 1 : ℕ) : ℝ) - K) + 1 = (n : ℝ) - K := by rw [Nat.cast_sub hn1]; simp; ring
  have hG_pos := div_pos (hG k) (hG (k + 1))
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [hsub, hnat]
  rw [show F k * (k : ℝ) * G k / (F (k + 1) * ((k : ℝ) + 1) * G (k + 1)) =
      (F k / F (k + 1)) * ((k : ℝ) / ((k : ℝ) + 1)) * (G k / G (k + 1)) by field_simp,
    abs_mul, abs_mul, abs_of_pos (div_pos hk_pos (by linarith)), abs_of_pos hG_pos]
  rw [← hexp, Real.rpow_add_one hG_pos.ne']; ring
private lemma eventually_asympPoly_simple_zeros_in_intervals_aux {F G : ℕ → ℝ} {K : ℝ}
    {τ : ℕ → ℕ → ℝ} (hF : ∀ j, F j ≠ 0) (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2)
    {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hF_lc : ∀ j ≥ m₀, |F (j - 1) * F (j + 1)| ≤ F j ^ 2)
    {A_τ B_τ : ℝ} (hA0 : 0 < A_τ) (hB1 : 1 ≤ B_τ)
    (hτ_bound : ∀ n j, j ≤ n → |τ j n| ≤ A_τ * B_τ ^ n)
    (hτ_lim : ∀ j, Filter.Tendsto (fun n ↦ τ j n) Filter.atTop (nhds 1))
    {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1 / (2 * (max m m₀ : ℝ) + 1)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∀ k ∈ Finset.Icc 1 m,
        ∃! z ∈ asympIntervalJ F G K k n ε,
          (asympPoly F G K τ n).eval z = 0 ∧ (asympPoly F G K τ n).rootMultiplicity z = 1) ∧
      (∀ k ∈ Finset.Icc 1 m,
        zetaAbsAsc (asympPoly F G K τ n) k ∈ asympIntervalJ F G K k n ε) := by
  set m' : ℕ := max m m₀; have hm'0 : m₀ ≤ m' := le_max_right _ _
  have hm'1 : 1 ≤ m' := le_trans hm₀ hm'0
  have hε'_small : ε < 1 / (2 * (m' : ℝ) + 1) := by simpa only [m', Nat.cast_max] using hε1
  have hε'1 : ε < 1 := lt_trans hε'_small (by
    rw [div_lt_one (by positivity)]; linarith [show (1 : ℝ) ≤ m' by exact_mod_cast hm'1])
  let F' : ℕ → ℝ := fun j ↦ F (j + 1) * ((j : ℝ) + 1) * G (j + 1)
  let G' : ℕ → ℝ := fun j ↦ G (j + 1)
  have hF' : ∀ j, F' j ≠ 0 := fun j ↦ mul_ne_zero (mul_ne_zero (hF _) (by positivity)) (hG _).ne'
  have hG' := fun j ↦ hG (j + 1)
  have hG'_lc : ∀ j ≥ 1, G' (j - 1) * G' (j + 1) < G' j ^ 2 := fun j hj ↦ by
    have hlc := hG_lc (j + 1) (by omega)
    simpa only [G', Nat.add_sub_cancel, show j - 1 + 1 = j by omega] using hlc
  have hF'_lc : ∀ j ≥ m₀, |F' (j - 1) * F' (j + 1)| ≤ F' j ^ 2 := by
    intro j hj; have hj1 : 1 ≤ j := le_trans hm₀ hj; have hsub : j - 1 + 1 = j := by omega
    have hFlc := hF_lc (j + 1) (by omega); simp only [Nat.add_sub_cancel] at hFlc
    have hGlc := hG_lc (j + 1) (by omega); simp only [Nat.add_sub_cancel] at hGlc
    simp only [F', hsub, show ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) by exact_mod_cast hsub]
    rw [show |F j * (j : ℝ) * G j * (F (j + 2) * ((j + 1 : ℕ) + 1 : ℝ) * G (j + 2))| =
        |F j * F (j + 2)| * ((j : ℝ) * ((j : ℝ) + 2)) * (G j * G (j + 2)) by
          rw [show F j * (j : ℝ) * G j * (F (j + 2) * ((j + 1 : ℕ) + 1 : ℝ) * G (j + 2)) =
            (F j * F (j + 2)) * ((j : ℝ) * ((j + 1 : ℕ) + 1 : ℝ)) * (G j * G (j + 2)) by ring,
            abs_mul, abs_mul,
            abs_of_nonneg (show (0 : ℝ) ≤ (j : ℝ) * ((j + 1 : ℕ) + 1 : ℝ) by positivity),
            abs_of_pos (mul_pos (hG j) (hG (j + 2)))]; simp only [Nat.cast_add, Nat.cast_one]; ring,
      show (F (j + 1) * ((j : ℝ) + 1) * G (j + 1)) ^ 2 =
        F (j + 1) ^ 2 * ((j : ℝ) + 1) ^ 2 * G (j + 1) ^ 2 by ring]
    exact mul_le_mul (mul_le_mul hFlc (by nlinarith : (j : ℝ) * ((j : ℝ) + 2) ≤ ((j : ℝ) + 1) ^ 2)
      (by positivity) (sq_nonneg _)) hGlc.le (mul_pos (hG j) (hG (j + 2))).le (by positivity)
  have hP := eventually_asympPoly_sign_and_nonzero_outside (K := K) hF hG hG_lc hm₀ hF_lc
    hA0 hB1 hτ_bound hτ_lim hm'0 hε0 hε'1
  have hBpos : 0 < B_τ := lt_of_lt_of_le zero_lt_one hB1
  have hP' := (tendsto_sub_atTop_nat 1).eventually
    (eventually_asympPoly_sign_and_nonzero_outside (K := K) hF' hG' hG'_lc hm₀ hF'_lc
      (mul_pos hA0 hBpos) hB1
      (fun n' j hj ↦ (hτ_bound (n' + 1) (j + 1) (by omega)).trans_eq
        (by rw [pow_succ', ← mul_assoc]))
      (fun j ↦ (hτ_lim (j + 1)).comp (tendsto_add_atTop_nat 1)) hm'0 hε0 hε'1)
  have hI'_lt_I : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ k ∈ Finset.Icc 1 m',
        ∀ x ∈ asympIntervalI' F G K k n ε, ∀ y ∈ asympIntervalI F G K k n ε, x < y := by
    have hε_half : ε < 1 / 2 := lt_of_lt_of_le hε'_small (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [show (1 : ℝ) ≤ m' by exact_mod_cast hm'1])
    rw [Finset.eventually_all]; intro k hk
    obtain ⟨n₀, hn₀⟩ := eventually_asympIntervalI'_lt_asympIntervalI (K := K) hF hG hG_lc
      (Finset.mem_Icc.mp hk).1 (by norm_num : (1 / 2 : ℝ) < 1)
    exact (Filter.eventually_gt_atTop n₀).mono fun n hn x hx y hy ↦
      (hn₀ n hn ε hε0 hε_half).2 x hx y hy
  have hI_lt_of_lt : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ a ∈ Finset.Icc 1 m', ∀ b ∈ Finset.Icc 1 m', a < b →
        ∀ x ∈ asympIntervalI F G K b n ε, ∀ y ∈ asympIntervalI F G K a n ε, x < y := by
    rw [Finset.eventually_all]; intro a ha; rw [Finset.eventually_all]; intro b _
    by_cases hab : a < b
    · exact (eventually_asympIntervalI_lt_of_lt (K := K) hF hG hG_lc (Finset.mem_Icc.mp ha).1 hab
        hε0 hε'1).mono fun n hn _ x hx y hy ↦ hn x hx y hy
    · exact Filter.Eventually.of_forall fun _ hlt ↦ absurd hlt hab
  have hI_nonempty : ∀ k ∈ Finset.Icc 1 m', ∀ n, (asympIntervalI F G K k n ε).Nonempty := by
    intro k _ n; refine ⟨-(|F (k - 1) / F k| * (G (k - 1) / G k) ^ ((n : ℝ) - K)), ?_⟩
    rw [asympIntervalI_eq_Ioo (K := K) (n := n) (hF (k - 1)) (hF k) (hG (k - 1)) (hG k),
      Set.mem_Ioo]
    have hscale := mul_pos (abs_pos.mpr (div_ne_zero (hF (k - 1)) (hF k)))
      (Real.rpow_pos_of_pos (div_pos (hG (k - 1)) (hG k)) ((n : ℝ) - K))
    constructor <;> nlinarith
  have hI_chain : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ k ∈ Finset.Icc 1 m', ∀ j ∈ Finset.Icc 1 m',
        (k < j → ∀ x ∈ asympIntervalI F G K j n ε, ∀ y ∈ asympIntervalI' F G K k n ε, x < y) ∧
        (j ≤ k → ∀ x ∈ asympIntervalI' F G K k n ε, ∀ y ∈ asympIntervalI F G K j n ε, x < y) := by
    refine (hI'_lt_I.and hI_lt_of_lt).mono fun n ⟨h_same, h_lt⟩ k hk j hj ↦ ?_
    have hk_b := Finset.mem_Icc.mp hk; have hj_b := Finset.mem_Icc.mp hj
    have hε'_k : ε < 1 / (2 * (k : ℝ) + 1) :=
      lt_of_lt_of_le hε'_small (by gcongr; exact_mod_cast hk_b.2)
    refine ⟨fun hkj x hx y hy ↦ ?_, fun hjk x hx y hy ↦ ?_⟩
    · rcases eq_or_lt_of_le (show k + 1 ≤ j by omega) with rfl | hlt
      · exact (asympIntervalI_succ_lt_asympIntervalI' hF hG hk_b.1 hε0 hε'_k).2 x hx y hy
      · obtain ⟨w, hw⟩ := hI_nonempty (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) n
        exact lt_trans (h_lt (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) j hj hlt x hx w hw)
          ((asympIntervalI_succ_lt_asympIntervalI' hF hG hk_b.1 hε0 hε'_k).2 w hw y hy)
    · rcases eq_or_lt_of_le hjk with hjk_eq | hlt
      · rw [hjk_eq] at hy; exact h_same k hk x hx y hy
      · obtain ⟨w, hw⟩ := hI_nonempty k hk n
        exact lt_trans (h_same k hk x hx w hw) (h_lt j hj k hk hlt w hw y hy)
  refine (hP.and (hP'.and (hI_chain.and (hI_lt_of_lt.and (Filter.eventually_ge_atTop 1))))).mono
    fun n ⟨⟨hP_nz, hP_ex⟩, ⟨hP'_nz, _⟩, hchain, hI_lt_n, hn1⟩ ↦ ?_
  set P : ℝ[X] := asympPoly F G K τ n
  have hP0 : P ≠ 0 := by
    intro hz
    have hR0 : 0 < (1 + ε) * |F (m' - 1) / F m'| * (G (m' - 1) / G m') ^ ((n : ℝ) - K) :=
      mul_pos (mul_pos (by linarith) (abs_pos.mpr (div_ne_zero (hF (m' - 1)) (hF m'))))
        (Real.rpow_pos_of_pos (div_pos (hG (m' - 1)) (hG m')) _)
    refine hP_nz 0 ⟨⟨by linarith, by linarith⟩, ?_⟩ (by simp [P, hz])
    rw [Set.mem_iUnion₂]; rintro ⟨k, _, h0J⟩
    rw [asympIntervalJ_def, Set.mem_ofPred_eq, zero_div, zero_sub, abs_neg, abs_one] at h0J
    linarith
  have hP'_not_in_J : ∀ j ∈ Finset.Icc 1 m',
      ∀ x ∈ asympIntervalJ F G K j n ε, P.derivative.eval x ≠ 0 := by
    intro j hj x hxJ; have hj_b := Finset.mem_Icc.mp hj
    have hx_in_R' : x ∈ Set.Ioo
        (-((1 + ε) * |F' (m' - 1) / F' m'| * (G' (m' - 1) / G' m') ^ (((n - 1 : ℕ) : ℝ) - K)))
        ((1 + ε) * |F' (m' - 1) / F' m'| * (G' (m' - 1) / G' m') ^ (((n - 1 : ℕ) : ℝ) - K)) := by
      have hR'_eq : (1 + ε) * |F' (m' - 1) / F' m'| *
          (G' (m' - 1) / G' m') ^ (((n - 1 : ℕ) : ℝ) - K) =
          (1 + ε) * |F m' / F (m' + 1)| * ((m' : ℝ) / ((m' : ℝ) + 1)) *
            (G m' / G (m' + 1)) ^ ((n : ℝ) - K) := by
        have h1 := deriv_asymp_scale_eq (F := F) hG K hm'1 hn1
        dsimp only at h1; rw [mul_assoc, h1]; ring
      set S' : ℝ := |F m' / F (m' + 1)| * ((m' : ℝ) / ((m' : ℝ) + 1)) *
        (G m' / G (m' + 1)) ^ ((n : ℝ) - K)
      have hS'_pos : 0 < S' := mul_pos (mul_pos (abs_pos.mpr (div_ne_zero (hF m') (hF (m' + 1))))
        (div_pos (by positivity) (by positivity)))
        (Real.rpow_pos_of_pos (div_pos (hG m') (hG (m' + 1))) _)
      have hlt_I' := (hchain m' (Finset.mem_Icc.mpr ⟨hm'1, le_refl m'⟩) j hj).2 hj_b.2
        (-S') (by
          rw [asympIntervalI'_eq_Ioo hm'1 (hF m') (hF (m' + 1)) (hG m') (hG (m' + 1)), Set.mem_Ioo]
          exact ⟨by dsimp only [S']; nlinarith, by dsimp only [S']; nlinarith⟩)
        (-|x|) (neg_abs_mem_asympIntervalI_of_mem_asympIntervalJ (hF (j - 1)) (hF j)
          (hG (j - 1)) (hG j) hxJ)
      rw [Set.mem_Ioo, hR'_eq]
      exact ⟨by dsimp only [S'] at hlt_I'; nlinarith [neg_le_abs x],
        by dsimp only [S'] at hlt_I'; nlinarith [le_abs_self x]⟩
    have hx_not_J' : x ∉ ⋃ k ∈ Finset.Icc 1 m', asympIntervalJ F' G' K k (n - 1) ε := by
      rw [Set.mem_iUnion₂]; rintro ⟨k, hk, hxkJ'⟩; have hk_b := Finset.mem_Icc.mp hk
      have hxI' : -|x| ∈ asympIntervalI' F G K k n ε := by
        rw [mem_asympIntervalJ_iff (hF' (k - 1)) (hF' k) (hG' (k - 1)) (hG' k)] at hxkJ'
        rw [asympIntervalI'_eq_Ioo hk_b.1 (hF k) (hF (k + 1)) (hG k) (hG (k + 1)), Set.mem_Ioo]
        set z' : ℝ := -(F' (k - 1) / F' k) * (G' (k - 1) / G' k) ^ (((n - 1 : ℕ) : ℝ) - K)
        have hz'_abs : |z'| = |F k / F (k + 1)| * ((k : ℝ) / ((k : ℝ) + 1)) *
            (G k / G (k + 1)) ^ ((n : ℝ) - K) := by
          rw [show |z'| = |F' (k - 1) / F' k| * (G' (k - 1) / G' k) ^ (((n - 1 : ℕ) : ℝ) - K) by
            dsimp only [z']; rw [abs_mul, abs_neg,
              abs_of_pos (Real.rpow_pos_of_pos (div_pos (hG' (k - 1)) (hG' k)) _)]]
          exact deriv_asymp_scale_eq (F := F) hG K hk_b.1 hn1
        have h1 := abs_sub_abs_le_abs_sub z' x; rw [abs_sub_comm] at h1
        have h2 := abs_sub_abs_le_abs_sub x z'
        have hz'_eq : |F' (k - 1) / F' k| * (G' (k - 1) / G' k) ^ (((n - 1 : ℕ) : ℝ) - K) =
            |z'| := by
          dsimp only [z']
          rw [abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos (div_pos (hG' (k - 1)) (hG' k)) _)]
        simp only [mul_assoc] at hz'_abs ⊢; rw [hz'_eq] at hxkJ'; rw [← hz'_abs]
        exact ⟨by linarith, by linarith⟩
      have hxI_j := neg_abs_mem_asympIntervalI_of_mem_asympIntervalJ (hF (j - 1)) (hF j)
        (hG (j - 1)) (hG j) hxJ
      by_cases hkj : k < j
      · exact lt_irrefl _ ((hchain k hk j hj).1 hkj (-|x|) hxI_j (-|x|) hxI')
      · exact lt_irrefl _ ((hchain k hk j hj).2 (by omega) (-|x|) hxI' (-|x|) hxI_j)
    rw [derivative_asympPoly F G hG K τ hn1]; exact hP'_nz x ⟨hx_in_R', hx_not_J'⟩
  have hmult_one : ∀ j ∈ Finset.Icc 1 m', ∀ y ∈ asympIntervalJ F G K j n ε,
      P.eval y = 0 → P.rootMultiplicity y = 1 := by
    intro j hj y hyJ hy_eval
    refine le_antisymm ?_ (Nat.succ_le_of_lt ((rootMultiplicity_pos hP0).mpr hy_eval))
    by_contra hge2; push Not at hge2
    obtain ⟨q, hq⟩ := dvd_trans (pow_dvd_pow _ hge2) (pow_rootMultiplicity_dvd P y)
    exact hP'_not_in_J j hj y hyJ (by
      rw [hq, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C]; simp)
  have huniq_m' : ∀ j ∈ Finset.Icc 1 m',
      ∃! z ∈ asympIntervalJ F G K j n ε, P.eval z = 0 ∧ P.rootMultiplicity z = 1 := by
    intro j hj; obtain ⟨z₀, hz₀J, hz₀_eval⟩ := hP_ex j hj
    refine ⟨z₀, ⟨hz₀J, hz₀_eval, hmult_one j hj z₀ hz₀J hz₀_eval⟩, fun y ⟨hyJ, hy_eval, _⟩ ↦ ?_⟩
    by_contra hne
    have hJ_eq := asympIntervalJ_eq_Ioo_endpoints (K := K) (n := n)
      (hF (j - 1)) (hF j) (hG (j - 1)) (hG j) hε0
    dsimp only at hJ_eq; rw [hJ_eq, Set.mem_Ioo] at hz₀J hyJ
    have hroll : ∀ {a b : ℝ}, a < b → P.eval a = P.eval b →
        (∃ l u, l < a ∧ b < u ∧ Set.Ioo l u = asympIntervalJ F G K j n ε) → False := by
      rintro a b hab heq ⟨l, u, hla, hbu, hlu⟩
      obtain ⟨c, hcIoo, hc_der⟩ := exists_hasDerivAt_eq_zero hab P.continuous.continuousOn heq
        fun x _ ↦ P.hasDerivAt x
      exact hP'_not_in_J j hj c (hlu ▸ ⟨by linarith [hcIoo.1], by linarith [hcIoo.2]⟩) hc_der
    exact (lt_or_gt_of_ne hne).elim
      (fun h ↦ hroll h (hy_eval.trans hz₀_eval.symm) ⟨_, _, hyJ.1, hz₀J.2, hJ_eq.symm⟩)
      (fun h ↦ hroll h (hz₀_eval.trans hy_eval.symm) ⟨_, _, hz₀J.1, hyJ.2, hJ_eq.symm⟩)
  choose z hz_prop hz_uniq using fun j (hj : j ∈ Finset.Icc 1 m') ↦ huniq_m' j hj
  set zFn : ℕ → ℝ := fun k ↦ if hk : k ∈ Finset.Icc 1 m' then z k hk else 0
  have hz_mono' : ∀ k ∈ Finset.Icc 1 (m' - 1), |zFn k| < |zFn (k + 1)| := fun k hk ↦ by
    have hk_b := Finset.mem_Icc.mp hk
    have hk1 : k ∈ Finset.Icc 1 m' := Finset.mem_Icc.mpr ⟨hk_b.1, by omega⟩
    have hk2 : k + 1 ∈ Finset.Icc 1 m' := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simp only [zFn, hk1, hk2, ↓reduceDIte]
    have hlt := hI_lt_n k hk1 (k + 1) hk2 (by omega)
      (-|z (k + 1) hk2|) (neg_abs_mem_asympIntervalI_of_mem_asympIntervalJ
        (hF k) (hF (k + 1)) (hG k) (hG (k + 1)) (hz_prop (k + 1) hk2).1)
      (-|z k hk1|) (neg_abs_mem_asympIntervalI_of_mem_asympIntervalJ
        (hF (k - 1)) (hF k) (hG (k - 1)) (hG k) (hz_prop k hk1).1)
    linarith
  have hz_gap' : ∀ r ∈ P.roots, (∃ k ∈ Finset.Icc 1 m', r = zFn k) ∨ |zFn m'| < |r| := by
    intro r hr; have hr_eval := (mem_roots hP0).mp hr
    have hm'_mem : m' ∈ Finset.Icc 1 m' := Finset.mem_Icc.mpr ⟨hm'1, le_refl m'⟩
    by_cases hr_in : ∃ k ∈ Finset.Icc 1 m', r ∈ asympIntervalJ F G K k n ε
    · obtain ⟨k, hk, hrk⟩ := hr_in
      refine Or.inl ⟨k, hk, ?_⟩; simp only [zFn, hk, ↓reduceDIte]
      exact hz_uniq k hk r ⟨hrk, hr_eval, (hz_prop k hk).2.2 ▸ hmult_one k hk r hrk hr_eval⟩
    · right; simp only [zFn, hm'_mem, ↓reduceDIte]
      set R : ℝ := (1 + ε) * |F (m' - 1) / F m'| * (G (m' - 1) / G m') ^ ((n : ℝ) - K)
      have hr_ge_R : R ≤ |r| := by
        by_contra hltR; push Not at hltR
        exact hP_nz r ⟨abs_lt.mp hltR, by
          rw [Set.mem_iUnion₂]; rintro ⟨k, hk, h⟩; exact hr_in ⟨k, hk, h⟩⟩ hr_eval
      have hI := neg_abs_mem_asympIntervalI_of_mem_asympIntervalJ (hF (m' - 1)) (hF m')
        (hG (m' - 1)) (hG m') (hz_prop m' hm'_mem).1
      rw [asympIntervalI_eq_Ioo (hF (m' - 1)) (hF m') (hG (m' - 1)) (hG m'), Set.mem_Ioo] at hI
      linarith [hI.1]
  obtain ⟨_, hzeta_eq⟩ := zetaAbsAsc_eq_of_isolated_zeros hm'1
    (fun k hk ↦ by simp only [zFn, hk, ↓reduceDIte, count_roots]; exact (hz_prop k hk).2.2)
    hz_mono' hz_gap'
  have hsub_m' : Finset.Icc 1 m ⊆ Finset.Icc 1 m' := Finset.Icc_subset_Icc_right (le_max_left _ _)
  refine ⟨fun k hk ↦ huniq_m' k (hsub_m' hk), fun k hk ↦ ?_⟩
  rw [hzeta_eq k (hsub_m' hk)]; simp only [zFn, hsub_m' hk, ↓reduceDIte]
  exact (hz_prop k (hsub_m' hk)).1

/-- Localization and simplicity of the first `m` real zeros of `asympPoly F G K τ n`
(covering both Theorem 5.2 `\label{sip}` and Remark 7.2 `\label{RemFjgrande}`): for every
`m ≥ 1` and `0 < ε < 1 / (2 * max m m₀ + 1)`, eventually `asympPoly F G K τ n` has a unique
simple real zero in each `J_{k, n}` (`1 ≤ k ≤ m`), and
`zetaAbsAsc (asympPoly F G K τ n) k ∈ J_{k, n}`. -/
theorem eventually_asympPoly_simple_zeros_in_intervals {F G : ℕ → ℝ} {K : ℝ}
    {τ : ℕ → ℕ → ℝ} (hF : ∀ j, F j ≠ 0) (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2)
    {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hF_lc : ∀ j ≥ m₀, |F (j - 1) * F (j + 1)| ≤ F j ^ 2)
    {C_τ : ℝ} (hC0 : 0 < C_τ) (hτ_bound : ∀ n j, j ≤ n → |τ j n| ≤ C_τ)
    (hτ_lim : ∀ j, Filter.Tendsto (fun n ↦ τ j n) Filter.atTop (nhds 1))
    {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1 / (2 * (max m m₀ : ℝ) + 1)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∀ k ∈ Finset.Icc 1 m,
        ∃! z ∈ asympIntervalJ F G K k n ε,
          (asympPoly F G K τ n).eval z = 0 ∧ (asympPoly F G K τ n).rootMultiplicity z = 1) ∧
      (∀ k ∈ Finset.Icc 1 m,
        zetaAbsAsc (asympPoly F G K τ n) k ∈ asympIntervalJ F G K k n ε) :=
  eventually_asympPoly_simple_zeros_in_intervals_aux hF hG hG_lc hm₀ hF_lc hC0 le_rfl
    (by simpa using hτ_bound) hτ_lim hm hε0 hε1

/-- Remark 7.4 extension of `eventually_asympPoly_simple_zeros_in_intervals` under the weaker
exponential bound `|τ j n| ≤ C_τ ^ n` (`C_τ > 0`). -/
theorem eventually_asympPoly_simple_zeros_in_intervals_of_pow_bound {F G : ℕ → ℝ} {K : ℝ}
    {τ : ℕ → ℕ → ℝ} (hF : ∀ j, F j ≠ 0) (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2)
    {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hF_lc : ∀ j ≥ m₀, |F (j - 1) * F (j + 1)| ≤ F j ^ 2)
    {C_τ : ℝ} (hC0 : 0 < C_τ) (hτ_bound : ∀ n j, j ≤ n → |τ j n| ≤ C_τ ^ n)
    (hτ_lim : ∀ j, Filter.Tendsto (fun n ↦ τ j n) Filter.atTop (nhds 1))
    {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1 / (2 * (max m m₀ : ℝ) + 1)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∀ k ∈ Finset.Icc 1 m,
        ∃! z ∈ asympIntervalJ F G K k n ε,
          (asympPoly F G K τ n).eval z = 0 ∧ (asympPoly F G K τ n).rootMultiplicity z = 1) ∧
      (∀ k ∈ Finset.Icc 1 m,
        zetaAbsAsc (asympPoly F G K τ n) k ∈ asympIntervalJ F G K k n ε) :=
  eventually_asympPoly_simple_zeros_in_intervals_aux hF hG hG_lc hm₀ hF_lc one_pos
    (le_max_left 1 C_τ)
    (fun n j hjn ↦ (hτ_bound n j hjn).trans
      (by simpa only [one_mul] using pow_le_pow_left₀ hC0.le (le_max_right 1 C_τ) n))
    hτ_lim hm hε0 hε1

/-- **Remark 7.2** (`\label{RemFjgrande}`) and **Theorem 5.2** (`\label{sip}`): when
`|F(j - 1) F(j + 1)| ≤ F(j)^2` holds for all `j ≥ m₀` (`m₀ ≥ 1`), for every `m ≥ 1` the `m`-th
smallest-modulus real zero `ζ_{n, m}` of `P_n` satisfies
`lim_{n → ∞} ζ_{n, m} / (-(F(m - 1) / F(m)) (G(m - 1) / G(m))^{n - K}) = 1`. -/
theorem tendsto_logConcavePoly_zero_ratio_of_eventually {F G : ℕ → ℝ} {K : ℝ}
    {τ : ℕ → ℕ → ℝ} (hF : ∀ j, F j ≠ 0) (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2)
    {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hF_lc : ∀ j ≥ m₀, |F (j - 1) * F (j + 1)| ≤ F j ^ 2)
    {C_τ : ℝ} (hC0 : 0 < C_τ) (hτ_bound : ∀ n j, j ≤ n → |τ j n| ≤ C_τ)
    (hτ_lim : ∀ j, Filter.Tendsto (fun n ↦ τ j n) Filter.atTop (nhds 1))
    {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto
      (fun n : ℕ ↦ zetaAbsAsc (asympPoly F G K τ n) m /
        (-(F (m - 1) / F m) * (G (m - 1) / G m) ^ ((n : ℝ) - K)))
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  set m' : ℕ := max m m₀; set ε₁ : ℝ := min (ε / 2) (1 / (2 * (m' : ℝ) + 2))
  have hε₁1 : ε₁ < 1 / (2 * (max m m₀ : ℝ) + 1) := lt_of_le_of_lt (min_le_right _ _) (by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; simp only [m', Nat.cast_max]; linarith)
  refine (eventually_asympPoly_simple_zeros_in_intervals (K := K) hF hG hG_lc hm₀ hF_lc
    hC0 hτ_bound hτ_lim hm (lt_min (half_pos hε) (by positivity)) hε₁1).mono fun n ⟨_, hmem⟩ ↦ ?_
  have hmem_m := hmem m (Finset.mem_Icc.mpr ⟨hm, le_refl m⟩)
  rw [asympIntervalJ_def, Set.mem_ofPred_eq] at hmem_m; rw [Real.dist_eq]
  exact lt_of_lt_of_le hmem_m (le_trans (min_le_left _ _) (half_lt_self hε).le)

/-- **Theorem 5.2** (`\label{sip}`): for `F : ℕ → ℝ \ {0}` with `|F(j - 1) F(j + 1)| ≤ F(j)^2`
for all `j ≥ 1`, positive strictly log-concave `G`, and `τ_j(n)` uniformly bounded for `j ≤ n`
with `lim_{n → ∞} τ_j(n) = 1`, the `m`-th smallest-modulus real zero `ζ_{n, m}` of
`P_n(x) = ∑_{j=0}^n F(j) G(j)^{n - K} τ_j(n) x^j` satisfies
`lim_{n → ∞} ζ_{n, m} / (-(F(m - 1) / F(m)) (G(m - 1) / G(m))^{n - K}) = 1`. -/
theorem tendsto_logConcavePoly_zero_ratio {F G : ℕ → ℝ} {K : ℝ}
    {τ : ℕ → ℕ → ℝ} (hF : ∀ j, F j ≠ 0)
    (hF_lc : ∀ j ≥ 1, |F (j - 1) * F (j + 1)| ≤ F j ^ 2)
    (hG : ∀ j, 0 < G j) (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2)
    {C_τ : ℝ} (hC0 : 0 < C_τ) (hτ_bound : ∀ n j, j ≤ n → |τ j n| ≤ C_τ)
    (hτ_lim : ∀ j, Filter.Tendsto (fun n ↦ τ j n) Filter.atTop (nhds 1))
    {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto
      (fun n : ℕ ↦ zetaAbsAsc (asympPoly F G K τ n) m /
        (-(F (m - 1) / F m) * (G (m - 1) / G m) ^ ((n : ℝ) - K)))
      Filter.atTop (nhds 1) :=
  tendsto_logConcavePoly_zero_ratio_of_eventually hF hG hG_lc (le_refl 1) hF_lc
    hC0 hτ_bound hτ_lim hm

/-- **Remark 7.4** (combined with Remark 7.2 `\label{RemFjgrande}`): Theorem 5.2 zero-ratio
convergence holds under the exponential bound `|τ_j(n)| ≤ C_τ^n` (`C_τ > 0`, `j ≤ n`) and
eventual log-concavity of `|F|` for `j ≥ m₀`. -/
theorem tendsto_logConcavePoly_zero_ratio_of_eventually_pow {F G : ℕ → ℝ} {K : ℝ}
    {τ : ℕ → ℕ → ℝ} (hF : ∀ j, F j ≠ 0) (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2)
    {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hF_lc : ∀ j ≥ m₀, |F (j - 1) * F (j + 1)| ≤ F j ^ 2)
    {C_τ : ℝ} (hC0 : 0 < C_τ) (hτ_bound : ∀ n j, j ≤ n → |τ j n| ≤ C_τ ^ n)
    (hτ_lim : ∀ j, Filter.Tendsto (fun n ↦ τ j n) Filter.atTop (nhds 1))
    {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto
      (fun n : ℕ ↦ zetaAbsAsc (asympPoly F G K τ n) m /
        (-(F (m - 1) / F m) * (G (m - 1) / G m) ^ ((n : ℝ) - K)))
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  set m' : ℕ := max m m₀; set ε₁ : ℝ := min (ε / 2) (1 / (2 * (m' : ℝ) + 2))
  have hε₁1 : ε₁ < 1 / (2 * (max m m₀ : ℝ) + 1) := lt_of_le_of_lt (min_le_right _ _) (by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; simp only [m', Nat.cast_max]; linarith)
  refine (eventually_asympPoly_simple_zeros_in_intervals_of_pow_bound (K := K) hF hG hG_lc hm₀
    hF_lc hC0 hτ_bound hτ_lim hm (lt_min (half_pos hε) (by positivity)) hε₁1).mono
    fun n ⟨_, hmem⟩ ↦ ?_
  have hmem_m := hmem m (Finset.mem_Icc.mpr ⟨hm, le_refl m⟩)
  rw [asympIntervalJ_def, Set.mem_ofPred_eq] at hmem_m; rw [Real.dist_eq]
  exact lt_of_lt_of_le hmem_m (le_trans (min_le_left _ _) (half_lt_self hε).le)

/-- **Remark 7.4**: Theorem 5.2 (`\label{sip}`) zero-ratio convergence under the exponential
bound `|τ_j(n)| ≤ C_τ^n` (`C_τ > 0`, `j ≤ n`). -/
theorem tendsto_logConcavePoly_zero_ratio_of_pow_bound {F G : ℕ → ℝ} {K : ℝ}
    {τ : ℕ → ℕ → ℝ} (hF : ∀ j, F j ≠ 0)
    (hF_lc : ∀ j ≥ 1, |F (j - 1) * F (j + 1)| ≤ F j ^ 2)
    (hG : ∀ j, 0 < G j) (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2)
    {C_τ : ℝ} (hC0 : 0 < C_τ) (hτ_bound : ∀ n j, j ≤ n → |τ j n| ≤ C_τ ^ n)
    (hτ_lim : ∀ j, Filter.Tendsto (fun n ↦ τ j n) Filter.atTop (nhds 1))
    {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto
      (fun n : ℕ ↦ zetaAbsAsc (asympPoly F G K τ n) m /
        (-(F (m - 1) / F m) * (G (m - 1) / G m) ^ ((n : ℝ) - K)))
      Filter.atTop (nhds 1) :=
  tendsto_logConcavePoly_zero_ratio_of_eventually_pow hF hG hG_lc (le_refl 1) hF_lc
    hC0 hτ_bound hτ_lim hm

private lemma zetaAbsAsc_smul_ne_zero {c : ℝ} (hc : c ≠ 0) (p : ℝ[X]) (m : ℕ) :
    zetaAbsAsc (c • p) m = zetaAbsAsc p m := by
  simp only [zetaAbsAsc_def, absAscZeros_def, Algebra.smul_def, ← C_eq_algebraMap,
    roots_C_mul p hc]
  rfl

/-- **Remark 7.1** (`\label{taumenos}`, combined with Remarks 7.2 and 7.4): Theorem 5.2
convergence remains valid when `τ_j(n) → 1` is relaxed to `τ_j(n) / τ_{j+1}(n) → 1` together with
positivity lower bounds `C_j ≤ τ_j(n)` (`C_j > 0`) for each `j` and `|τ_j(n)| ≤ C_τ^n` (`j ≤ n`).
-/
theorem tendsto_logConcavePoly_zero_ratio_of_ratio_tendsto {F G : ℕ → ℝ} {K : ℝ}
    {τ : ℕ → ℕ → ℝ} (hF : ∀ j, F j ≠ 0) (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2)
    {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hF_lc : ∀ j ≥ m₀, |F (j - 1) * F (j + 1)| ≤ F j ^ 2)
    {C_τ : ℝ} (hC0 : 0 < C_τ) (hτ_bound : ∀ n j, j ≤ n → |τ j n| ≤ C_τ ^ n)
    (hτ_low : ∀ j, ∃ Cj > 0, ∀ n, Cj ≤ τ j n)
    (hτ_ratio : ∀ j, Filter.Tendsto (fun n ↦ τ j n / τ (j + 1) n) Filter.atTop (nhds 1))
    {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto
      (fun n : ℕ ↦ zetaAbsAsc (asympPoly F G K τ n) m /
        (-(F (m - 1) / F m) * (G (m - 1) / G m) ^ ((n : ℝ) - K)))
      Filter.atTop (nhds 1) := by
  obtain ⟨c₀, hc₀, hτ₀⟩ := hτ_low 0
  have hτ_ne : ∀ j n, τ j n ≠ 0 := fun j n ↦ by
    obtain ⟨Cj, hCj, hle⟩ := hτ_low j; exact (lt_of_lt_of_le hCj (hle n)).ne'
  let τ' : ℕ → ℕ → ℝ := fun j n ↦ τ j n / τ 0 n
  have hτ'_lim : ∀ j, Filter.Tendsto (fun n ↦ τ' j n) Filter.atTop (nhds 1) := fun j ↦ by
    induction j with
    | zero =>
      simpa only [τ', div_self (hτ_ne 0 _)] using
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 1))
    | succ j ih =>
      have hcongr : (fun n ↦ τ' (j + 1) n) = (fun n ↦ τ' j n * (τ j n / τ (j + 1) n)⁻¹) := by
        ext n; dsimp only [τ']; field_simp [hτ_ne 0 n, hτ_ne j n, hτ_ne (j + 1) n]
      rw [hcongr]
      simpa using ih.mul ((hτ_ratio j).inv₀ one_ne_zero)
  let B : ℝ := max 1 C_τ
  have hB1 : 1 ≤ B := le_max_left 1 C_τ
  let C' : ℝ := max B (B / c₀)
  have hC'0 : 0 < C' := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hB1) (le_max_left _ _)
  have hτ'_bd : ∀ n j, j ≤ n → |τ' j n| ≤ C' ^ n := fun n j hjn ↦ by
    rcases n with _ | k
    · have hj0 : j = 0 := by omega
      subst hj0; simp [τ', hτ_ne 0 0]
    · have hnum : |τ j (k + 1)| ≤ B ^ (k + 1) :=
        (hτ_bound (k + 1) j hjn).trans (pow_le_pow_left₀ hC0.le (le_max_right 1 C_τ) (k + 1))
      have hden : c₀ ≤ |τ 0 (k + 1)| := (hτ₀ (k + 1)).trans (le_abs_self _)
      calc |τ' j (k + 1)| = |τ j (k + 1)| / |τ 0 (k + 1)| := abs_div _ _
        _ ≤ B ^ (k + 1) / c₀ := div_le_div₀ (by positivity) hnum hc₀ hden
        _ = (B / c₀) * B ^ k := by rw [pow_succ']; ring
        _ ≤ C' * C' ^ k := mul_le_mul (le_max_right _ _)
            (pow_le_pow_left₀ (by positivity) (le_max_left _ _) k) (by positivity) hC'0.le
        _ = C' ^ (k + 1) := (pow_succ' _ _).symm
  have hasymp_smul : ∀ n : ℕ, asympPoly F G K τ n = (τ 0 n) • asympPoly F G K τ' n := fun n ↦ by
    simp only [asympPoly_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, ← C_eq_algebraMap, ← mul_assoc, ← C_mul]
    congr 2; dsimp only [τ']; field_simp [hτ_ne 0 n]
  have hzeta_eq : (fun n ↦ zetaAbsAsc (asympPoly F G K τ n) m /
      (-(F (m - 1) / F m) * (G (m - 1) / G m) ^ ((n : ℝ) - K))) =
      (fun n ↦ zetaAbsAsc (asympPoly F G K τ' n) m /
      (-(F (m - 1) / F m) * (G (m - 1) / G m) ^ ((n : ℝ) - K))) := by
    ext n; rw [hasymp_smul n, zetaAbsAsc_smul_ne_zero (hτ_ne 0 n)]
  rw [hzeta_eq]
  exact tendsto_logConcavePoly_zero_ratio_of_eventually_pow hF hG hG_lc hm₀ hF_lc
    hC'0 hτ'_bd hτ'_lim hm

/-- **Remark 7.1** (`\label{taumenos}`) under the uniform upper bound `|τ_j(n)| ≤ C_τ`. -/
theorem tendsto_logConcavePoly_zero_ratio_of_ratio_tendsto_bounded {F G : ℕ → ℝ} {K : ℝ}
    {τ : ℕ → ℕ → ℝ} (hF : ∀ j, F j ≠ 0) (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2)
    {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hF_lc : ∀ j ≥ m₀, |F (j - 1) * F (j + 1)| ≤ F j ^ 2)
    {C_τ : ℝ} (hC0 : 0 < C_τ) (hτ_bound : ∀ n j, j ≤ n → |τ j n| ≤ C_τ)
    (hτ_low : ∀ j, ∃ Cj > 0, ∀ n, Cj ≤ τ j n)
    (hτ_ratio : ∀ j, Filter.Tendsto (fun n ↦ τ j n / τ (j + 1) n) Filter.atTop (nhds 1))
    {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto
      (fun n : ℕ ↦ zetaAbsAsc (asympPoly F G K τ n) m /
        (-(F (m - 1) / F m) * (G (m - 1) / G m) ^ ((n : ℝ) - K)))
      Filter.atTop (nhds 1) := by
  obtain ⟨c₀, hc₀, hτ₀⟩ := hτ_low 0
  have hτ_ne : ∀ j n, τ j n ≠ 0 := fun j n ↦ by
    obtain ⟨Cj, hCj, hle⟩ := hτ_low j; exact (lt_of_lt_of_le hCj (hle n)).ne'
  let τ' : ℕ → ℕ → ℝ := fun j n ↦ τ j n / τ 0 n
  have hτ'_lim : ∀ j, Filter.Tendsto (fun n ↦ τ' j n) Filter.atTop (nhds 1) := fun j ↦ by
    induction j with
    | zero =>
      simpa only [τ', div_self (hτ_ne 0 _)] using
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 1))
    | succ j ih =>
      have hcongr : (fun n ↦ τ' (j + 1) n) = (fun n ↦ τ' j n * (τ j n / τ (j + 1) n)⁻¹) := by
        ext n; dsimp only [τ']; field_simp [hτ_ne 0 n, hτ_ne j n, hτ_ne (j + 1) n]
      rw [hcongr]; simpa using ih.mul ((hτ_ratio j).inv₀ one_ne_zero)
  have hτ'_bd : ∀ n j, j ≤ n → |τ' j n| ≤ C_τ / c₀ := fun n j hjn ↦ by
    rw [show τ' j n = τ j n / τ 0 n from rfl, abs_div]
    exact div_le_div₀ hC0.le (hτ_bound n j hjn) hc₀ ((hτ₀ n).trans (le_abs_self _))
  have hasymp_smul : ∀ n : ℕ, asympPoly F G K τ n = (τ 0 n) • asympPoly F G K τ' n := fun n ↦ by
    simp only [asympPoly_def, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, ← C_eq_algebraMap, ← mul_assoc, ← C_mul]
    congr 2; dsimp only [τ']; field_simp [hτ_ne 0 n]
  have hzeta_eq : (fun n ↦ zetaAbsAsc (asympPoly F G K τ n) m /
      (-(F (m - 1) / F m) * (G (m - 1) / G m) ^ ((n : ℝ) - K))) =
      (fun n ↦ zetaAbsAsc (asympPoly F G K τ' n) m /
      (-(F (m - 1) / F m) * (G (m - 1) / G m) ^ ((n : ℝ) - K))) := by
    ext n; rw [hasymp_smul n, zetaAbsAsc_smul_ne_zero (hτ_ne 0 n)]
  rw [hzeta_eq]
  exact tendsto_logConcavePoly_zero_ratio_of_eventually hF hG hG_lc hm₀ hF_lc
    (div_pos hC0 hc₀) hτ'_bd hτ'_lim hm

end FullAsymptoticPolys
section PositiveFInterlacing
private lemma orderEmbOfFin_image_anti {m : ℕ} (hm : 1 ≤ m) {f : ℕ → ℝ}
    (hf : ∀ k ∈ Finset.Icc 1 (m - 1), f (k + 1) < f k) :
    let S := (Finset.Icc 1 m).image f
    ∃ hcard : S.card = m, ∀ i : Fin m, S.orderEmbOfFin hcard i = f (m - i.1) := by
  have hanti : StrictAntiOn f (Finset.Icc 1 m : Set ℕ) := by
    intro a ha b hb hab; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab; induction d with
    | zero => exact hf a (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    | succ d ih =>
      rw [show a + (d + 1) + 1 = a + d + 1 + 1 by omega]
      exact lt_trans (hf (a + d + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (ih (by omega) (by omega))
  set S : Finset ℝ := (Finset.Icc 1 m).image f
  have hcard : S.card = m := by rw [Finset.card_image_of_injOn hanti.injOn, Nat.card_Icc]; omega
  refine ⟨hcard, ?_⟩
  have hmem : ∀ r, r < m → m - r ∈ (Finset.Icc 1 m : Set ℕ) := fun r hr ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc]; omega
  let g : Fin m ↪o ℝ :=
    { toFun := fun i ↦ f (m - i.1)
      inj' := fun i j heq ↦ by
        dsimp only at heq; have hi := i.2; have hj := j.2
        rcases lt_trichotomy i.1 j.1 with hlt | heq' | hgt
        · exact absurd heq (hanti (hmem j.1 hj) (hmem i.1 hi) (by omega)).ne
        · exact Fin.ext heq'
        · exact absurd heq (hanti (hmem i.1 hi) (hmem j.1 hj) (by omega)).ne'
      map_rel_iff' := fun {i j} ↦ by
        have hi := i.2; have hj := j.2
        refine ⟨fun hle ↦ ?_, fun hij ↦ ?_⟩
        · by_contra hnot; push Not at hnot
          exact not_le_of_gt (hanti (hmem i.1 hi) (hmem j.1 hj) (by omega)) hle
        · exact (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_refl _) fun hlt ↦
            (hanti (hmem j.1 hj) (hmem i.1 hi) (by omega)).le }
  have hrange : Set.range g = (S : Set ℝ) := by
    ext x; simp only [Set.mem_range, Finset.mem_coe, S, Finset.mem_image, Finset.mem_Icc, g,
      RelEmbedding.coe_mk]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨k, hk, hkx⟩ ↦ ?_⟩
    · have hi' : i.1 < m := i.2; exact ⟨m - i.1, ⟨by omega, by omega⟩, hi⟩
    · obtain ⟨hk1, hkm⟩ := hk
      exact ⟨⟨m - k, by omega⟩, (congrArg f (by omega : m - (m - k) = k)).trans hkx⟩
  have heq_emb := Finset.orderEmbOfFin_unique' hcard fun i ↦ by
    rw [← Finset.mem_coe, ← hrange]; exact Set.mem_range_self i
  exact fun i ↦ (congrFun (congrArg DFunLike.coe heq_emb) i).symm
private lemma eventually_asympIntervalI_shift_lt {F G : ℕ → ℝ} {K : ℝ}
    (hF : ∀ j, 0 < F j) (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2)
    {m : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (d₁ d₂ : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ k ∈ Finset.Icc 1 (m - 1),
        ∀ x ∈ asympIntervalI F G K (k + 1) (n - d₁) ε,
          ∀ y ∈ asympIntervalI F G K k (n - d₂) ε, x < y := by
  rw [Finset.eventually_all]; intro k hk; have hk_b := Finset.mem_Icc.mp hk
  have hq_lt : G (k - 1) / G k < G k / G (k + 1) := by
    have h1 := strictMono_div_succ hG hG_lc (show k - 1 < k by omega)
    simpa only [show k - 1 + 1 = k by omega] using h1
  have hGk := div_pos (hG (k - 1)) (hG k); have hGk1 := div_pos (hG k) (hG (k + 1))
  set B : ℝ := ((1 + ε) / (1 - ε)) * (|F (k - 1) / F k| / |F k / F (k + 1)|) *
    ((G (k - 1) / G k) ^ (d₁ : ℝ) / (G (k - 1) / G k) ^ (d₂ : ℝ))
  refine (((tendsto_sub_atTop_nat d₁).eventually
    ((tendsto_rpow_nat_sub_atTop ((one_lt_div hGk).mpr hq_lt) K).eventually_gt_atTop B)).and
      (Filter.eventually_ge_atTop (max d₁ d₂))).mono fun n ⟨hn, hn_ge⟩ x hx y hy ↦ ?_
  rw [asympIntervalI_eq_Ioo (by simpa using (hF k).ne') (hF (k + 1)).ne'
    (by simpa using hG k) (hG (k + 1)), Set.mem_Ioo] at hx
  rw [asympIntervalI_eq_Ioo (hF (k - 1)).ne' (hF k).ne' (hG (k - 1)) (hG k), Set.mem_Ioo] at hy
  simp only [Nat.add_sub_cancel] at hx
  have hd1 := le_trans (le_max_left d₁ d₂) hn_ge; have hd2 := le_trans (le_max_right d₁ d₂) hn_ge
  have h1mε : 0 < 1 - ε := by linarith
  have hFk1_pos := abs_pos.mpr (div_ne_zero (hF k).ne' (hF (k + 1)).ne')
  rw [Real.div_rpow hGk1.le hGk.le, lt_div_iff₀ (Real.rpow_pos_of_pos hGk _)] at hn
  have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hn h1mε) hFk1_pos
  rw [show B * (G (k - 1) / G k) ^ (((n - d₁ : ℕ) : ℝ) - K) * (1 - ε) * |F k / F (k + 1)| =
      (1 + ε) * |F (k - 1) / F k| * (G (k - 1) / G k) ^ (((n - d₂ : ℕ) : ℝ) - K) by
    simp only [B, show (((n - d₁ : ℕ) : ℝ) - K) = ((n : ℝ) - K) - (d₁ : ℝ) by
        rw [Nat.cast_sub hd1]; ring,
      show (((n - d₂ : ℕ) : ℝ) - K) = ((n : ℝ) - K) - (d₂ : ℝ) by
        rw [Nat.cast_sub hd2]; ring, Real.rpow_sub hGk]
    field_simp [h1mε.ne', hFk1_pos.ne', (Real.rpow_pos_of_pos hGk (d₁ : ℝ)).ne',
      (Real.rpow_pos_of_pos hGk (d₂ : ℝ)).ne']] at hmul
  linarith [hx.2, hy.1]
/-- **Remark 7.3** (interval interlacing when `G` decreases on `0..m`): for `F > 0` and
`0 < ε < (G(k - 1) - G(k)) / (G(k - 1) + G(k))` (`1 ≤ k ≤ m`), eventually
`I_{m, n} ≺ I_{m, n - 1} ≺ ... ≺ I_{1, n} ≺ I_{1, n - 1}` as `n → ∞`. -/
theorem eventually_asympIntervalI_interlaces_decreasing {F G : ℕ → ℝ} {K : ℝ}
    (hF : ∀ j, 0 < F j) (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2)
    {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ∀ k ∈ Finset.Icc 1 m, ε < (G (k - 1) - G k) / (G (k - 1) + G k)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∀ k ∈ Finset.Icc 1 m,
        ∀ x ∈ asympIntervalI F G K k n ε, ∀ y ∈ asympIntervalI F G K k (n - 1) ε, x < y) ∧
      (∀ k ∈ Finset.Icc 1 (m - 1),
        ∀ x ∈ asympIntervalI F G K (k + 1) (n - 1) ε, ∀ y ∈ asympIntervalI F G K k n ε, x < y) := by
  have hε_lt1 : ε < 1 := lt_trans (hε1 1 (Finset.mem_Icc.mpr ⟨le_refl 1, hm⟩))
    ((div_lt_one (add_pos (hG 0) (hG 1))).mpr (by linarith [hG 1]))
  refine ((Filter.eventually_ge_atTop 1).and
    (eventually_asympIntervalI_shift_lt hF hG hG_lc hε0 hε_lt1 1 0)).mono
    fun n ⟨hn1, h2⟩ ↦ ⟨fun k hk x hx y hy ↦ ?_, h2⟩
  rw [asympIntervalI_eq_Ioo (hF (k - 1)).ne' (hF k).ne' (hG (k - 1)) (hG k), Set.mem_Ioo] at hx hy
  have hεk := hε1 k hk; rw [lt_div_iff₀ (add_pos (hG (k - 1)) (hG k))] at hεk
  have hratio : 1 + ε < (1 - ε) * (G (k - 1) / G k) := by
    rw [← mul_div_assoc, lt_div_iff₀ (hG k)]; nlinarith
  have hGr_pos := div_pos (hG (k - 1)) (hG k)
  rw [show ((n : ℝ) - K) = (((n - 1 : ℕ) : ℝ) - K) + 1 by rw [Nat.cast_sub hn1]; simp; ring,
    Real.rpow_add_one hGr_pos.ne'] at hx
  have hmul := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right hratio (abs_pos.mpr (div_ne_zero (hF (k - 1)).ne' (hF k).ne')))
    (Real.rpow_pos_of_pos hGr_pos (((n - 1 : ℕ) : ℝ) - K))
  linarith [hx.2, hy.1]
/-- **Remark 7.3** (interval interlacing when `G` increases on `0..m`): for `F > 0` and
`0 < ε < (G(k) - G(k - 1)) / (G(k) + G(k - 1))` (`1 ≤ k ≤ m`), eventually
`I_{m, n - 1} ≺ I_{m, n} ≺ ... ≺ I_{1, n - 1} ≺ I_{1, n}` as `n → ∞`. -/
theorem eventually_asympIntervalI_interlaces_increasing {F G : ℕ → ℝ} {K : ℝ}
    (hF : ∀ j, 0 < F j) (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2)
    {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ∀ k ∈ Finset.Icc 1 m, ε < (G k - G (k - 1)) / (G k + G (k - 1))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∀ k ∈ Finset.Icc 1 m,
        ∀ x ∈ asympIntervalI F G K k (n - 1) ε, ∀ y ∈ asympIntervalI F G K k n ε, x < y) ∧
      (∀ k ∈ Finset.Icc 1 (m - 1),
        ∀ x ∈ asympIntervalI F G K (k + 1) n ε, ∀ y ∈ asympIntervalI F G K k (n - 1) ε, x < y) := by
  have hε_lt1 : ε < 1 := lt_trans (hε1 1 (Finset.mem_Icc.mpr ⟨le_refl 1, hm⟩))
    ((div_lt_one (add_pos (hG 1) (hG 0))).mpr (by linarith [hG 0]))
  refine ((Filter.eventually_ge_atTop 1).and
    (eventually_asympIntervalI_shift_lt hF hG hG_lc hε0 hε_lt1 0 1)).mono
    fun n ⟨hn1, h2⟩ ↦ ⟨fun k hk x hx y hy ↦ ?_, h2⟩
  rw [asympIntervalI_eq_Ioo (hF (k - 1)).ne' (hF k).ne' (hG (k - 1)) (hG k), Set.mem_Ioo] at hx hy
  have hεk := hε1 k hk; rw [lt_div_iff₀ (add_pos (hG k) (hG (k - 1)))] at hεk
  have hratio : (1 + ε) * (G (k - 1) / G k) < 1 - ε := by
    rw [← mul_div_assoc, div_lt_iff₀ (hG k)]; nlinarith
  have hGr_pos := div_pos (hG (k - 1)) (hG k)
  rw [show ((n : ℝ) - K) = (((n - 1 : ℕ) : ℝ) - K) + 1 by rw [Nat.cast_sub hn1]; simp; ring,
    Real.rpow_add_one hGr_pos.ne'] at hy
  have hmul := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right hratio (abs_pos.mpr (div_ne_zero (hF (k - 1)).ne' (hF k).ne')))
    (Real.rpow_pos_of_pos hGr_pos (((n - 1 : ℕ) : ℝ) - K))
  linarith [hx.2, hy.1]
private lemma interlaces_image_of_alternating {m : ℕ} (hm : 1 ≤ m) {u v : ℕ → ℝ}
    (h1 : ∀ k ∈ Finset.Icc 1 m, u k < v k)
    (h2 : ∀ k ∈ Finset.Icc 1 (m - 1), v (k + 1) < u k) :
    Interlaces ((Finset.Icc 1 m).image u) ((Finset.Icc 1 m).image v) := by
  obtain ⟨hU, hembU⟩ := orderEmbOfFin_image_anti hm fun k hk ↦ by
    have hk_b := Finset.mem_Icc.mp hk
    exact lt_trans (h1 (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) (h2 k hk)
  obtain ⟨hV, hembV⟩ := orderEmbOfFin_image_anti hm fun k hk ↦ by
    have hk_b := Finset.mem_Icc.mp hk
    exact lt_trans (h2 k hk) (h1 k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  refine ⟨Or.inl (hU.trans hV.symm), fun i ↦ ?_, fun i ↦ ?_⟩
  · have hi : i.1 < m := by omega
    change ((Finset.Icc 1 m).image u).orderEmbOfFin hU ⟨i.1, hi⟩ <
      ((Finset.Icc 1 m).image v).orderEmbOfFin hV ⟨i.1, hi⟩
    rw [hembU, hembV]; exact h1 (m - i.1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · have hi : i.1 + 1 < m := by omega
    change ((Finset.Icc 1 m).image v).orderEmbOfFin hV ⟨i.1, by omega⟩ <
      ((Finset.Icc 1 m).image u).orderEmbOfFin hU ⟨i.1 + 1, hi⟩
    rw [hembV, hembU, ← show m - (i.1 + 1) + 1 = m - i.1 by omega]
    exact h2 (m - (i.1 + 1)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
private lemma choose_eps_lt_bound {m m₀ : ℕ} (b : ℕ → ℝ) (hb : ∀ k ∈ Finset.Icc 1 m, 0 < b k) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / (2 * (max m m₀ : ℝ) + 1) ∧ ∀ k ∈ Finset.Icc 1 m, ε < b k := by
  set m' : ℕ := max m m₀
  let S : Finset ℝ := insert (1 / (2 * (m' : ℝ) + 2)) ((Finset.Icc 1 m).image fun k ↦ b k / 2)
  have hne : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hne, ?_, ?_, ?_⟩
  · have hmem : S.min' hne ∈ S := Finset.min'_mem S hne
    simp only [S, Finset.mem_insert, Finset.mem_image] at hmem
    rcases hmem with h | ⟨k, hk, h⟩
    · rw [h]; positivity
    · rw [← h]; exact half_pos (hb k hk)
  · refine lt_of_le_of_lt (Finset.min'_le S _ (Finset.mem_insert_self _ _)) ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hcast : max (m : ℝ) (m₀ : ℝ) = (m' : ℝ) := by simp [m', Nat.cast_max]
    rw [hcast]; linarith
  · intro k hk; have hle := Finset.min'_le S (b k / 2)
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, hk, rfl⟩)); linarith [hb k hk]
private lemma first_zeros_interlace_of_interval_interlace {F G : ℕ → ℝ} {K : ℝ}
    {τ : ℕ → ℕ → ℝ} (hF : ∀ j, 0 < F j) (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2)
    {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hF_lc : ∀ j ≥ m₀, |F (j - 1) * F (j + 1)| ≤ F j ^ 2)
    {C_τ : ℝ} (hC0 : 0 < C_τ) (hτ_bound : ∀ n j, j ≤ n → |τ j n| ≤ C_τ)
    (hτ_lim : ∀ j, Filter.Tendsto (fun n ↦ τ j n) Filter.atTop (nhds 1))
    {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 < ε)
    (hε_small : ε < 1 / (2 * (max m m₀ : ℝ) + 1)) (d₁ d₂ : ℕ)
    (hI : ∀ᶠ n : ℕ in Filter.atTop,
      (∀ k ∈ Finset.Icc 1 m,
        ∀ x ∈ asympIntervalI F G K k (n - d₁) ε, ∀ y ∈ asympIntervalI F G K k (n - d₂) ε, x < y) ∧
      (∀ k ∈ Finset.Icc 1 (m - 1),
        ∀ x ∈ asympIntervalI F G K (k + 1) (n - d₂) ε,
          ∀ y ∈ asympIntervalI F G K k (n - d₁) ε, x < y)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Interlaces ((Finset.Icc 1 m).image (zetaAbsAsc (asympPoly F G K τ (n - d₁))))
        ((Finset.Icc 1 m).image (zetaAbsAsc (asympPoly F G K τ (n - d₂)))) := by
  have hPn := eventually_asympPoly_simple_zeros_in_intervals (K := K) (fun j ↦ (hF j).ne') hG hG_lc
    hm₀ hF_lc hC0 hτ_bound hτ_lim hm hε0 hε_small
  refine (((tendsto_sub_atTop_nat d₁).eventually hPn).and
    (((tendsto_sub_atTop_nat d₂).eventually hPn).and hI)).mono
    fun n ⟨⟨_, hzn1⟩, ⟨_, hzn2⟩, ⟨h1, h2⟩⟩ ↦ ?_
  have hJI : ∀ k r x, x ∈ asympIntervalJ F G K k r ε → x ∈ asympIntervalI F G K k r ε :=
    fun k r x h ↦ (asympIntervalJ_eq_asympIntervalI_of_pos (div_pos (hF (k - 1)) (hF k))).symm ▸ h
  exact interlaces_image_of_alternating hm
    (fun k hk ↦ h1 k hk _ (hJI k (n - d₁) _ (hzn1 k hk)) _ (hJI k (n - d₂) _ (hzn2 k hk)))
    (fun k hk ↦ by
      obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
      exact h2 k hk _
        (hJI (k + 1) (n - d₂) _ (hzn2 (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)))
        _ (hJI k (n - d₁) _ (hzn1 k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩))))
/-- **Remark 7.3** (zero interlacing when `F > 0` and `G` decreases on `0..m`): for every `m ≥ 1`,
eventually the first `m` smallest-modulus real zeros of `P_n` interlace those of `P_{n - 1}`. -/
theorem eventually_asympPoly_first_zeros_interlace_of_decreasing {F G : ℕ → ℝ} {K : ℝ}
    {τ : ℕ → ℕ → ℝ} (hF : ∀ j, 0 < F j) (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2)
    {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hF_lc : ∀ j ≥ m₀, |F (j - 1) * F (j + 1)| ≤ F j ^ 2)
    {C_τ : ℝ} (hC0 : 0 < C_τ) (hτ_bound : ∀ n j, j ≤ n → |τ j n| ≤ C_τ)
    (hτ_lim : ∀ j, Filter.Tendsto (fun n ↦ τ j n) Filter.atTop (nhds 1))
    {m : ℕ} (hm : 1 ≤ m) (hG_dec : ∀ k ∈ Finset.Icc 1 m, G k < G (k - 1)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Interlaces ((Finset.Icc 1 m).image (zetaAbsAsc (asympPoly F G K τ n)))
        ((Finset.Icc 1 m).image (zetaAbsAsc (asympPoly F G K τ (n - 1)))) := by
  obtain ⟨ε, hε0, hε_small, hε_dec⟩ := choose_eps_lt_bound (m₀ := m₀)
    (fun k ↦ (G (k - 1) - G k) / (G (k - 1) + G k))
    (fun k hk ↦ div_pos (sub_pos.mpr (hG_dec k hk)) (add_pos (hG (k - 1)) (hG k)))
  simpa only [Nat.sub_zero] using first_zeros_interlace_of_interval_interlace
    hF hG hG_lc hm₀ hF_lc hC0 hτ_bound hτ_lim hm hε0 hε_small 0 1
    (eventually_asympIntervalI_interlaces_decreasing hF hG hG_lc hm hε0 hε_dec)
/-- **Remark 7.3** (zero interlacing when `F > 0` and `G` increases on `0..m`): for every `m ≥ 1`,
eventually the first `m` smallest-modulus real zeros of `P_{n - 1}` interlace those of `P_n`. -/
theorem eventually_asympPoly_first_zeros_interlace_of_increasing {F G : ℕ → ℝ} {K : ℝ}
    {τ : ℕ → ℕ → ℝ} (hF : ∀ j, 0 < F j) (hG : ∀ j, 0 < G j)
    (hG_lc : ∀ j ≥ 1, G (j - 1) * G (j + 1) < G j ^ 2)
    {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hF_lc : ∀ j ≥ m₀, |F (j - 1) * F (j + 1)| ≤ F j ^ 2)
    {C_τ : ℝ} (hC0 : 0 < C_τ) (hτ_bound : ∀ n j, j ≤ n → |τ j n| ≤ C_τ)
    (hτ_lim : ∀ j, Filter.Tendsto (fun n ↦ τ j n) Filter.atTop (nhds 1))
    {m : ℕ} (hm : 1 ≤ m) (hG_inc : ∀ k ∈ Finset.Icc 1 m, G (k - 1) < G k) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Interlaces ((Finset.Icc 1 m).image (zetaAbsAsc (asympPoly F G K τ (n - 1))))
        ((Finset.Icc 1 m).image (zetaAbsAsc (asympPoly F G K τ n))) := by
  obtain ⟨ε, hε0, hε_small, hε_inc⟩ := choose_eps_lt_bound (m₀ := m₀)
    (fun k ↦ (G k - G (k - 1)) / (G k + G (k - 1)))
    (fun k hk ↦ div_pos (sub_pos.mpr (hG_inc k hk)) (add_pos (hG k) (hG (k - 1))))
  simpa only [Nat.sub_zero] using first_zeros_interlace_of_interval_interlace
    hF hG hG_lc hm₀ hF_lc hC0 hτ_bound hτ_lim hm hε0 hε_small 1 0
    (eventually_asympIntervalI_interlaces_increasing hF hG hG_lc hm hε0 hε_inc)
end PositiveFInterlacing
end Papers.arxiv_2607_06578
