module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Paul Huber, Guillaume
   Lagarde, Akka Zemmari, "The k-bit Sensitivity of LZ77", arXiv:2602.19649,
   https://arxiv.org/abs/2602.19649. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19649.LowerBoundGadgets
public import Papers.arxiv_2602_19649.PSystems

import CslibFrontier.Algorithms.Lean.Matroid.Intersection.Konig
import Mathlib.Tactic.Linarith

/-!
# Section 4.1 (Part 2): Theorem 2 (Regime Upper Bounds) and Corollary 3 (Sensitivity Trichotomy)

This module completes Section 4.1 (`main.tex:190-218, 975-1155`) of Bathie, Huber, Lagarde, and
Zemmari (`arXiv:2602.19649`), connecting non-overlapping LZ77 phrase fragmentation to $P_2$- and
$P_3$-systems via König's bipartite matching theorem
(`Cslib.Algorithms.Lean.Matroid.exists_maxMatching_separatorCover`).

## Main results

- `exists_endpoint_disjoint_subset_of_maxDeg`: bounded-degree bipartite matching extraction via
  König's theorem (`exists_maxMatching_separatorCover`), proving $|E_{\mathrm{ref}}| \le \Delta |E|$
  (`main.tex:1122-1125`).
- `thm_upper_regime_atLeast_mul`, `thm_upper_regime_mul`, `thm_upper_regime_atLeast`,
  `thm_upper_regime`: Theorem 2 (`\label{thm:upper-regime}`, `main.tex:190-199`) in both
  unconditional product form and positive-parameter division form, for both exact (`p2`, `p3`) and
  cumulative (`p2AtLeast`, `p3AtLeast`) alignment parameters.
- `not_cor_trichotomy_literal`: public refutation of the literal finite-$n$ statement of Corollary 3
  (`\label{cor:trichotomy}`, `main.tex:205-218`) omitting the additive $+\frac{4k}{C(w)}$ term.
- `cor_trichotomy`, `cor_trichotomy_asymptotic`: sharp non-asymptotic Corollary 3 (retaining
  $+\frac{4k}{C(w)}$ across all three regimes) and large-$C(w)$ asymptotic form absorbing
  $\frac{4k}{C(w)}$ into $\eta$.
-/

public section

namespace Papers.arxiv_2602_19649

open Cslib.Algorithms.Lean.Matroid
open Cslib.Algorithms.Lean.MaxFlow

/-! ## Bounded-degree matching extraction via König's theorem (`main.tex:1098-1125`) -/

/-- If every left coordinate and every right coordinate in $E_{\mathrm{ref}} \subseteq \mathbb{N}^2$
occurs at most $\Delta$ times, König's theorem (`exists_maxMatching_separatorCover`) yields an
endpoint-disjoint subset $E \subseteq E_{\mathrm{ref}}$ with
$|E_{\mathrm{ref}}| \le \Delta \cdot |E|$. -/
theorem exists_endpoint_disjoint_subset_of_maxDeg (E_ref : Finset (ℕ × ℕ)) (Δ : ℕ)
    (hdegL : ∀ x : ℕ, (E_ref.filter fun e ↦ e.1 = x).card ≤ Δ)
    (hdegR : ∀ y : ℕ, (E_ref.filter fun e ↦ e.2 = y).card ≤ Δ) :
    ∃ E ⊆ E_ref,
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) ∧
      E_ref.card ≤ Δ * E.card := by
  let Lset : Finset ℕ := E_ref.image Prod.fst
  let Rset : Finset ℕ := E_ref.image Prod.snd
  let G : ↥Lset × ↥Rset → Bool := fun p ↦ decide ((p.1.1, p.2.1) ∈ E_ref)
  obtain ⟨M, U, _hUE, hM_max, hC_min, hsize⟩ := exists_maxMatching_separatorCover G
  have hM : IsMatching G M := hM_max.1
  have hC : IsVertexCover G (separatorCover (bipartiteEdges G) U) := hC_min.1
  set C := separatorCover (bipartiteEdges G) U
  let proj : ↥Lset × ↥Rset → ℕ × ℕ := fun p ↦ (p.1.1, p.2.1)
  have hproj_inj : Function.Injective proj := by
    rintro ⟨⟨x₁, _⟩, ⟨y₁, _⟩⟩ ⟨⟨x₂, _⟩, ⟨y₂, _⟩⟩ h
    simp only [proj, Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  let E := M.image proj
  refine ⟨E, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact of_decide_eq_true (hM.1 p hp)
  · intro e₁ he₁ e₂ he₂ hne
    obtain ⟨⟨u₁, v₁⟩, hp₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨⟨u₂, v₂⟩, hp₂, rfl⟩ := Finset.mem_image.mp he₂
    refine ⟨fun hx ↦ hne ?_, fun hy ↦ hne ?_⟩
    · have hu : u₁ = u₂ := Subtype.ext hx
      subst hu
      have hv : v₁ = v₂ := hM.2.1 u₁ v₁ v₂ hp₁ hp₂
      subst hv
      rfl
    · have hv : v₁ = v₂ := Subtype.ext hy
      subst hv
      have hu : u₁ = u₂ := hM.2.2 u₁ u₂ v₁ hp₁ hp₂
      subst hu
      rfl
  · have hE_card : E.card = M.card := Finset.card_image_of_injective M hproj_inj
    let covL := C.left.biUnion fun u ↦ E_ref.filter fun e ↦ e.1 = u.1
    let covR := C.right.biUnion fun v ↦ E_ref.filter fun e ↦ e.2 = v.1
    have hcov_sub : E_ref ⊆ covL ∪ covR := by
      intro e he
      let u : ↥Lset := ⟨e.1, Finset.mem_image_of_mem Prod.fst he⟩
      let v : ↥Rset := ⟨e.2, Finset.mem_image_of_mem Prod.snd he⟩
      have hG : G (u, v) = true := decide_eq_true he
      rcases hC u v hG with hu | hv
      · exact Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨he, rfl⟩⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨he, rfl⟩⟩)
    have hcardL : covL.card ≤ C.left.card * Δ := by
      calc covL.card
          ≤ ∑ u ∈ C.left, (E_ref.filter fun e ↦ e.1 = u.1).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ C.left, Δ := Finset.sum_le_sum fun u _ ↦ hdegL u.1
        _ = C.left.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
    have hcardR : covR.card ≤ C.right.card * Δ := by
      calc covR.card
          ≤ ∑ v ∈ C.right, (E_ref.filter fun e ↦ e.2 = v.1).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ C.right, Δ := Finset.sum_le_sum fun v _ ↦ hdegR v.1
        _ = C.right.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
    calc E_ref.card
        ≤ (covL ∪ covR).card := Finset.card_le_card hcov_sub
      _ ≤ covL.card + covR.card := Finset.card_union_le covL covR
      _ ≤ C.left.card * Δ + C.right.card * Δ := Nat.add_le_add hcardL hcardR
      _ = Δ * (C.left.card + C.right.card) := by ring
      _ = Δ * M.card := by rw [← VertexCover.size, hsize]
      _ = Δ * E.card := by rw [hE_card]

/-! ## Reference-pair geometry of clean fragmented LZ77 phrases -/

section ReferencePairs

private theorem sum_phrase_lengths_range {α : Type*} {ws : List (List α)}
    (hne : ∀ u ∈ ws, u ≠ []) :
    ∀ m ≤ ws.length,
      (∑ j ∈ Finset.range m, (phraseEnd ws j - phraseStart ws j + 1)) = phraseStart ws m
  | 0, _ => by simp
  | m + 1, hm => by
    have hm_lt : m < ws.length := by omega
    have hle : phraseStart ws m ≤ phraseEnd ws m := phraseStart_le_phraseEnd hne hm_lt
    have hend : phraseEnd ws m + 1 = phraseStart ws (m + 1) := phraseEnd_add_one hne hm_lt
    rw [Finset.sum_range_succ, sum_phrase_lengths_range hne m hm_lt.le]
    omega

/-- Sub-interval indexing identity: if `subword w x y = subword w L R` with `x ≤ y ≤ w.length`,
`L ≤ R ≤ w.length`, and `y - x = R - L`, then any offset `[a, b] ⊆ [0, y - x]` satisfies
`subword w (x + a) (x + b) = subword w (L + a) (L + b)`. -/
private theorem subword_shift_of_eq {α : Type*} {w : List α} {x y L R : ℕ}
    (hxy : x ≤ y) (hLR : L ≤ R) (hy : y ≤ w.length) (hR : R ≤ w.length)
    (hlen : y - x = R - L) (heq : subword w x y = subword w L R) {a b : ℕ} (hb : b ≤ y - x) :
    subword w (x + a) (x + b) = subword w (L + a) (L + b) := by
  by_cases hab : a ≤ b
  · have h1 : subword w (x + a) (x + b) = subword (subword w x y) a b := by
      apply List.ext_getElem
      · rw [length_subword (by omega), length_subword (by rw [length_subword hy]; omega)]
        omega
      · intro u hu1 hu2
        have hu_lt : u < b - a := by rw [length_subword (by omega)] at hu1; omega
        rw [getElem_subword (by omega) hu1,
          getElem_subword (by rw [length_subword hy]; omega) hu2, getElem_subword hy]
        congr 1
        omega
    have h2 : subword (subword w L R) a b = subword w (L + a) (L + b) := by
      apply List.ext_getElem
      · rw [length_subword (by rw [length_subword hR]; omega), length_subword (by omega)]
        omega
      · intro u hu1 hu2
        have hu_lt : u < b - a := by rw [length_subword (by omega)] at hu2; omega
        rw [getElem_subword (by rw [length_subword hR]; omega) hu1, getElem_subword hR,
          getElem_subword (by omega) hu2]
        congr 1
        omega
    rw [h1, heq, h2]
  · rw [subword_of_ge (by omega), subword_of_ge (by omega)]

/-- Sum-of-squares integer inequality combining the $P_3$-system bound on clean phrases with the
$b \le k$ edited phrases ($k \ge 2$). -/
private theorem p3_quad_combine {a b k ext n : ℕ} (hk : 2 ≤ k) (hb : b ≤ k)
    (hn : ext + 2 * b ≤ n) (ha : 2 * a ^ 2 ≤ k * (k - 1) ^ 2 * ext) :
    2 * (a + b) ^ 2 ≤ k ^ 3 * n := by
  have hz_ineq : 2 * ((a : ℤ) + (b : ℤ)) ^ 2 ≤ (k : ℤ) ^ 3 * (n : ℤ) := by
    have hk_z : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have hb_z : (0 : ℤ) ≤ (b : ℤ) ∧ (b : ℤ) ≤ (k : ℤ) :=
      ⟨Nat.cast_nonneg b, by exact_mod_cast hb⟩
    have ha_z : (0 : ℤ) ≤ (a : ℤ) := Nat.cast_nonneg a
    have hext_z : (ext : ℤ) + 2 * (b : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have h2a2_z : 2 * (a : ℤ) ^ 2 ≤ (k : ℤ) * ((k : ℤ) - 1) ^ 2 * (ext : ℤ) := by
      have hkm1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have hcast : (2 * a ^ 2 : ℤ) ≤ ((k * (k - 1) ^ 2 * ext : ℕ) : ℤ) := by exact_mod_cast ha
      push_cast at hcast
      rwa [hkm1] at hcast
    have hk2_nn : 0 ≤ (k : ℤ) ^ 2 := sq_nonneg _
    have h1 : 2 * (k : ℤ) ^ 2 * (a : ℤ) ^ 2 +
        2 * (k : ℤ) ^ 3 * ((k : ℤ) - 1) ^ 2 * (b : ℤ) ≤
        (k : ℤ) ^ 3 * ((k : ℤ) - 1) ^ 2 * (n : ℤ) := by
      have hmul1 : 2 * (k : ℤ) ^ 2 * (a : ℤ) ^ 2 ≤
          (k : ℤ) ^ 3 * ((k : ℤ) - 1) ^ 2 * (ext : ℤ) := by nlinarith
      have hkm1_sq : 0 ≤ (k : ℤ) ^ 3 * ((k : ℤ) - 1) ^ 2 := by positivity
      nlinarith
    have hsq : 0 ≤ ((2 * (k : ℤ) - 1) * (a : ℤ) - ((k : ℤ) - 1) ^ 2 * (b : ℤ)) ^ 2 :=
      sq_nonneg _
    have hb_gap : 0 ≤ 2 * ((k : ℤ) - 1) ^ 2 * (b : ℤ) *
        ((2 * (k : ℤ) - 1) * (k : ℤ) ^ 3 - (k : ℤ) ^ 2 * (b : ℤ)) := by
      have hk3_ge : (k : ℤ) ^ 2 * (b : ℤ) ≤ (2 * (k : ℤ) - 1) * (k : ℤ) ^ 3 := by
        have : (k : ℤ) ^ 2 * (b : ℤ) ≤ (k : ℤ) ^ 3 := by nlinarith
        have hk3_pos : 0 ≤ (k : ℤ) ^ 3 := by positivity
        nlinarith
      exact mul_nonneg (by positivity) (by linarith)
    have hid : (2 * (k : ℤ) - 1) *
        (2 * (k : ℤ) ^ 2 * (a : ℤ) ^ 2 +
          2 * (k : ℤ) ^ 3 * ((k : ℤ) - 1) ^ 2 * (b : ℤ) -
          2 * ((k : ℤ) - 1) ^ 2 * ((a : ℤ) + (b : ℤ)) ^ 2) =
        2 * ((2 * (k : ℤ) - 1) * (a : ℤ) - ((k : ℤ) - 1) ^ 2 * (b : ℤ)) ^ 2 +
          2 * ((k : ℤ) - 1) ^ 2 * (b : ℤ) *
            ((2 * (k : ℤ) - 1) * (k : ℤ) ^ 3 - (k : ℤ) ^ 2 * (b : ℤ)) := by ring
    have h2k1_pos : 0 < 2 * (k : ℤ) - 1 := by omega
    have hkm1_pos : 0 < ((k : ℤ) - 1) ^ 2 := by nlinarith
    have hpos_prod : 0 ≤ (2 * (k : ℤ) - 1) *
        (2 * (k : ℤ) ^ 2 * (a : ℤ) ^ 2 +
          2 * (k : ℤ) ^ 3 * ((k : ℤ) - 1) ^ 2 * (b : ℤ) -
          2 * ((k : ℤ) - 1) ^ 2 * ((a : ℤ) + (b : ℤ)) ^ 2) := by linarith
    have hmid_ineq : 2 * ((k : ℤ) - 1) ^ 2 * ((a : ℤ) + (b : ℤ)) ^ 2 ≤
        2 * (k : ℤ) ^ 2 * (a : ℤ) ^ 2 +
          2 * (k : ℤ) ^ 3 * ((k : ℤ) - 1) ^ 2 * (b : ℤ) := by nlinarith
    have hfinal : ((k : ℤ) - 1) ^ 2 * (2 * ((a : ℤ) + (b : ℤ)) ^ 2) ≤
        ((k : ℤ) - 1) ^ 2 * ((k : ℤ) ^ 3 * (n : ℤ)) := by linarith
    nlinarith
  exact_mod_cast hz_ineq

variable {α : Type*} [DecidableEq α]

private theorem sum_phrase_lengths_subset_le (w : List α) {T : Finset ℕ}
    (hT : T ⊆ Finset.range (lz77Complexity w)) :
    (∑ j ∈ T, (phraseEnd (lz77Parse w) j - phraseStart (lz77Parse w) j + 1)) ≤ w.length := by
  calc ∑ j ∈ T, (phraseEnd (lz77Parse w) j - phraseStart (lz77Parse w) j + 1)
      ≤ ∑ j ∈ Finset.range (lz77Complexity w),
          (phraseEnd (lz77Parse w) j - phraseStart (lz77Parse w) j + 1) :=
        Finset.sum_le_sum_of_subset hT
    _ = phraseStart (lz77Parse w) (lz77Complexity w) :=
        sum_phrase_lengths_range (fun _ hu ↦ ne_nil_of_mem_lz77Parse hu) (lz77Complexity w) le_rfl
    _ = w.length := by
      rw [lz77Complexity_eq_length_lz77Parse, phraseStart_length, flatten_lz77Parse]

private theorem exists_refPair_of_starts_ge_two {w w' : List α} {j : ℕ}
    (hj : j < lz77Complexity w)
    (hs2 : 2 ≤ phraseStartsIn w' (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j)) :
    phraseStart (lz77Parse w) j < phraseEnd (lz77Parse w) j ∧
      ∃ p : ℕ × ℕ,
        p.1 < p.2 ∧
        p.2 ≤ phraseStart (lz77Parse w) j ∧
        p.2 - p.1 = phraseEnd (lz77Parse w) j - phraseStart (lz77Parse w) j ∧
        subword w p.1 p.2 =
          subword w (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j) := by
  set lj := phraseStart (lz77Parse w) j
  set rj := phraseEnd (lz77Parse w) j
  have hne : ∀ u ∈ lz77Parse w, u ≠ [] := fun _ hu ↦ ne_nil_of_mem_lz77Parse hu
  have hlj_rj : lj ≤ rj := phraseStart_le_phraseEnd hne hj
  have hrj_lt : rj < w.length := by
    have := phraseEnd_lt_flatten_length hne hj
    rwa [flatten_lz77Parse] at this
  have hlj_lt_rj : lj < rj := by
    rcases eq_or_lt_of_le hlj_rj with heq | hlt
    · exfalso
      have hle1 : phraseStartsIn w' lj rj ≤ 1 := heq ▸ phraseStartsIn_self_le_one w' rj
      omega
    · exact hlt
  have hsub_phrase : subword w lj (rj + 1) = (lz77Parse w)[j]'hj := by
    have h1 := subword_phraseStart_succ (ws := lz77Parse w) hj
    rw [flatten_lz77Parse, ← phraseEnd_add_one hne hj] at h1
    exact h1
  have hdrop : ((lz77Parse w)[j]'hj).dropLast = subword w lj rj := by
    rw [← hsub_phrase, dropLast_subword (by omega) (by omega)]
    simp
  have hoccur : subword w lj rj <:+: w.take lj := by
    rw [← hdrop]
    have hhist_at : ∀ m (h : List α) (ps : List (List α)),
        IsLZ77History h ps → (hm : m < ps.length) →
        ps[m].dropLast <:+: h ++ (ps.take m).flatten := by
      intro m h ps hps hm
      induction m generalizing h ps with
      | zero =>
        rcases ps with _ | ⟨u, rest⟩
        · simp at hm
        · simp only [isLZ77History_cons] at hps
          simpa using hps.2.1
      | succ m ih =>
        rcases ps with _ | ⟨u, rest⟩
        · simp at hm
        · simp only [isLZ77History_cons] at hps
          have hrec := ih (h ++ u) rest hps.2.2 (by simp at hm; omega)
          simpa [List.take_succ_cons, List.flatten_cons, List.append_assoc] using hrec
    have hinf := hhist_at j [] (lz77Parse w) (isLZ77History_lz77Parse w) hj
    have htake_eq : ((lz77Parse w).take j).flatten = w.take lj := by
      have hfl : w = ((lz77Parse w).take j).flatten ++ ((lz77Parse w).drop j).flatten :=
        (flatten_lz77Parse w).symm.trans (by rw [← List.flatten_append, List.take_append_drop])
      have hlen_j : ((lz77Parse w).take j).flatten.length = lj :=
        length_flatten_take_eq_phraseStart (lz77Parse w) j
      rw [← hlen_j]
      conv_rhs => arg 2; rw [hfl]
      rw [List.take_left]
    rwa [List.nil_append, htake_eq] at hinf
  obtain ⟨x, y, _hxy, hy_take, hsub_xy_take⟩ := exists_subword_of_isInfix hoccur
  have hyL : y ≤ lj := le_trans hy_take (List.length_take_le lj w)
  have hy_len : y ≤ w.length := (hyL.trans hlj_rj).trans hrj_lt.le
  have hsub_xy : subword w x y = subword w lj rj := by
    rw [← subword_take_eq hyL, hsub_xy_take]
  have hlen_xy : y - x = rj - lj := by
    have h1 := congrArg List.length hsub_xy
    rw [length_subword hy_len, length_subword hrj_lt.le] at h1
    exact h1
  exact ⟨hlj_lt_rj, ⟨(x, y), by omega, hyL, hlen_xy, hsub_xy⟩⟩

private theorem phraseEnd_lt_phraseStart_of_lt (w : List α) {j₁ j₂ : ℕ}
    (hj₁ : j₁ < lz77Complexity w) (hlt : j₁ < j₂) :
    phraseEnd (lz77Parse w) j₁ < phraseStart (lz77Parse w) j₂ := by
  have hne : ∀ u ∈ lz77Parse w, u ≠ [] := fun _ hu ↦ ne_nil_of_mem_lz77Parse hu
  have h1 : phraseEnd (lz77Parse w) j₁ + 1 = phraseStart (lz77Parse w) (j₁ + 1) :=
    phraseEnd_add_one hne hj₁
  have h2 : phraseStart (lz77Parse w) (j₁ + 1) ≤ phraseStart (lz77Parse w) j₂ :=
    phraseStart_mono (show j₁ + 1 ≤ j₂ by omega)
  omega

private theorem card_edited_phrases_le (w w' : List α) {S : Finset ℕ}
    (hS : S ⊆ Finset.range (lz77Complexity w)) :
    (S.filter fun j ↦ ∃ e ∈ mismatchPositions w w',
      phraseStart (lz77Parse w) j ≤ e ∧ e ≤ phraseEnd (lz77Parse w) j).card ≤
      (mismatchPositions w w').card := by
  classical
  set σ := mismatchPositions w w'
  set S_ed := S.filter fun j ↦
    ∃ e ∈ σ, phraseStart (lz77Parse w) j ≤ e ∧ e ≤ phraseEnd (lz77Parse w) j
  let pickEdit (j : ℕ) : ℕ :=
    if hj : j ∈ S_ed then (Finset.mem_filter.mp hj).2.choose else 0
  have hpick_spec : ∀ j (hj : j ∈ S_ed),
      pickEdit j ∈ σ ∧
        phraseStart (lz77Parse w) j ≤ pickEdit j ∧ pickEdit j ≤ phraseEnd (lz77Parse w) j := by
    intro j hj
    simp only [pickEdit, hj, ↓reduceDIte]
    exact (Finset.mem_filter.mp hj).2.choose_spec
  have hinj : Set.InjOn pickEdit S_ed := by
    intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_coe] at hj₁ hj₂
    have hs1 := hpick_spec j₁ hj₁
    have hs2 := hpick_spec j₂ hj₂
    have hj1_lt : j₁ < lz77Complexity w :=
      Finset.mem_range.mp (hS (Finset.mem_of_mem_filter j₁ hj₁))
    have hj2_lt : j₂ < lz77Complexity w :=
      Finset.mem_range.mp (hS (Finset.mem_of_mem_filter j₂ hj₂))
    by_contra hne_j
    rcases lt_or_gt_of_ne hne_j with hlt | hgt
    · have := phraseEnd_lt_phraseStart_of_lt w hj1_lt hlt
      omega
    · have := phraseEnd_lt_phraseStart_of_lt w hj2_lt hgt
      omega
  have hsub : S_ed.image pickEdit ⊆ σ := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
    exact (hpick_spec j hj).1
  calc S_ed.card
      = (S_ed.image pickEdit).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ σ.card := Finset.card_le_card hsub

/-! ## Theorem 2 (`\label{thm:upper-regime}`, `main.tex:190-199`) -/

/-- Exact integer polynomial bound underlying the first regime of Theorem 2:
`countPhrasesWithStartsAtLeast w w' 2 ^ 3 ≤ 64 * k * w.length ^ 2` for all $w' \in B(w, k)$. -/
theorem countPhrasesWithStartsAtLeast_two_cube_le {w w' : List α} {k : ℕ}
    (hw' : w' ∈ hammingBall w k) :
    countPhrasesWithStartsAtLeast w w' 2 ^ 3 ≤ 64 * k * w.length ^ 2 := by
  classical
  obtain ⟨hlen, hdist⟩ := hw'
  set σ := mismatchPositions w w'
  have hσ_le : σ.card ≤ k := hdist
  let S := (Finset.range (lz77Complexity w)).filter fun j ↦
    2 ≤ phraseStartsIn w' (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j)
  have hScard : S.card = countPhrasesWithStartsAtLeast w w' 2 := rfl
  rw [← hScard]
  rcases Nat.eq_zero_or_pos k with rfl | _hk_pos
  · have hd0 : wordHammingDist w w' = 0 := by omega
    obtain rfl := (wordHammingDist_eq_zero_iff hlen).mp hd0
    have hS_empty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      have hj_mem := Finset.mem_filter.mp hj
      have hj_lt := Finset.mem_range.mp hj_mem.1
      obtain ⟨_, ⟨p, _, hp_le, _, hp_eq⟩⟩ := exists_refPair_of_starts_ge_two hj_lt hj_mem.2
      have hinf : subword w (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j) <:+:
          w.take (phraseStart (lz77Parse w) j) := by
        rw [← hp_eq, ← subword_zero]
        exact subword_isInfix_subword (Nat.zero_le p.1) hp_le
      have hle1 := phraseStartsIn_le_one_of_isInfix hinf
      omega
    simp [hS_empty]
  · let S_ed := S.filter fun j ↦
      ∃ e ∈ σ, phraseStart (lz77Parse w) j ≤ e ∧ e ≤ phraseEnd (lz77Parse w) j
    let S_cl := S \ S_ed
    have hcard_split : S.card = S_cl.card + S_ed.card :=
      (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ S)).symm
    have hb_le : S_ed.card ≤ k :=
      (card_edited_phrases_le w w' (Finset.filter_subset _ _)).trans hσ_le
    have href_ex : ∀ j ∈ S_cl,
        phraseStart (lz77Parse w) j < phraseEnd (lz77Parse w) j ∧
          ∃ p : ℕ × ℕ,
            p.1 < p.2 ∧ p.2 ≤ phraseStart (lz77Parse w) j ∧
            p.2 - p.1 = phraseEnd (lz77Parse w) j - phraseStart (lz77Parse w) j ∧
            subword w p.1 p.2 =
              subword w (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j) := by
      intro j hj
      have hjS := (Finset.mem_sdiff.mp hj).1
      exact exists_refPair_of_starts_ge_two
        (Finset.mem_range.mp (Finset.mem_filter.mp hjS).1) (Finset.mem_filter.mp hjS).2
    let ref (j : ℕ) : ℕ × ℕ := if hj : j ∈ S_cl then (href_ex j hj).2.choose else (0, 0)
    have href_spec : ∀ j (hj : j ∈ S_cl),
        (ref j).1 < (ref j).2 ∧ (ref j).2 ≤ phraseStart (lz77Parse w) j ∧
        (ref j).2 - (ref j).1 = phraseEnd (lz77Parse w) j - phraseStart (lz77Parse w) j ∧
        subword w (ref j).1 (ref j).2 =
          subword w (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j) := by
      intro j hj
      simp only [ref, hj, ↓reduceDIte]
      exact (href_ex j hj).2.choose_spec
    have hcl_clean : ∀ j ∈ S_cl, ∀ i ∈ σ,
        i < phraseStart (lz77Parse w) j ∨ phraseEnd (lz77Parse w) j ≤ i := by
      intro j hj i hi
      have hnot := (Finset.mem_sdiff.mp hj).2
      simp only [S_ed, Finset.mem_filter, not_and, not_exists] at hnot
      have h1 := hnot (Finset.mem_sdiff.mp hj).1 i hi
      omega
    have hcl_w' : ∀ j ∈ S_cl,
        subword w' (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j) =
          subword w (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j) := by
      intro j hj
      have hj_lt : j < lz77Complexity w :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1
      have hrj_lt : phraseEnd (lz77Parse w) j < w.length := by
        have := phraseEnd_lt_flatten_length (fun _ hu ↦ ne_nil_of_mem_lz77Parse hu) hj_lt
        rwa [flatten_lz77Parse] at this
      exact subword_eq_of_disjoint_mismatchPositions hlen hrj_lt.le (hcl_clean j hj)
    have href_ne_of_lt : ∀ j₁ ∈ S_cl, ∀ j₂ ∈ S_cl, j₁ < j₂ → ref j₁ ≠ ref j₂ := by
      intro j₁ hj₁ j₂ hj₂ hlt heq
      have hs1 := href_spec j₁ hj₁
      have hs2 := href_spec j₂ hj₂
      have hj1_lt : j₁ < lz77Complexity w :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj₁).1).1
      have hrj1_lt_lj2 := phraseEnd_lt_phraseStart_of_lt w hj1_lt hlt
      have hsub_eq : subword w' (phraseStart (lz77Parse w) j₂) (phraseEnd (lz77Parse w) j₂) =
          subword w' (phraseStart (lz77Parse w) j₁) (phraseEnd (lz77Parse w) j₁) := by
        rw [hcl_w' j₂ hj₂, ← hs2.2.2.2, ← heq, hs1.2.2.2, ← hcl_w' j₁ hj₁]
      have hinf : subword w' (phraseStart (lz77Parse w) j₂) (phraseEnd (lz77Parse w) j₂) <:+:
          w'.take (phraseStart (lz77Parse w) j₂) := by
        rw [hsub_eq, ← subword_zero]
        exact subword_isInfix_subword (Nat.zero_le _) hrj1_lt_lj2.le
      have hle1 := phraseStartsIn_le_one_of_isInfix hinf
      have hge2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj₂).1).2
      omega
    have href_inj : Set.InjOn ref (S_cl : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      by_contra hne_j
      rcases lt_or_gt_of_ne hne_j with hlt | hgt
      · exact href_ne_of_lt j₁ hj₁ j₂ hj₂ hlt heq
      · exact href_ne_of_lt j₂ hj₂ j₁ hj₁ hgt heq.symm
    let E := S_cl.image ref
    have hE_card : E.card = S_cl.card := Finset.card_image_of_injOn href_inj
    have hP2 : IsP2System E σ := by
      intro e he
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
      have hs := href_spec j hj
      by_contra hnone
      push Not at hnone
      have hj_lt : j < lz77Complexity w :=
        Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1
      have hrj_lt : phraseEnd (lz77Parse w) j < w.length := by
        have := phraseEnd_lt_flatten_length (fun _ hu ↦ ne_nil_of_mem_lz77Parse hu) hj_lt
        rwa [flatten_lz77Parse] at this
      have href2_le : (ref j).2 ≤ w.length :=
        (hs.2.1.trans (phraseStart_le_phraseEnd
          (fun _ hu ↦ ne_nil_of_mem_lz77Parse hu) hj_lt)).trans hrj_lt.le
      have href_clean : subword w' (ref j).1 (ref j).2 = subword w (ref j).1 (ref j).2 :=
        subword_eq_of_disjoint_mismatchPositions hlen href2_le fun i hi ↦ by
          by_cases hlt : i < (ref j).1
          · exact .inl hlt
          · exact .inr (hnone i hi (by omega))
      have hinf : subword w' (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j) <:+:
          w'.take (phraseStart (lz77Parse w) j) := by
        rw [hcl_w' j hj, ← hs.2.2.2, ← href_clean, ← subword_zero]
        exact subword_isInfix_subword (Nat.zero_le _) hs.2.1
      have hle1 := phraseStartsIn_le_one_of_isInfix hinf
      have hge2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
      omega
    have hn_ge : extent E + 2 * S_ed.card ≤ w.length := by
      have hdisj : Disjoint S_cl S_ed :=
        Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ (Finset.mem_sdiff.mp hx1).2 hx2
      have hunion : S_cl ∪ S_ed = S := Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
      have htot := sum_phrase_lengths_subset_le w (T := S) (Finset.filter_subset _ _)
      rw [← hunion, Finset.sum_union hdisj] at htot
      have hsum_cl :
          extent E ≤ ∑ j ∈ S_cl, (phraseEnd (lz77Parse w) j - phraseStart (lz77Parse w) j + 1) := by
        rw [extent_eq_sum, Finset.sum_image href_inj]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hs := href_spec j hj
        omega
      have hsum_ed :
          2 * S_ed.card ≤
            ∑ j ∈ S_ed, (phraseEnd (lz77Parse w) j - phraseStart (lz77Parse w) j + 1) := by
        calc 2 * S_ed.card = ∑ _j ∈ S_ed, 2 := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ j ∈ S_ed, (phraseEnd (lz77Parse w) j - phraseStart (lz77Parse w) j + 1) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjS := Finset.mem_of_mem_filter j hj
              have ⟨hlt, _⟩ := exists_refPair_of_starts_ge_two
                (Finset.mem_range.mp (Finset.mem_filter.mp hjS).1) (Finset.mem_filter.mp hjS).2
              omega
      omega
    set a := S_cl.card
    set b := S_ed.card
    have ha3_le : a ^ 3 ≤ 4 * k * (extent E) ^ 2 := by
      have hp2 := prop_p2_strong hP2
      rw [hE_card, rpow_three_halves (Nat.cast_nonneg a)] at hp2
      have hsq : ((a : ℝ) * Real.sqrt a) ^ 2 ≤ (2 * Real.sqrt σ.card * (extent E : ℝ)) ^ 2 := by
        have hpos : 0 ≤ (a : ℝ) * Real.sqrt a := by positivity
        nlinarith
      have hlhs : ((a : ℝ) * Real.sqrt a) ^ 2 = (a : ℝ) ^ 3 := by
        calc ((a : ℝ) * Real.sqrt a) ^ 2 = (a : ℝ) ^ 2 * (Real.sqrt a) ^ 2 := by ring
          _ = (a : ℝ) ^ 2 * (a : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg a)]
          _ = (a : ℝ) ^ 3 := by ring
      have hrhs : (2 * Real.sqrt σ.card * (extent E : ℝ)) ^ 2 =
          4 * (σ.card : ℝ) * (extent E : ℝ) ^ 2 := by
        calc (2 * Real.sqrt σ.card * (extent E : ℝ)) ^ 2
            = 4 * (Real.sqrt σ.card) ^ 2 * (extent E : ℝ) ^ 2 := by ring
          _ = 4 * (σ.card : ℝ) * (extent E : ℝ) ^ 2 := by
              rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [hlhs, hrhs] at hsq
      have ha3_nat : a ^ 3 ≤ 4 * σ.card * (extent E) ^ 2 := by exact_mod_cast hsq
      calc a ^ 3 ≤ 4 * σ.card * (extent E) ^ 2 := ha3_nat
        _ ≤ 4 * k * (extent E) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hσ_le)
    rw [hcard_split]
    by_cases hab : b ≤ a
    · have hab3 : (a + b) ^ 3 ≤ 8 * a ^ 3 := by
        have h2a : a + b ≤ 2 * a := by omega
        calc (a + b) ^ 3 ≤ (2 * a) ^ 3 := Nat.pow_le_pow_left h2a 3
          _ = 8 * a ^ 3 := by ring
      have hext_n : (extent E) ^ 2 ≤ w.length ^ 2 :=
        Nat.pow_le_pow_left (by omega : extent E ≤ w.length) 2
      calc (a + b) ^ 3 ≤ 8 * a ^ 3 := hab3
        _ ≤ 8 * (4 * k * (extent E) ^ 2) := Nat.mul_le_mul_left 8 ha3_le
        _ ≤ 8 * (4 * k * w.length ^ 2) :=
            Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left (4 * k) hext_n)
        _ ≤ 64 * k * w.length ^ 2 := by nlinarith
    · have hab3 : (a + b) ^ 3 ≤ 8 * b ^ 3 := by
        have h2b : a + b ≤ 2 * b := by omega
        calc (a + b) ^ 3 ≤ (2 * b) ^ 3 := Nat.pow_le_pow_left h2b 3
          _ = 8 * b ^ 3 := by ring
      have h4b2 : 4 * b ^ 2 ≤ w.length ^ 2 := by
        have h2b_n : 2 * b ≤ w.length := by omega
        calc 4 * b ^ 2 = (2 * b) ^ 2 := by ring
          _ ≤ w.length ^ 2 := Nat.pow_le_pow_left h2b_n 2
      calc (a + b) ^ 3 ≤ 8 * b ^ 3 := hab3
        _ = 2 * b * (4 * b ^ 2) := by ring
        _ ≤ (64 * k) * w.length ^ 2 := Nat.mul_le_mul (by omega) h4b2

/-- Reference-bracket system of clean `≥ 3`-split phrases of `lz77Parse w`: yields `E_ref` together
with `b ≤ (mismatchPositions w w').card` edited phrases such that
`countPhrasesWithStartsAtLeast w w' 3 = E_ref.card + b`, `extent E_ref + 2 * b ≤ w.length`, every
bracket in `E_ref` contains at least two mismatch positions, and any two brackets sharing a left or
right endpoint have a mismatch position between their other endpoints. -/
theorem exists_threeSplit_refSystem {w w' : List α} (hlen : w'.length = w.length) :
    ∃ (E_ref : Finset (ℕ × ℕ)) (b : ℕ),
      countPhrasesWithStartsAtLeast w w' 3 = E_ref.card + b ∧
      b ≤ (mismatchPositions w w').card ∧
      extent E_ref + 2 * b ≤ w.length ∧
      (∀ e ∈ E_ref, 2 ≤ ((mismatchPositions w w').filter fun s ↦ e.1 ≤ s ∧ s < e.2).card) ∧
      (∀ e₁ ∈ E_ref, ∀ e₂ ∈ E_ref, e₁.1 = e₂.1 → e₁.2 < e₂.2 →
        ∃ s ∈ mismatchPositions w w', e₁.2 ≤ s ∧ s < e₂.2) ∧
      (∀ e₁ ∈ E_ref, ∀ e₂ ∈ E_ref, e₁.2 = e₂.2 → e₁.1 < e₂.1 →
        ∃ s ∈ mismatchPositions w w', e₁.1 ≤ s ∧ s < e₂.1) := by
  classical
  set σ := mismatchPositions w w'
  let S := (Finset.range (lz77Complexity w)).filter fun j ↦
    3 ≤ phraseStartsIn w' (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j)
  have hScard : countPhrasesWithStartsAtLeast w w' 3 = S.card := rfl
  let S_ed := S.filter fun j ↦
    ∃ e ∈ σ, phraseStart (lz77Parse w) j ≤ e ∧ e ≤ phraseEnd (lz77Parse w) j
  let S_cl := S \ S_ed
  have hcard_split : S.card = S_cl.card + S_ed.card :=
    (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ S)).symm
  have hb_le : S_ed.card ≤ σ.card := card_edited_phrases_le w w' (Finset.filter_subset _ _)
  have href_ex : ∀ j ∈ S_cl,
      phraseStart (lz77Parse w) j < phraseEnd (lz77Parse w) j ∧
        ∃ p : ℕ × ℕ,
          p.1 < p.2 ∧ p.2 ≤ phraseStart (lz77Parse w) j ∧
          p.2 - p.1 = phraseEnd (lz77Parse w) j - phraseStart (lz77Parse w) j ∧
          subword w p.1 p.2 =
            subword w (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j) := by
    intro j hj
    have hjS := (Finset.mem_sdiff.mp hj).1
    exact exists_refPair_of_starts_ge_two
      (Finset.mem_range.mp (Finset.mem_filter.mp hjS).1)
      ((by omega : 2 ≤ 3).trans (Finset.mem_filter.mp hjS).2)
  let ref (j : ℕ) : ℕ × ℕ := if hj : j ∈ S_cl then (href_ex j hj).2.choose else (0, 0)
  have href_spec : ∀ j (hj : j ∈ S_cl),
      (ref j).1 < (ref j).2 ∧ (ref j).2 ≤ phraseStart (lz77Parse w) j ∧
      (ref j).2 - (ref j).1 = phraseEnd (lz77Parse w) j - phraseStart (lz77Parse w) j ∧
      subword w (ref j).1 (ref j).2 =
        subword w (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j) := by
    intro j hj
    simp only [ref, hj, ↓reduceDIte]
    exact (href_ex j hj).2.choose_spec
  have hcl_clean : ∀ j ∈ S_cl, ∀ i ∈ σ,
      i < phraseStart (lz77Parse w) j ∨ phraseEnd (lz77Parse w) j < i := by
    intro j hj i hi
    have hnot := (Finset.mem_sdiff.mp hj).2
    simp only [S_ed, Finset.mem_filter, not_and, not_exists] at hnot
    have h1 := hnot (Finset.mem_sdiff.mp hj).1 i hi
    omega
  have hj_bounds : ∀ j ∈ S_cl,
      j < lz77Complexity w ∧
        phraseStart (lz77Parse w) j < phraseEnd (lz77Parse w) j ∧
        phraseEnd (lz77Parse w) j < w.length := by
    intro j hj
    have hj_lt : j < lz77Complexity w :=
      Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1
    have hrj_lt : phraseEnd (lz77Parse w) j < w.length := by
      have := phraseEnd_lt_flatten_length (fun _ hu ↦ ne_nil_of_mem_lz77Parse hu) hj_lt
      rwa [flatten_lz77Parse] at this
    exact ⟨hj_lt, (href_ex j hj).1, hrj_lt⟩
  have hcl_sub_w' : ∀ j ∈ S_cl, ∀ {a b : ℕ},
      phraseStart (lz77Parse w) j ≤ a → b ≤ phraseEnd (lz77Parse w) j →
      subword w' a b = subword w a b := by
    intro j hj a b ha hb
    have ⟨_, _, hrj_lt⟩ := hj_bounds j hj
    refine subword_eq_of_disjoint_mismatchPositions hlen (hb.trans hrj_lt.le) fun i hi ↦ ?_
    rcases hcl_clean j hj i hi with h1 | h2
    · exact .inl (lt_of_lt_of_le h1 ha)
    · exact .inr (hb.trans h2.le)
  have hnot_infix_cl : ∀ j ∈ S_cl,
      ¬ (subword w' (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j) <:+:
        w'.take (phraseStart (lz77Parse w) j)) := by
    intro j hj hinf
    have hle1 := phraseStartsIn_le_one_of_isInfix hinf
    have hge3 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
    omega
  have href_ne_of_lt : ∀ j₁ ∈ S_cl, ∀ j₂ ∈ S_cl, j₁ < j₂ → ref j₁ ≠ ref j₂ := by
    intro j₁ hj₁ j₂ hj₂ hlt heq
    have hs1 := href_spec j₁ hj₁
    have hs2 := href_spec j₂ hj₂
    have ⟨hj1_lt, _, _⟩ := hj_bounds j₁ hj₁
    have hrj1_lt_lj2 := phraseEnd_lt_phraseStart_of_lt w hj1_lt hlt
    have hsub_eq : subword w' (phraseStart (lz77Parse w) j₂) (phraseEnd (lz77Parse w) j₂) =
        subword w' (phraseStart (lz77Parse w) j₁) (phraseEnd (lz77Parse w) j₁) := by
      rw [hcl_sub_w' j₂ hj₂ le_rfl le_rfl, ← hs2.2.2.2, ← heq, hs1.2.2.2,
        ← hcl_sub_w' j₁ hj₁ le_rfl le_rfl]
    refine hnot_infix_cl j₂ hj₂ ?_
    rw [hsub_eq, ← subword_zero]
    exact subword_isInfix_subword (Nat.zero_le _) hrj1_lt_lj2.le
  have href_inj : Set.InjOn ref (S_cl : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    by_contra hne_j
    rcases lt_or_gt_of_ne hne_j with hlt | hgt
    · exact href_ne_of_lt j₁ hj₁ j₂ hj₂ hlt heq
    · exact href_ne_of_lt j₂ hj₂ j₁ hj₁ hgt heq.symm
  have htwo_markers : ∀ j ∈ S_cl,
      2 ≤ (σ.filter fun s ↦ (ref j).1 ≤ s ∧ s < (ref j).2).card := by
    intro j hj
    have hs := href_spec j hj
    have ⟨_, hlj_lt_rj, hrj_lt⟩ := hj_bounds j hj
    have hy_le : (ref j).2 ≤ w.length := (hs.2.1.trans hlj_lt_rj.le).trans hrj_lt.le
    set F := σ.filter fun s ↦ (ref j).1 ≤ s ∧ s < (ref j).2
    by_contra hlt2
    have hle1 : F.card ≤ 1 := by omega
    rcases Nat.eq_zero_or_pos F.card with hc0 | _hcpos
    · have hclean_ref : subword w' (ref j).1 (ref j).2 = subword w (ref j).1 (ref j).2 :=
        subword_eq_of_disjoint_mismatchPositions hlen hy_le fun s hs_mem ↦ by
          by_cases hs1 : s < (ref j).1
          · exact .inl hs1
          · by_cases hs2 : (ref j).2 ≤ s
            · exact .inr hs2
            · exfalso
              have hmemF : s ∈ F := Finset.mem_filter.mpr ⟨hs_mem, by omega, by omega⟩
              rw [Finset.card_eq_zero.mp hc0] at hmemF
              exact Finset.notMem_empty s hmemF
      refine hnot_infix_cl j hj ?_
      rw [hcl_sub_w' j hj le_rfl le_rfl, ← hs.2.2.2, ← hclean_ref, ← subword_zero]
      exact subword_isInfix_subword (Nat.zero_le _) hs.2.1
    · have hcard1 : F.card = 1 := by omega
      obtain ⟨e, heF⟩ := Finset.card_eq_one.mp hcard1
      have he_mem : e ∈ F := heF ▸ Finset.mem_singleton_self e
      have he_bounds := (Finset.mem_filter.mp he_mem).2
      let lj := phraseStart (lz77Parse w) j
      let rj := phraseEnd (lz77Parse w) j
      let mid := lj + (e - (ref j).1)
      have hmid : lj ≤ mid ∧ mid + 1 ≤ rj := by omega
      have hsplit := phraseStartsIn_split w' hmid.1 hmid.2
      have hleft_inf : subword w' lj mid <:+: w'.take lj := by
        have hsh := subword_shift_of_eq hs.1.le hlj_lt_rj.le hy_le hrj_lt.le hs.2.2.1 hs.2.2.2
          (a := 0) (b := e - (ref j).1) (by omega)
        rw [Nat.add_zero, Nat.add_sub_of_le he_bounds.1, Nat.add_zero] at hsh
        rw [hcl_sub_w' j hj le_rfl (by omega), ← hsh,
          ← subword_eq_of_disjoint_mismatchPositions hlen (by omega : e ≤ w.length)
            (fun s hs_s ↦ by
              by_cases hs1 : s < (ref j).1
              · exact .inl hs1
              · by_cases hs2 : e ≤ s
                · exact .inr hs2
                · have hF : s ∈ F := Finset.mem_filter.mpr ⟨hs_s, by omega, by omega⟩
                  rw [heF, Finset.mem_singleton] at hF
                  omega),
          ← subword_zero]
        exact subword_isInfix_subword (Nat.zero_le _) (by omega)
      have hright_inf : subword w' (mid + 1) rj <:+: w'.take (mid + 1) := by
        have h1 : mid + 1 = lj + (e + 1 - (ref j).1) := by omega
        have h2 : rj = lj + ((ref j).2 - (ref j).1) := by omega
        have hshift := subword_shift_of_eq hs.1.le hlj_lt_rj.le hy_le hrj_lt.le
          hs.2.2.1 hs.2.2.2 (a := e + 1 - (ref j).1) (b := (ref j).2 - (ref j).1) (by omega)
        rw [Nat.add_sub_of_le (by omega : (ref j).1 ≤ e + 1),
          Nat.add_sub_of_le (by omega : (ref j).1 ≤ (ref j).2), ← h1, ← h2] at hshift
        rw [hcl_sub_w' j hj (by omega) le_rfl, ← hshift,
          ← subword_eq_of_disjoint_mismatchPositions hlen hy_le
            (fun s hs_s ↦ by
              by_cases hs1 : s < e + 1
              · exact .inl hs1
              · by_cases hs2 : (ref j).2 ≤ s
                · exact .inr hs2
                · have hF : s ∈ F := Finset.mem_filter.mpr ⟨hs_s, by omega, by omega⟩
                  rw [heF, Finset.mem_singleton] at hF
                  omega),
          ← subword_zero]
        exact (subword_isInfix_subword (Nat.zero_le _) hs.2.1).trans
          (List.take_prefix_take_left (by omega : lj ≤ mid + 1)).isInfix
      have := phraseStartsIn_le_one_of_isInfix hleft_inf
      have := phraseStartsIn_le_one_of_isInfix hright_inf
      have hge3 : 3 ≤ phraseStartsIn w' lj rj :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
      omega
  have hgap_left : ∀ j₁ ∈ S_cl, ∀ j₂ ∈ S_cl,
      (ref j₁).1 = (ref j₂).1 → (ref j₁).2 < (ref j₂).2 →
      ∃ s ∈ σ, (ref j₁).2 ≤ s ∧ s < (ref j₂).2 := by
    intro j₁ hj₁ j₂ hj₂ hx_eq hy_lt
    have hs1 := href_spec j₁ hj₁
    have hs2 := href_spec j₂ hj₂
    have ⟨hj1_lt, hlj1_lt, hrj1_lt⟩ := hj_bounds j₁ hj₁
    have ⟨hj2_lt, hlj2_lt, hrj2_lt⟩ := hj_bounds j₂ hj₂
    have hy1_le : (ref j₁).2 ≤ w.length := (hs1.2.1.trans hlj1_lt.le).trans hrj1_lt.le
    have hy2_le : (ref j₂).2 ≤ w.length := (hs2.2.1.trans hlj2_lt.le).trans hrj2_lt.le
    have hj1_lt_j2 : j₁ < j₂ := by
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hgt
      · exact lt_irrefl _ hy_lt
      · have hrj2_lt_lj1 := phraseEnd_lt_phraseStart_of_lt w hj2_lt hgt
        have hpref : subword w' (phraseStart (lz77Parse w) j₁) (phraseEnd (lz77Parse w) j₁) <+:
            subword w' (phraseStart (lz77Parse w) j₂) (phraseEnd (lz77Parse w) j₂) := by
          rw [hcl_sub_w' j₁ hj₁ le_rfl le_rfl, hcl_sub_w' j₂ hj₂ le_rfl le_rfl,
            ← hs1.2.2.2, ← hs2.2.2.2, ← hx_eq]
          exact subword_prefix_subword hy_lt.le
        refine hnot_infix_cl j₁ hj₁ (hpref.isInfix.trans ?_)
        rw [← subword_zero]
        exact subword_isInfix_subword (Nat.zero_le _) hrj2_lt_lj1.le
    by_contra hnone
    push Not at hnone
    set lj₂ := phraseStart (lz77Parse w) j₂
    set rj₂ := phraseEnd (lz77Parse w) j₂
    set mid := lj₂ + ((ref j₁).2 - (ref j₂).1)
    have hmid_bounds : lj₂ + 1 ≤ mid ∧ mid < rj₂ := by omega
    have hsplit := phraseStartsIn_split w' (l := lj₂) (m := mid - 1) (r := rj₂)
      (by omega) (by omega)
    have hsub1 : mid - 1 + 1 = mid := by omega
    rw [hsub1] at hsplit
    have hrj1_lt_lj2 : phraseEnd (lz77Parse w) j₁ < lj₂ :=
      phraseEnd_lt_phraseStart_of_lt w hj1_lt hj1_lt_j2
    have hleft_inf : subword w' lj₂ (mid - 1) <:+: w'.take lj₂ := by
      have hpref : subword w' lj₂ (mid - 1) <+: subword w' lj₂ mid :=
        subword_prefix_subword (by omega)
      have hmid_eq : subword w' lj₂ mid =
          subword w' (phraseStart (lz77Parse w) j₁) (phraseEnd (lz77Parse w) j₁) := by
        have hsh := subword_shift_of_eq hs2.1.le hlj2_lt.le hy2_le hrj2_lt.le
          hs2.2.2.1 hs2.2.2.2 (a := 0) (b := (ref j₁).2 - (ref j₂).1) (by omega)
        rw [Nat.add_zero, Nat.add_sub_of_le (hx_eq ▸ hs1.1.le), Nat.add_zero] at hsh
        rw [hcl_sub_w' j₂ hj₂ le_rfl (by omega), ← hsh, ← hx_eq, hs1.2.2.2,
          ← hcl_sub_w' j₁ hj₁ le_rfl le_rfl]
      refine hpref.isInfix.trans ?_
      rw [hmid_eq, ← subword_zero]
      exact subword_isInfix_subword (Nat.zero_le _) hrj1_lt_lj2.le
    have hright_inf : subword w' mid rj₂ <:+: w'.take mid := by
      have hsh := subword_shift_of_eq hs2.1.le hlj2_lt.le hy2_le hrj2_lt.le
        hs2.2.2.1 hs2.2.2.2 (a := (ref j₁).2 - (ref j₂).1) (b := (ref j₂).2 - (ref j₂).1) le_rfl
      have hrj2_eq : lj₂ + ((ref j₂).2 - (ref j₂).1) = rj₂ := by omega
      rw [Nat.add_sub_of_le (hx_eq ▸ hs1.1.le), Nat.add_sub_of_le hs2.1.le, hrj2_eq] at hsh
      have hclean_gap : subword w (ref j₁).2 (ref j₂).2 = subword w' (ref j₁).2 (ref j₂).2 :=
        (subword_eq_of_disjoint_mismatchPositions hlen hy2_le fun s hs_s ↦ by
          by_cases hs_lt : s < (ref j₁).2
          · exact .inl hs_lt
          · exact .inr (hnone s hs_s (by omega))).symm
      rw [hcl_sub_w' j₂ hj₂ (by omega) le_rfl, ← hsh, hclean_gap, ← subword_zero]
      exact subword_isInfix_subword (Nat.zero_le _) (by omega)
    have := phraseStartsIn_le_one_of_isInfix hleft_inf
    have := phraseStartsIn_le_one_of_isInfix hright_inf
    have hge3 : 3 ≤ phraseStartsIn w' lj₂ rj₂ :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj₂).1).2
    omega
  have hgap_right : ∀ j₁ ∈ S_cl, ∀ j₂ ∈ S_cl,
      (ref j₁).2 = (ref j₂).2 → (ref j₁).1 < (ref j₂).1 →
      ∃ s ∈ σ, (ref j₁).1 ≤ s ∧ s < (ref j₂).1 := by
    intro j₁ hj₁ j₂ hj₂ hy_eq hx_lt
    have hs1 := href_spec j₁ hj₁
    have hs2 := href_spec j₂ hj₂
    have ⟨hj1_lt, hlj1_lt, hrj1_lt⟩ := hj_bounds j₁ hj₁
    have ⟨hj2_lt, _, _⟩ := hj_bounds j₂ hj₂
    have hy1_le : (ref j₁).2 ≤ w.length := (hs1.2.1.trans hlj1_lt.le).trans hrj1_lt.le
    have hj2_lt_j1 : j₂ < j₁ := by
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hgt
      · exact lt_irrefl _ hx_lt
      · have hrj1_lt_lj2 := phraseEnd_lt_phraseStart_of_lt w hj1_lt hgt
        have hsuf : subword w' (phraseStart (lz77Parse w) j₂) (phraseEnd (lz77Parse w) j₂) <:+
            subword w' (phraseStart (lz77Parse w) j₁) (phraseEnd (lz77Parse w) j₁) := by
          rw [hcl_sub_w' j₂ hj₂ le_rfl le_rfl, hcl_sub_w' j₁ hj₁ le_rfl le_rfl,
            ← hs2.2.2.2, ← hs1.2.2.2, ← hy_eq]
          exact ⟨subword w (ref j₁).1 (ref j₂).1,
            subword_append_subword hx_lt.le (hy_eq ▸ hs2.1.le)⟩
        refine hnot_infix_cl j₂ hj₂ (hsuf.isInfix.trans ?_)
        rw [← subword_zero]
        exact subword_isInfix_subword (Nat.zero_le _) hrj1_lt_lj2.le
    by_contra hnone
    push Not at hnone
    set lj₁ := phraseStart (lz77Parse w) j₁
    set rj₁ := phraseEnd (lz77Parse w) j₁
    set mid := lj₁ + ((ref j₂).1 - (ref j₁).1)
    have hmid_bounds : lj₁ + 1 ≤ mid ∧ mid < rj₁ := by omega
    have hsplit := phraseStartsIn_split w' (l := lj₁) (m := mid - 1) (r := rj₁)
      (by omega) (by omega)
    have hsub1 : mid - 1 + 1 = mid := by omega
    rw [hsub1] at hsplit
    have hrj2_lt_lj1 : phraseEnd (lz77Parse w) j₂ < lj₁ :=
      phraseEnd_lt_phraseStart_of_lt w hj2_lt hj2_lt_j1
    have hleft_inf : subword w' lj₁ (mid - 1) <:+: w'.take lj₁ := by
      have hpref : subword w' lj₁ (mid - 1) <+: subword w' lj₁ mid :=
        subword_prefix_subword (by omega)
      have hmid_eq : subword w' lj₁ mid = subword w' (ref j₁).1 (ref j₂).1 := by
        have hsh := subword_shift_of_eq hs1.1.le hlj1_lt.le hy1_le hrj1_lt.le
          hs1.2.2.1 hs1.2.2.2 (a := 0) (b := (ref j₂).1 - (ref j₁).1) (by omega)
        rw [Nat.add_zero, Nat.add_sub_of_le hx_lt.le, Nat.add_zero] at hsh
        have hclean_gap : subword w (ref j₁).1 (ref j₂).1 = subword w' (ref j₁).1 (ref j₂).1 :=
          (subword_eq_of_disjoint_mismatchPositions hlen (by omega : (ref j₂).1 ≤ w.length)
            fun s hs_s ↦ by
              by_cases hs_lt : s < (ref j₁).1
              · exact .inl hs_lt
              · exact .inr (hnone s hs_s (by omega))).symm
        rw [hcl_sub_w' j₁ hj₁ le_rfl (by omega), ← hsh, hclean_gap]
      refine hpref.isInfix.trans ?_
      rw [hmid_eq, ← subword_zero]
      exact subword_isInfix_subword (Nat.zero_le _) (by omega)
    have hright_inf : subword w' mid rj₁ <:+: w'.take mid := by
      have hsh := subword_shift_of_eq hs1.1.le hlj1_lt.le hy1_le hrj1_lt.le
        hs1.2.2.1 hs1.2.2.2 (a := (ref j₂).1 - (ref j₁).1) (b := (ref j₁).2 - (ref j₁).1) le_rfl
      have hrj1_eq : lj₁ + ((ref j₁).2 - (ref j₁).1) = rj₁ := by omega
      rw [Nat.add_sub_of_le hx_lt.le, Nat.add_sub_of_le hs1.1.le, hrj1_eq] at hsh
      rw [hcl_sub_w' j₁ hj₁ (by omega) le_rfl, ← hsh, hy_eq, hs2.2.2.2,
        ← hcl_sub_w' j₂ hj₂ le_rfl le_rfl, ← subword_zero]
      exact subword_isInfix_subword (Nat.zero_le _) (by omega)
    have := phraseStartsIn_le_one_of_isInfix hleft_inf
    have := phraseStartsIn_le_one_of_isInfix hright_inf
    have hge3 : 3 ≤ phraseStartsIn w' lj₁ rj₁ :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj₁).1).2
    omega
  let E_ref := S_cl.image ref
  have hEref_card : E_ref.card = S_cl.card := Finset.card_image_of_injOn href_inj
  have hn_ge : extent E_ref + 2 * S_ed.card ≤ w.length := by
    have hdisj : Disjoint S_cl S_ed :=
      Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ (Finset.mem_sdiff.mp hx1).2 hx2
    have hunion : S_cl ∪ S_ed = S := Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
    have htot := sum_phrase_lengths_subset_le w (T := S) (Finset.filter_subset _ _)
    rw [← hunion, Finset.sum_union hdisj] at htot
    have hsum_cl :
        extent E_ref ≤
          ∑ j ∈ S_cl, (phraseEnd (lz77Parse w) j - phraseStart (lz77Parse w) j + 1) := by
      rw [extent_eq_sum, Finset.sum_image href_inj]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hs := href_spec j hj
      omega
    have hsum_ed :
        2 * S_ed.card ≤
          ∑ j ∈ S_ed, (phraseEnd (lz77Parse w) j - phraseStart (lz77Parse w) j + 1) := by
      calc 2 * S_ed.card = ∑ _j ∈ S_ed, 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ j ∈ S_ed, (phraseEnd (lz77Parse w) j - phraseStart (lz77Parse w) j + 1) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjS := Finset.mem_of_mem_filter j hj
            have ⟨hlt, _⟩ := exists_refPair_of_starts_ge_two
              (Finset.mem_range.mp (Finset.mem_filter.mp hjS).1)
              ((by omega : 2 ≤ 3).trans (Finset.mem_filter.mp hjS).2)
            omega
    omega
  refine ⟨E_ref, S_ed.card, by rw [hScard, hcard_split, hEref_card], hb_le, hn_ge, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
    exact htwo_markers j hj
  · intro e₁ he₁ e₂ he₂ hx hy
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp he₂
    exact hgap_left j₁ hj₁ j₂ hj₂ hx hy
  · intro e₁ he₁ e₂ he₂ hy hx
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp he₂
    exact hgap_right j₁ hj₁ j₂ hj₂ hy hx

/-- Exact integer polynomial bound underlying the second regime of Theorem 2:
`2 * countPhrasesWithStartsAtLeast w w' 3 ^ 2 ≤ k ^ 3 * w.length` for all $w' \in B(w, k)$. -/
theorem two_mul_countPhrasesWithStartsAtLeast_three_sq_le {w w' : List α} {k : ℕ}
    (hw' : w' ∈ hammingBall w k) :
    2 * countPhrasesWithStartsAtLeast w w' 3 ^ 2 ≤ k ^ 3 * w.length := by
  classical
  obtain ⟨hlen, hdist⟩ := hw'
  set σ := mismatchPositions w w'
  have hσ_le : σ.card ≤ k := hdist
  by_cases hk1 : k ≤ 1
  · have hw1 : w' ∈ hammingBall w 1 := ⟨hlen, hdist.trans hk1⟩
    have h0 : countPhrasesWithStartsAtLeast w w' 3 = 0 := by
      rw [countPhrasesWithStartsAtLeast_eq_card_filter, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro j hj
      have hj_mem := Finset.mem_filter.mp hj
      have hle2 := phraseStartsIn_le_two_of_hammingDist_le_one hw1
        (Finset.mem_range.mp hj_mem.1)
      omega
    simp [h0]
  · have hk_ge2 : 2 ≤ k := by omega
    obtain ⟨E_ref, b, hcard_split, hb_σ, hn_ref, htwo_e, hgap_L, hgap_R⟩ :=
      exists_threeSplit_refSystem hlen
    have hb_le : b ≤ k := hb_σ.trans hσ_le
    have hdegL : ∀ x : ℕ, (E_ref.filter fun e ↦ e.1 = x).card ≤ k - 1 := by
      intro x
      set F := E_ref.filter fun e ↦ e.1 = x
      rcases F.eq_empty_or_nonempty with hF0 | hF_ne
      · simp [hF0]
      · let ys := F.image Prod.snd
        have hys_inj : Set.InjOn Prod.snd (F : Set (ℕ × ℕ)) := by
          intro e₁ he₁ e₂ he₂ heq
          simp only [Finset.mem_coe, F, Finset.mem_filter] at he₁ he₂
          exact Prod.ext (he₁.2.trans he₂.2.symm) heq
        have hys_card : ys.card = F.card := Finset.card_image_of_injOn hys_inj
        have hys_ne : ys.Nonempty := hF_ne.image Prod.snd
        let yMin := ys.min' hys_ne
        have hyMin_mem : yMin ∈ ys := ys.min'_mem hys_ne
        have he_mem_of_y : ∀ y ∈ ys, (x, y) ∈ E_ref := by
          intro y hy
          obtain ⟨⟨ex, ey⟩, heF, hey⟩ := Finset.mem_image.mp hy
          have ⟨he_mem, hex⟩ := Finset.mem_filter.mp heF
          dsimp only at hex hey
          subst hex hey
          exact he_mem
        have heMin : (x, yMin) ∈ E_ref := he_mem_of_y yMin hyMin_mem
        let A := σ.filter fun s ↦ x ≤ s ∧ s < yMin
        have hA_card : 2 ≤ A.card := htwo_e (x, yMin) heMin
        have hsub_ne : ∀ y ∈ ys.erase yMin, (σ.filter (· < y)).Nonempty := by
          intro y hy
          have hy_gt : yMin < y :=
            lt_of_le_of_ne (ys.min'_le y (Finset.mem_of_mem_erase hy))
              (Finset.ne_of_mem_erase hy).symm
          obtain ⟨s, hs_σ, _, hs_lt⟩ :=
            hgap_L (x, yMin) heMin (x, y) (he_mem_of_y y (Finset.mem_of_mem_erase hy)) rfl hy_gt
          exact ⟨s, Finset.mem_filter.mpr ⟨hs_σ, hs_lt⟩⟩
        let lastBefore (y : ℕ) : ℕ :=
          if hy : y ∈ ys.erase yMin then (σ.filter (· < y)).max' (hsub_ne y hy) else 0
        have hlast_spec : ∀ y (hy : y ∈ ys.erase yMin),
            lastBefore y ∈ σ ∧ yMin ≤ lastBefore y ∧ lastBefore y < y := by
          intro y hy
          simp only [lastBefore, hy, ↓reduceDIte]
          set m := (σ.filter (· < y)).max' (hsub_ne y hy)
          have hm_mem := Finset.mem_filter.mp ((σ.filter (· < y)).max'_mem (hsub_ne y hy))
          have hy_gt : yMin < y :=
            lt_of_le_of_ne (ys.min'_le y (Finset.mem_of_mem_erase hy))
              (Finset.ne_of_mem_erase hy).symm
          obtain ⟨s, hs_σ, hs_ge, hs_lt⟩ :=
            hgap_L (x, yMin) heMin (x, y) (he_mem_of_y y (Finset.mem_of_mem_erase hy)) rfl hy_gt
          have hs_le_m : s ≤ m :=
            (σ.filter (· < y)).le_max' s (Finset.mem_filter.mpr ⟨hs_σ, hs_lt⟩)
          exact ⟨hm_mem.1, hs_ge.trans hs_le_m, hm_mem.2⟩
        have hlast_ne_of_lt : ∀ y₁ ∈ ys.erase yMin, ∀ y₂ ∈ ys.erase yMin,
            y₁ < y₂ → lastBefore y₁ ≠ lastBefore y₂ := by
          intro y₁ hy₁ y₂ hy₂ hlt heq
          obtain ⟨s, hs_σ, hs_ge, hs_lt⟩ := hgap_L (x, y₁)
            (he_mem_of_y y₁ (Finset.mem_of_mem_erase hy₁)) (x, y₂)
            (he_mem_of_y y₂ (Finset.mem_of_mem_erase hy₂)) rfl hlt
          have h1 := (hlast_spec y₁ hy₁).2.2
          have hs_le_2 : s ≤ lastBefore y₂ := by
            simp only [lastBefore, hy₂, ↓reduceDIte]
            exact (σ.filter (· < y₂)).le_max' s (Finset.mem_filter.mpr ⟨hs_σ, hs_lt⟩)
          omega
        have hlast_inj : Set.InjOn lastBefore (ys.erase yMin : Set ℕ) := by
          intro y₁ hy₁ y₂ hy₂ heq
          by_contra hne_y
          rcases lt_or_gt_of_ne hne_y with hlt | hgt
          · exact hlast_ne_of_lt y₁ hy₁ y₂ hy₂ hlt heq
          · exact hlast_ne_of_lt y₂ hy₂ y₁ hy₁ hgt heq.symm
        let B := (ys.erase yMin).image lastBefore
        have hB_card : B.card = F.card - 1 := by
          rw [Finset.card_image_of_injOn hlast_inj, Finset.card_erase_of_mem hyMin_mem, hys_card]
        have hdisj_AB : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro s hsA hsB
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hsB
          have h1 := (Finset.mem_filter.mp hsA).2.2
          have h2 := (hlast_spec y hy).2.1
          omega
        have hAB_sub : A ∪ B ⊆ σ := by
          intro s hs
          rcases Finset.mem_union.mp hs with hsA | hsB
          · exact (Finset.mem_filter.mp hsA).1
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hsB
            exact (hlast_spec y hy).1
        have hAB_le : A.card + B.card ≤ k := by
          rw [← Finset.card_union_of_disjoint hdisj_AB]
          exact (Finset.card_le_card hAB_sub).trans hσ_le
        have hF_pos : 0 < F.card := Finset.card_pos.mpr hF_ne
        omega
    have hdegR : ∀ y : ℕ, (E_ref.filter fun e ↦ e.2 = y).card ≤ k - 1 := by
      intro y
      set F := E_ref.filter fun e ↦ e.2 = y
      rcases F.eq_empty_or_nonempty with hF0 | hF_ne
      · simp [hF0]
      · let xs := F.image Prod.fst
        have hxs_inj : Set.InjOn Prod.fst (F : Set (ℕ × ℕ)) := by
          intro e₁ he₁ e₂ he₂ heq
          simp only [Finset.mem_coe, F, Finset.mem_filter] at he₁ he₂
          exact Prod.ext heq (he₁.2.trans he₂.2.symm)
        have hxs_card : xs.card = F.card := Finset.card_image_of_injOn hxs_inj
        have hxs_ne : xs.Nonempty := hF_ne.image Prod.fst
        let xMax := xs.max' hxs_ne
        have hxMax_mem : xMax ∈ xs := xs.max'_mem hxs_ne
        have he_mem_of_x : ∀ x ∈ xs, (x, y) ∈ E_ref := by
          intro x hx
          obtain ⟨⟨ex, ey⟩, heF, hex⟩ := Finset.mem_image.mp hx
          have ⟨he_mem, hey⟩ := Finset.mem_filter.mp heF
          dsimp only at hex hey
          subst hex hey
          exact he_mem
        have heMax : (xMax, y) ∈ E_ref := he_mem_of_x xMax hxMax_mem
        let A := σ.filter fun s ↦ xMax ≤ s ∧ s < y
        have hA_card : 2 ≤ A.card := htwo_e (xMax, y) heMax
        have hsub_ne : ∀ x ∈ xs.erase xMax, (σ.filter (x ≤ ·)).Nonempty := by
          intro x hx
          have hx_lt : x < xMax :=
            lt_of_le_of_ne (xs.le_max' x (Finset.mem_of_mem_erase hx))
              (Finset.ne_of_mem_erase hx)
          obtain ⟨s, hs_σ, hs_ge, _⟩ :=
            hgap_R (x, y) (he_mem_of_x x (Finset.mem_of_mem_erase hx)) (xMax, y) heMax rfl hx_lt
          exact ⟨s, Finset.mem_filter.mpr ⟨hs_σ, hs_ge⟩⟩
        let firstFrom (x : ℕ) : ℕ :=
          if hx : x ∈ xs.erase xMax then (σ.filter (x ≤ ·)).min' (hsub_ne x hx) else 0
        have hfirst_spec : ∀ x (hx : x ∈ xs.erase xMax),
            firstFrom x ∈ σ ∧ x ≤ firstFrom x ∧ firstFrom x < xMax := by
          intro x hx
          simp only [firstFrom, hx, ↓reduceDIte]
          set m := (σ.filter (x ≤ ·)).min' (hsub_ne x hx)
          have hm_mem := Finset.mem_filter.mp ((σ.filter (x ≤ ·)).min'_mem (hsub_ne x hx))
          have hx_lt : x < xMax :=
            lt_of_le_of_ne (xs.le_max' x (Finset.mem_of_mem_erase hx))
              (Finset.ne_of_mem_erase hx)
          obtain ⟨s, hs_σ, hs_ge, hs_lt⟩ :=
            hgap_R (x, y) (he_mem_of_x x (Finset.mem_of_mem_erase hx)) (xMax, y) heMax rfl hx_lt
          have hm_le_s : m ≤ s :=
            (σ.filter (x ≤ ·)).min'_le s (Finset.mem_filter.mpr ⟨hs_σ, hs_ge⟩)
          exact ⟨hm_mem.1, hm_mem.2, lt_of_le_of_lt hm_le_s hs_lt⟩
        have hfirst_ne_of_lt : ∀ x₁ ∈ xs.erase xMax, ∀ x₂ ∈ xs.erase xMax,
            x₁ < x₂ → firstFrom x₁ ≠ firstFrom x₂ := by
          intro x₁ hx₁ x₂ hx₂ hlt heq
          obtain ⟨s, hs_σ, hs_ge, hs_lt⟩ := hgap_R (x₁, y)
            (he_mem_of_x x₁ (Finset.mem_of_mem_erase hx₁)) (x₂, y)
            (he_mem_of_x x₂ (Finset.mem_of_mem_erase hx₂)) rfl hlt
          have h2 := (hfirst_spec x₂ hx₂).2.1
          have h1_le_s : firstFrom x₁ ≤ s := by
            simp only [firstFrom, hx₁, ↓reduceDIte]
            exact (σ.filter (x₁ ≤ ·)).min'_le s (Finset.mem_filter.mpr ⟨hs_σ, hs_ge⟩)
          omega
        have hfirst_inj : Set.InjOn firstFrom (xs.erase xMax : Set ℕ) := by
          intro x₁ hx₁ x₂ hx₂ heq
          by_contra hne_x
          rcases lt_or_gt_of_ne hne_x with hlt | hgt
          · exact hfirst_ne_of_lt x₁ hx₁ x₂ hx₂ hlt heq
          · exact hfirst_ne_of_lt x₂ hx₂ x₁ hx₁ hgt heq.symm
        let B := (xs.erase xMax).image firstFrom
        have hB_card : B.card = F.card - 1 := by
          rw [Finset.card_image_of_injOn hfirst_inj, Finset.card_erase_of_mem hxMax_mem, hxs_card]
        have hdisj_AB : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro s hsA hsB
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hsB
          have h1 := (Finset.mem_filter.mp hsA).2.1
          have h2 := (hfirst_spec x hx).2.2
          omega
        have hAB_sub : A ∪ B ⊆ σ := by
          intro s hs
          rcases Finset.mem_union.mp hs with hsA | hsB
          · exact (Finset.mem_filter.mp hsA).1
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hsB
            exact (hfirst_spec x hx).1
        have hAB_le : A.card + B.card ≤ k := by
          rw [← Finset.card_union_of_disjoint hdisj_AB]
          exact (Finset.card_le_card hAB_sub).trans hσ_le
        have hF_pos : 0 < F.card := Finset.card_pos.mpr hF_ne
        omega
    obtain ⟨E, hE_sub, hE_disj, hE_card_ge⟩ :=
      exists_endpoint_disjoint_subset_of_maxDeg E_ref (k - 1) hdegL hdegR
    have hP3 : IsP3System E σ := by
      refine ⟨fun e he ↦ ?_, hE_disj⟩
      have hcard2 := htwo_e e (hE_sub he)
      obtain ⟨i₁, hi₁, i₂, hi₂, hne_i⟩ :=
        Finset.one_lt_card.mp (lt_of_lt_of_le Nat.one_lt_two hcard2)
      have h1 := Finset.mem_filter.mp hi₁
      have h2 := Finset.mem_filter.mp hi₂
      rcases lt_or_gt_of_ne hne_i with hlt | hgt
      · exact ⟨i₁, h1.1, i₂, h2.1, h1.2.1, hlt, h2.2.2⟩
      · exact ⟨i₂, h2.1, i₁, h1.1, h2.2.1, hgt, h1.2.2⟩
    have hp3_nat := prop_p3_nat hP3
    have hn_ge : extent E + 2 * b ≤ w.length :=
      (Nat.add_le_add_right (extent_mono hE_sub) (2 * b)).trans hn_ref
    have h2a2 : 2 * E_ref.card ^ 2 ≤ k * (k - 1) ^ 2 * extent E := by
      calc 2 * E_ref.card ^ 2 ≤ 2 * ((k - 1) * E.card) ^ 2 :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hE_card_ge 2)
        _ = (k - 1) ^ 2 * (2 * E.card ^ 2) := by ring
        _ ≤ (k - 1) ^ 2 * (σ.card * extent E) := Nat.mul_le_mul_left _ hp3_nat
        _ ≤ (k - 1) ^ 2 * (k * extent E) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hσ_le)
        _ = k * (k - 1) ^ 2 * extent E := by ring
    rw [hcard_split]
    exact p3_quad_combine hk_ge2 hb_le hn_ge h2a2

end ReferencePairs

/-! ## Theorem 2 and Corollary 3 -/

section RegimeTheorems

variable {α : Type*} [DecidableEq α]

/-- Unconditional product form of Theorem 2 (`\label{thm:upper-regime}`, `main.tex:190-199`) for
cumulative alignment parameters `p2AtLeast` and `p3AtLeast`. -/
theorem thm_upper_regime_atLeast_mul {w w' : List α} {k : ℕ} (hw' : w' ∈ hammingBall w k) :
    p2AtLeast w w' * (lz77Complexity w : ℝ) ≤
        4 * (k : ℝ) ^ (1 / 3 : ℝ) * (w.length : ℝ) ^ (2 / 3 : ℝ) ∧
      Real.sqrt 2 * (p3AtLeast w w' * (lz77Complexity w : ℝ)) ≤
        (k : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt w.length := by
  have hp2_prod : p2AtLeast w w' * (lz77Complexity w : ℝ) =
      (countPhrasesWithStartsAtLeast w w' 2 : ℝ) := p2AtLeast_mul_lz77Complexity w w'
  have hp3_prod : p3AtLeast w w' * (lz77Complexity w : ℝ) =
      (countPhrasesWithStartsAtLeast w w' 3 : ℝ) := p3AtLeast_mul_lz77Complexity w w'
  rw [hp2_prod, hp3_prod]
  refine ⟨?_, ?_⟩
  · set c2 : ℝ := (countPhrasesWithStartsAtLeast w w' 2 : ℝ)
    set A : ℝ := 4 * (k : ℝ) ^ (1 / 3 : ℝ) * (w.length : ℝ) ^ (2 / 3 : ℝ)
    have hc2_nn : 0 ≤ c2 := Nat.cast_nonneg _
    have hA_nn : 0 ≤ A := by positivity
    have hcube_nat := countPhrasesWithStartsAtLeast_two_cube_le hw'
    have hcube_real : c2 ^ 3 ≤ 64 * (k : ℝ) * (w.length : ℝ) ^ 2 := by
      dsimp only [c2]
      exact_mod_cast hcube_nat
    have hk_cube : ((k : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (k : ℝ) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (Nat.cast_nonneg k)]
      norm_num
    have hn_cube : ((w.length : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (w.length : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (Nat.cast_nonneg w.length)]
      norm_num
    have hA_cube : A ^ 3 = 64 * (k : ℝ) * (w.length : ℝ) ^ 2 := by
      calc A ^ 3 = 64 * ((k : ℝ) ^ (1 / 3 : ℝ)) ^ 3 * ((w.length : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by
            dsimp only [A]; ring
        _ = 64 * (k : ℝ) * (w.length : ℝ) ^ 2 := by rw [hk_cube, hn_cube]
    have hle_cube : c2 ^ 3 ≤ A ^ 3 := hA_cube ▸ hcube_real
    by_contra hgt
    push Not at hgt
    have hpos_quad : 0 < c2 ^ 2 + c2 * A + A ^ 2 := by nlinarith
    have hdiff : (c2 - A) * (c2 ^ 2 + c2 * A + A ^ 2) = c2 ^ 3 - A ^ 3 := by ring
    nlinarith
  · set c3 : ℝ := (countPhrasesWithStartsAtLeast w w' 3 : ℝ)
    set B : ℝ := (k : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt w.length
    have hB_nn : 0 ≤ B := by positivity
    have hsq_nat := two_mul_countPhrasesWithStartsAtLeast_three_sq_le hw'
    have hsq_real : 2 * c3 ^ 2 ≤ (k : ℝ) ^ 3 * (w.length : ℝ) := by
      dsimp only [c3]
      exact_mod_cast hsq_nat
    have hlhs_sq : (Real.sqrt 2 * c3) ^ 2 = 2 * c3 ^ 2 := by
      calc (Real.sqrt 2 * c3) ^ 2 = (Real.sqrt 2) ^ 2 * c3 ^ 2 := by ring
        _ = 2 * c3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
    have hrhs_sq : B ^ 2 = (k : ℝ) ^ 3 * (w.length : ℝ) := by
      dsimp only [B]
      rw [rpow_three_halves (Nat.cast_nonneg k)]
      calc ((k : ℝ) * Real.sqrt k * Real.sqrt w.length) ^ 2
          = (k : ℝ) ^ 2 * (Real.sqrt k) ^ 2 * (Real.sqrt w.length) ^ 2 := by ring
        _ = (k : ℝ) ^ 2 * (k : ℝ) * (w.length : ℝ) := by
            rw [Real.sq_sqrt (Nat.cast_nonneg k), Real.sq_sqrt (Nat.cast_nonneg w.length)]
        _ = (k : ℝ) ^ 3 * (w.length : ℝ) := by ring
    nlinarith

/-- Unconditional product form of Theorem 2 (`\label{thm:upper-regime}`, `main.tex:190-199`) for
exact alignment parameters `p2` and `p3`. -/
theorem thm_upper_regime_mul {w w' : List α} {k : ℕ} (hw' : w' ∈ hammingBall w k) :
    p2 w w' * (lz77Complexity w : ℝ) ≤
        4 * (k : ℝ) ^ (1 / 3 : ℝ) * (w.length : ℝ) ^ (2 / 3 : ℝ) ∧
      Real.sqrt 2 * (p3 w w' * (lz77Complexity w : ℝ)) ≤
        (k : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt w.length := by
  obtain ⟨h1, h2⟩ := thm_upper_regime_atLeast_mul hw'
  have hc_nn : 0 ≤ (lz77Complexity w : ℝ) := Nat.cast_nonneg _
  have hp2 := mul_le_mul_of_nonneg_right (p2_le_p2AtLeast w w') hc_nn
  have hp3 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (p3_le_p3AtLeast w w') hc_nn) (Real.sqrt_nonneg 2)
  exact ⟨hp2.trans h1, hp3.trans h2⟩

/-- **Theorem 2** (`\label{thm:upper-regime}`, `main.tex:190-199`, cumulative `p2AtLeast` /
`p3AtLeast` division form): for every $w' \in B(w, k)$:
1. If $p_{\ge 2}(w, w') > 0$, then
   $C_{\mathrm{LZ77}}(w) \le 4 \frac{k^{1/3} |w|^{2/3}}{p_{\ge 2}(w, w')}$.
2. If $p_{\ge 3}(w, w') > 0$, then
   $C_{\mathrm{LZ77}}(w) \le \frac{k^{3/2} \sqrt{|w|}}{\sqrt{2} \cdot p_{\ge 3}(w, w')}$. -/
theorem thm_upper_regime_atLeast {w w' : List α} {k : ℕ} (hw' : w' ∈ hammingBall w k) :
    (0 < p2AtLeast w w' →
      (lz77Complexity w : ℝ) ≤
        4 * (k : ℝ) ^ (1 / 3 : ℝ) * (w.length : ℝ) ^ (2 / 3 : ℝ) / p2AtLeast w w') ∧
    (0 < p3AtLeast w w' →
      (lz77Complexity w : ℝ) ≤
        (k : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt w.length / (Real.sqrt 2 * p3AtLeast w w')) := by
  obtain ⟨h1, h2⟩ := thm_upper_regime_atLeast_mul hw'
  refine ⟨fun hp2 ↦ ?_, fun hp3 ↦ ?_⟩
  · rw [le_div_iff₀ hp2, mul_comm]
    exact h1
  · have hpos : 0 < Real.sqrt 2 * p3AtLeast w w' := by positivity
    rw [le_div_iff₀ hpos]
    linarith

/-- **Theorem 2** (`\label{thm:upper-regime}`, `main.tex:190-199`, exact `p2` / `p3` division form):
for every $w' \in B(w, k)$:
1. If $p_2(w, w') > 0$, then
   $C_{\mathrm{LZ77}}(w) \le 4 \frac{k^{1/3} |w|^{2/3}}{p_2(w, w')}$.
2. If $p_3(w, w') > 0$, then
   $C_{\mathrm{LZ77}}(w) \le \frac{k^{3/2} \sqrt{|w|}}{\sqrt{2} \cdot p_3(w, w')}$. -/
theorem thm_upper_regime {w w' : List α} {k : ℕ} (hw' : w' ∈ hammingBall w k) :
    (0 < p2 w w' →
      (lz77Complexity w : ℝ) ≤
        4 * (k : ℝ) ^ (1 / 3 : ℝ) * (w.length : ℝ) ^ (2 / 3 : ℝ) / p2 w w') ∧
    (0 < p3 w w' →
      (lz77Complexity w : ℝ) ≤
        (k : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt w.length / (Real.sqrt 2 * p3 w w')) := by
  obtain ⟨h1, h2⟩ := thm_upper_regime_mul hw'
  refine ⟨fun hp2 ↦ ?_, fun hp3 ↦ ?_⟩
  · rw [le_div_iff₀ hp2, mul_comm]
    exact h1
  · have hpos : 0 < Real.sqrt 2 * p3 w w' := by positivity
    rw [le_div_iff₀ hpos]
    linarith

/-! ## Corollary 3 (`\label{cor:trichotomy}`, `main.tex:205-218`): refutation & sharp forms -/

/-- **Refutation of the literal finite-$n$ statement of Corollary 3** (`\label{cor:trichotomy}`,
`main.tex:205-218`): omitting the additive $+\frac{4k}{C(w)}$ term from Theorem 1 causes the literal
piecewise upper bound (whose maximum across all three regimes is $\le 3$) to fail on finite words:
on `w = uWord 3 5` and `w' = uEdited 3 5` with $k = 20$ edits and $\eta = 1/2$, we have
$C_{\mathrm{LZ77}}(w) = 9$ and $C_{\mathrm{LZ77}}(w') = 29$, so $r = \frac{29}{9} > 3$. -/
theorem not_cor_trichotomy_literal :
    ∃ (w w' : List (USym 5)) (k : ℕ) (η : ℝ),
      w ≠ [] ∧ 0 < η ∧ η < 1 ∧ w' ∈ hammingBall w k ∧
      ¬ ((if (lz77Complexity w : ℝ) >
              8 * (k : ℝ) ^ (1 / 3 : ℝ) * (w.length : ℝ) ^ (2 / 3 : ℝ) / η then
            (lz77Complexity w' : ℝ) / (lz77Complexity w : ℝ) < 1 + η
          else if (lz77Complexity w : ℝ) >
              (k : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt w.length / (η * Real.sqrt 2) then
            (lz77Complexity w' : ℝ) / (lz77Complexity w : ℝ) < 2 + η
          else
            (lz77Complexity w' : ℝ) / (lz77Complexity w : ℝ) ≤ 3)) := by
  refine ⟨uWord 3 5, uEdited 3 5, 20, 1 / 2, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · exact uWord_ne_nil 3 5
  · obtain ⟨hd, hl⟩ := wordHammingDist_uWord_uEdited 3 5
    exact ⟨hl, by omega⟩
  · have hc : lz77Complexity (uWord 3 5) = 9 := lz77Complexity_uWord 3 5
    have hc' : lz77Complexity (uEdited 3 5) = 29 := lz77Complexity_uEdited 3 5
    rw [hc, hc']
    split_ifs <;> norm_num

/-- Fundamental decomposition of `lz77Complexity w'` via `p2AtLeast`, `p3AtLeast`, and the excess
sum bound `sum_phraseStartsIn_sub_three_le` (`main.tex:205-218, 860-887`). -/
theorem lz77Complexity_le_one_add_p2AtLeast_add_p3AtLeast {w w' : List α} {k : ℕ}
    (hw' : w' ∈ hammingBall w k) :
    (lz77Complexity w' : ℝ) ≤
      (lz77Complexity w : ℝ) * (1 + p2AtLeast w w' + p3AtLeast w w') + 4 * (k : ℝ) := by
  classical
  obtain ⟨hlen, hdist⟩ := hw'
  set C := lz77Complexity w
  have hsum_s := sum_phraseStartsIn_lz77Parse (w := w) (w' := w') hlen
  have hexcess := (sum_phraseStartsIn_sub_three_le (w := w) (w' := w') hlen).trans
    (Nat.mul_le_mul_left 4 hdist)
  let s (j : ℕ) : ℕ := phraseStartsIn w' (phraseStart (lz77Parse w) j) (phraseEnd (lz77Parse w) j)
  let b2 (j : ℕ) : ℕ := if 2 ≤ s j then 1 else 0
  let b3 (j : ℕ) : ℕ := if 3 ≤ s j then 1 else 0
  have hpoint : ∀ j, s j ≤ 1 + b2 j + b3 j + (s j - 3) := by
    intro j
    dsimp only [b2, b3]
    split_ifs <;> omega
  have hsum_b2 : ∑ j ∈ Finset.range C, b2 j = countPhrasesWithStartsAtLeast w w' 2 := by
    rw [countPhrasesWithStartsAtLeast_eq_card_filter]
    simp [b2, s, C, Finset.sum_boole]
  have hsum_b3 : ∑ j ∈ Finset.range C, b3 j = countPhrasesWithStartsAtLeast w w' 3 := by
    rw [countPhrasesWithStartsAtLeast_eq_card_filter]
    simp [b3, s, C, Finset.sum_boole]
  have hnat_bound :
      lz77Complexity w' ≤
        C + countPhrasesWithStartsAtLeast w w' 2 + countPhrasesWithStartsAtLeast w w' 3 +
          4 * k := by
    calc lz77Complexity w'
        = ∑ j ∈ Finset.range C, s j := hsum_s.symm
      _ ≤ ∑ j ∈ Finset.range C, (1 + b2 j + b3 j + (s j - 3)) :=
          Finset.sum_le_sum fun j _ ↦ hpoint j
      _ = C + (∑ j ∈ Finset.range C, b2 j) + (∑ j ∈ Finset.range C, b3 j) +
            ∑ j ∈ Finset.range C, (s j - 3) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
            mul_one]
      _ ≤ C + countPhrasesWithStartsAtLeast w w' 2 + countPhrasesWithStartsAtLeast w w' 3 +
            4 * k := by
          rw [hsum_b2, hsum_b3]
          exact Nat.add_le_add_left hexcess _
  rcases Nat.eq_zero_or_pos C with hC0 | hC_pos
  · have hw_nil : w = [] := by
      by_contra hne
      exact (lz77Complexity_pos_iff.mpr hne).ne' hC0
    have hw'_nil : w' = [] := List.eq_nil_of_length_eq_zero (by simpa [hw_nil] using hlen)
    have h0' : lz77Complexity w' = 0 :=
      Nat.eq_zero_of_not_pos fun hp ↦ (lz77Complexity_pos_iff.mp hp) hw'_nil
    rw [h0', hC0]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    positivity
  · have hC_ne : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC_pos.ne'
    have hprod :
        (C : ℝ) * (1 + p2AtLeast w w' + p3AtLeast w w') =
          (C : ℝ) + (countPhrasesWithStartsAtLeast w w' 2 : ℝ) +
            (countPhrasesWithStartsAtLeast w w' 3 : ℝ) := by
      rw [p2AtLeast_eq_div, p3AtLeast_eq_div]
      change (C : ℝ) * (1 + (countPhrasesWithStartsAtLeast w w' 2 : ℝ) / (C : ℝ) +
        (countPhrasesWithStartsAtLeast w w' 3 : ℝ) / (C : ℝ)) = _
      rw [mul_add, mul_add, mul_one, mul_div_cancel₀ _ hC_ne, mul_div_cancel₀ _ hC_ne]
    rw [hprod]
    exact_mod_cast hnat_bound

/-- **Corollary 3 (sharp non-asymptotic trichotomy)** (`\label{cor:trichotomy}`,
`main.tex:205-218`): for every nonempty word $w$ of length $n$, edit budget $k \in \mathbb{N}$,
$0 < \eta < 1$, and $w' \in B(w, k)$, setting $r =
\frac{C_{\mathrm{LZ77}}(w')}{C_{\mathrm{LZ77}}(w)}$:
1. If $C_{\mathrm{LZ77}}(w) > 8 \frac{k^{1/3} n^{2/3}}{\eta}$, then
   $r < 1 + \eta + \frac{4 k}{C_{\mathrm{LZ77}}(w)}$.
2. If $C_{\mathrm{LZ77}}(w) > \frac{k^{3/2} \sqrt{n}}{\eta \sqrt{2}}$, then
   $r < 2 + \eta + \frac{4 k}{C_{\mathrm{LZ77}}(w)}$.
3. Unconditionally, $r \le 3 + \frac{4 k}{C_{\mathrm{LZ77}}(w)}$. -/
theorem cor_trichotomy {w w' : List α} {k : ℕ} {η : ℝ}
    (hw : w ≠ []) (hη0 : 0 < η) (_hη1 : η < 1) (hw' : w' ∈ hammingBall w k) :
    ((lz77Complexity w : ℝ) >
        8 * (k : ℝ) ^ (1 / 3 : ℝ) * (w.length : ℝ) ^ (2 / 3 : ℝ) / η →
      (lz77Complexity w' : ℝ) / (lz77Complexity w : ℝ) <
        1 + η + 4 * (k : ℝ) / (lz77Complexity w : ℝ)) ∧
    ((lz77Complexity w : ℝ) >
        (k : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt w.length / (η * Real.sqrt 2) →
      (lz77Complexity w' : ℝ) / (lz77Complexity w : ℝ) <
        2 + η + 4 * (k : ℝ) / (lz77Complexity w : ℝ)) ∧
    ((lz77Complexity w' : ℝ) / (lz77Complexity w : ℝ) ≤
      3 + 4 * (k : ℝ) / (lz77Complexity w : ℝ)) := by
  have hC_pos : 0 < (lz77Complexity w : ℝ) :=
    Nat.cast_pos.mpr (lz77Complexity_pos_iff.mpr hw)
  obtain ⟨hreg2, hreg3⟩ := thm_upper_regime_atLeast_mul hw'
  have hdecomp := lz77Complexity_le_one_add_p2AtLeast_add_p3AtLeast hw'
  have hdiv_decomp :
      (lz77Complexity w' : ℝ) / (lz77Complexity w : ℝ) ≤
        1 + p2AtLeast w w' + p3AtLeast w w' + 4 * (k : ℝ) / (lz77Complexity w : ℝ) := by
    rw [div_le_iff₀ hC_pos]
    have h1 : (1 + p2AtLeast w w' + p3AtLeast w w' +
        4 * (k : ℝ) / (lz77Complexity w : ℝ)) * (lz77Complexity w : ℝ) =
        (lz77Complexity w : ℝ) * (1 + p2AtLeast w w' + p3AtLeast w w') + 4 * (k : ℝ) := by
      rw [add_mul, div_mul_cancel₀ _ hC_pos.ne', mul_comm]
    linarith
  refine ⟨fun hgt1 ↦ ?_, fun hgt2 ↦ ?_, ?_⟩
  · have hmul1 : 8 * (k : ℝ) ^ (1 / 3 : ℝ) * (w.length : ℝ) ^ (2 / 3 : ℝ) <
        η * (lz77Complexity w : ℝ) := by
      have := (div_lt_iff₀ hη0).mp hgt1
      linarith
    have h2p2 : 2 * p2AtLeast w w' * (lz77Complexity w : ℝ) < η * (lz77Complexity w : ℝ) := by
      linarith
    have hp2_lt : 2 * p2AtLeast w w' < η :=
      lt_of_mul_lt_mul_right h2p2 hC_pos.le
    have hp3_le := p3AtLeast_le_p2AtLeast w w'
    linarith
  · have hη_sqrt2 : 0 < η * Real.sqrt 2 := by positivity
    have hmul2 : (k : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt w.length <
        (lz77Complexity w : ℝ) * (η * Real.sqrt 2) := (div_lt_iff₀ hη_sqrt2).mp hgt2
    have hsqrt2_p3 : Real.sqrt 2 * (p3AtLeast w w' * (lz77Complexity w : ℝ)) <
        Real.sqrt 2 * (η * (lz77Complexity w : ℝ)) := by linarith
    have hp3_prod : p3AtLeast w w' * (lz77Complexity w : ℝ) < η * (lz77Complexity w : ℝ) :=
      lt_of_mul_lt_mul_left hsqrt2_p3 (Real.sqrt_nonneg 2)
    have hp3_lt : p3AtLeast w w' < η :=
      lt_of_mul_lt_mul_right hp3_prod hC_pos.le
    have hp2_le1 := p2AtLeast_le_one w w'
    linarith
  · have hgen : (lz77Complexity w' : ℝ) ≤ 3 * (lz77Complexity w : ℝ) + 4 * (k : ℝ) := by
      exact_mod_cast thm_upper_general k w w' hw'
    rw [div_le_iff₀ hC_pos]
    have h1 : (3 + 4 * (k : ℝ) / (lz77Complexity w : ℝ)) * (lz77Complexity w : ℝ) =
        3 * (lz77Complexity w : ℝ) + 4 * (k : ℝ) := by
      rw [add_mul, div_mul_cancel₀ _ hC_pos.ne']
    linarith

/-- **Asymptotic / absorbed-additive Corollary 3** (`\label{cor:trichotomy}`, `main.tex:205-218`,
Figure 3): when $C_{\mathrm{LZ77}}(w) > \frac{8 k}{\eta}$ (so
$\frac{4 k}{C_{\mathrm{LZ77}}(w)} < \frac{\eta}{2}$), evaluating the first two regimes at $\eta / 2$
yields the exact $1 + \eta$, $2 + \eta$, and $3 + \eta$ ratio bounds without a separate additive
term. -/
theorem cor_trichotomy_asymptotic {w w' : List α} {k : ℕ} {η : ℝ}
    (hw : w ≠ []) (hη0 : 0 < η) (hη1 : η < 1) (hw' : w' ∈ hammingBall w k)
    (hCk : 8 * (k : ℝ) / η < (lz77Complexity w : ℝ)) :
    ((lz77Complexity w : ℝ) >
        16 * (k : ℝ) ^ (1 / 3 : ℝ) * (w.length : ℝ) ^ (2 / 3 : ℝ) / η →
      (lz77Complexity w' : ℝ) / (lz77Complexity w : ℝ) < 1 + η) ∧
    ((lz77Complexity w : ℝ) >
        2 * (k : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt w.length / (η * Real.sqrt 2) →
      (lz77Complexity w' : ℝ) / (lz77Complexity w : ℝ) < 2 + η) ∧
    ((lz77Complexity w' : ℝ) / (lz77Complexity w : ℝ) < 3 + η) := by
  have hC_pos : 0 < (lz77Complexity w : ℝ) :=
    Nat.cast_pos.mpr (lz77Complexity_pos_iff.mpr hw)
  have h4k_lt : 4 * (k : ℝ) / (lz77Complexity w : ℝ) < η / 2 := by
    rw [div_lt_iff₀ hC_pos]
    have h1 := (div_lt_iff₀ hη0).mp hCk
    linarith
  have hhalf0 : 0 < η / 2 := by linarith
  have hhalf1 : η / 2 < 1 := by linarith
  obtain ⟨hc1, hc2, hc3⟩ := cor_trichotomy hw hhalf0 hhalf1 hw'
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, by linarith⟩
  · have h1' : (lz77Complexity w : ℝ) >
        8 * (k : ℝ) ^ (1 / 3 : ℝ) * (w.length : ℝ) ^ (2 / 3 : ℝ) / (η / 2) := by
      have heq : 8 * (k : ℝ) ^ (1 / 3 : ℝ) * (w.length : ℝ) ^ (2 / 3 : ℝ) / (η / 2) =
          16 * (k : ℝ) ^ (1 / 3 : ℝ) * (w.length : ℝ) ^ (2 / 3 : ℝ) / η := by ring
      rwa [heq]
    have := hc1 h1'
    linarith
  · have h2' : (lz77Complexity w : ℝ) >
        (k : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt w.length / ((η / 2) * Real.sqrt 2) := by
      have heq : (k : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt w.length / ((η / 2) * Real.sqrt 2) =
          2 * (k : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt w.length / (η * Real.sqrt 2) := by ring
      rwa [heq]
    have := hc2 h2'
    linarith

/-- Non-vacuity witness for `thm_upper_regime` where BOTH `0 < p2 w w'` and `0 < p3 w w'` hold
simultaneously on concrete words at Hamming distance `2`. -/
theorem thm_upper_regime_nonvacuous :
    ∃ (w w' : List (Fin 6)),
      w' ∈ hammingBall w 2 ∧ 0 < p2 w w' ∧ 0 < p3 w w' := by
  let w : List (Fin 6) := [0, 1, 1, 0, 3, 1, 1, 0, 4, 0, 1, 5]
  let w' : List (Fin 6) := [0, 2, 2, 0, 3, 1, 1, 0, 4, 0, 1, 5]
  refine ⟨w, w', ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide⟩
  · rw [p2_eq_div]
    have h1 : 0 < countPhrasesWithStartsEq w w' 2 := by decide
    have h2 : 0 < lz77Complexity w := by decide
    positivity
  · rw [p3_eq_div]
    have h1 : 0 < countPhrasesWithStartsEq w w' 3 := by decide
    have h2 : 0 < lz77Complexity w := by decide
    positivity

end RegimeTheorems

end Papers.arxiv_2602_19649
