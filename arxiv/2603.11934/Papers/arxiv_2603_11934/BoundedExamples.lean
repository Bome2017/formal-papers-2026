module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gabric, Wazed Imam, Lukas Janik
   Jones, Joe Sawada, "Decoding universal cycles for t-subsets and t-multisets by decoding
   bounded-weight de Bruijn sequences", arXiv:2603.11934 (v1), https://arxiv.org/abs/2603.11934v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11934.BoundedCycle

/-!
# Section 4 Concrete Examples and $\delta_1$ Boundary Witness

Formalizes the concrete Section 4 verification ($\mathbf{N}_4(3, 9^\uparrow)$,
$\mathcal{G}_4(3, 9^\uparrow)$, and the worked ranking example at $\mathbf{s} = \mathtt{423}$)
together with the formal boundary witness `not_exists_linear_delta1_firstActualNecklace` showing
that the linear definition of $\delta_1$ at line 405 of `subset.tex` has no witness at
$\mathbf{s} = \alpha_1 = \mathtt{144}$, whereas the cyclic predecessor $\delta_1 = \mathtt{444}$
makes the bounded decoding triple valid.

## Main declarations

- `Papers.arxiv_2603_11934.lowerWeightNecklaces_four_three_nine`.
- `Papers.arxiv_2603_11934.boundedGranddaddy_four_three_nine`.
- `Papers.arxiv_2603_11934.not_exists_linear_delta1_firstActualNecklace`.
- `Papers.arxiv_2603_11934.bounded_example_423`.

## Source correspondence

- `subset.tex` (`arXiv:2603.11934v1`), Section 4 (lines 401–475).

## Formalization Notes

- Section 4 (`subset.tex:405`) defines $\delta_1$ linearly as the largest necklace in
  $\mathbf{N}_k(n, w^\uparrow)$ at most $\beta_1$. At $k = 4, n = 3, w = 9, \mathbf{s} =
  \alpha_1 = \mathtt{144}$, `not_exists_linear_delta1_firstActualNecklace` proves that $\mathbf{s}$
  is non-wraparound and has $\beta_1 = \mathtt{143}$, which lies strictly below every element of
  $\mathbf{N}_4(3, 9^\uparrow)$; the cyclic predecessor $\delta_1 = \mathtt{444}$ resolves this
  boundary case.
-/

public section

namespace Papers.arxiv_2603_11934

private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem getElem_congr_idx {α : Type*} (l : List α) {i j : ℕ} (h : i = j)
    (hi : i < l.length) : l[i] = l[j]'(h ▸ hi) := by subst h; rfl

private theorem pairwise_lt_getElem {l : List (List ℕ)} (hl : l.Pairwise (· < ·)) {a b : ℕ}
    (hab : a < b) (hb : b < l.length) : l[a] < l[b] :=
  List.pairwise_iff_getElem.mp hl a b (by omega) hb hab

private theorem getElem_le_getElem_of_le {l : List (List ℕ)} (hl : l.Pairwise (· < ·)) {a b : ℕ}
    (hab : a ≤ b) (hb : b < l.length) : l[a] ≤ l[b] := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (pairwise_lt_getElem hl hlt hb).le

private theorem eq_of_pairwise_lt_of_mem_iff {l₁ l₂ : List (List ℕ)}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b ys => exact absurd ((hmem b).mpr List.mem_cons_self) List.not_mem_nil
  | cons a xs ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) List.not_mem_nil
    | cons b ys =>
      rcases List.pairwise_cons.mp h₁ with ⟨haxs, hxs_pw⟩
      rcases List.pairwise_cons.mp h₂ with ⟨hbys, hys_pw⟩
      have hab : a = b := by
        rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | hays
        · rfl
        · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hbxs
          · rfl
          · exact absurd ((hbys a hays).trans (haxs b hbxs)) (lt_irrefl b)
      refine List.cons_eq_cons.mpr ⟨hab, ih hxs_pw hys_pw fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
      · rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with heq | hxy
        · exact absurd (haxs a (hab ▸ heq ▸ hx)) (lt_irrefl a)
        · exact hxy
      · rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem b hx)) with heq | hxx
        · exact absurd (hbys b (hab.symm ▸ heq ▸ hx)) (lt_irrefl b)
        · exact hxx

private theorem ap_eq_of_lyndon_wordPow {t s : List ℕ} {j : ℕ}
    (ht_lynd : t ≠ [] ∧ ∀ r < t.length, 0 < r → t < t.rotate r)
    (hj : 1 ≤ j) (hpow : wordPow t j = s) : ap s = t := by
  have ht : List.IsLyndon t :=
    List.isLyndon_iff_lt_rotate.mpr ⟨ht_lynd.1, fun r hr0 hr ↦ ht_lynd.2 r hr hr0⟩
  rcases isNecklace_and_isAperiodic_iff_isLyndon.mpr ht with ⟨ht_neck, ht_ap⟩
  have hs_ne : s ≠ [] := by
    rw [← hpow]
    exact List.ne_nil_of_length_pos
      (by rw [length_wordPow]; exact Nat.mul_pos hj (List.length_pos_of_ne_nil ht_neck.ne_nil))
  have hle₁ := length_ap_le_of_wordPow ht_neck.ne_nil hj hpow
  have hd_pos : 1 ≤ t.length / (ap s).length := Nat.div_pos hle₁ (length_ap_pos hs_ne)
  have ht_pow := (eq_wordPow_ap_of_wordPow ht_neck.ne_nil hj hpow).symm
  have hle₂ := length_ap_le_of_wordPow (ap_ne_nil hs_ne) hd_pos ht_pow
  rw [(isAperiodic_iff.mp ht_ap).2] at hle₂
  have htake : s.take t.length = t := by
    rw [← hpow]; simpa only [Nat.one_mul, wordPow_one] using take_mul_wordPow t hj
  rw [ap_eq_take_length_ap s, le_antisymm hle₁ hle₂, htake]

private theorem lt_of_take_eq_of_getElem_lt {u v : List ℕ} {idx : ℕ} (hu : idx < u.length)
    (hv : idx < v.length) (htake : ∀ j (hj : j < idx), u[j] = v[j]) (hlt : u[idx] < v[idx]) :
    u < v :=
  List.lt_iff_strictPrefix_or_exists.mpr (Or.inr ⟨idx, lt_min hu hv, htake, hlt⟩)

/-- The bounded-weight necklace list $\mathbf{N}_4(3, 9^\uparrow)$. -/
theorem lowerWeightNecklaces_four_three_nine :
    lowerWeightNecklaces 4 3 9 =
      [[1, 4, 4], [2, 3, 4], [2, 4, 3], [2, 4, 4],
       [3, 3, 3], [3, 3, 4], [3, 4, 4], [4, 4, 4]] := by
  refine eq_of_pairwise_lt_of_mem_iff (pairwise_lt_lowerWeightNecklaces 4 3 9) (by decide)
    fun x ↦ ?_
  rw [mem_lowerWeightNecklaces_iff, mem_lowerWeightStrings_iff, isNecklace_iff_forall_lt]
  constructor
  · rintro ⟨⟨⟨hlen, hsym⟩, hwt⟩, hneck⟩
    rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · have ha : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by have := hsym a (by simp); omega
      have hb : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by have := hsym b (by simp); omega
      have hc : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by have := hsym c (by simp); omega
      have hwt' : 9 ≤ a + (b + c) := by simpa [weight_def] using hwt
      rcases ha with rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl | rfl <;>
        (try omega) <;> revert hneck <;> decide
    · simp at hlen
  · intro hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨⟨⟨rfl, by decide⟩, by rw [weight_def]; decide⟩, by decide⟩

private theorem ap_144 : ap [1, 4, 4] = [1, 4, 4] :=
  ap_eq_of_lyndon_wordPow (by decide) (j := 1) le_rfl (wordPow_one _)
private theorem ap_234 : ap [2, 3, 4] = [2, 3, 4] :=
  ap_eq_of_lyndon_wordPow (by decide) (j := 1) le_rfl (wordPow_one _)
private theorem ap_243 : ap [2, 4, 3] = [2, 4, 3] :=
  ap_eq_of_lyndon_wordPow (by decide) (j := 1) le_rfl (wordPow_one _)
private theorem ap_244 : ap [2, 4, 4] = [2, 4, 4] :=
  ap_eq_of_lyndon_wordPow (by decide) (j := 1) le_rfl (wordPow_one _)
private theorem ap_333 : ap [3, 3, 3] = [3] := ap_replicate (n := 3) (by omega) 3
private theorem ap_334 : ap [3, 3, 4] = [3, 3, 4] :=
  ap_eq_of_lyndon_wordPow (by decide) (j := 1) le_rfl (wordPow_one _)
private theorem ap_344 : ap [3, 4, 4] = [3, 4, 4] :=
  ap_eq_of_lyndon_wordPow (by decide) (j := 1) le_rfl (wordPow_one _)
private theorem ap_444 : ap [4, 4, 4] = [4] := ap_replicate (n := 3) (by omega) 4

/-- The bounded-weight Granddaddy sequence $\mathcal{G}_4(3, 9^\uparrow)$. -/
theorem boundedGranddaddy_four_three_nine :
    boundedGranddaddy 4 3 9 =
      [1, 4, 4, 2, 3, 4, 2, 4, 3, 2, 4, 4, 3, 3, 3, 4, 3, 4, 4, 4] := by
  rw [boundedGranddaddy_def, lowerWeightNecklaces_four_three_nine]
  simp only [List.map_cons, List.map_nil, ap_144, ap_234, ap_243, ap_244, ap_333, ap_334,
    ap_344, ap_444]
  rfl

private theorem list3_lt_iff {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ} :
    [a₁, b₁, c₁] < [a₂, b₂, c₂] ↔ a₁ < a₂ ∨ (a₁ = a₂ ∧ (b₁ < b₂ ∨ (b₁ = b₂ ∧ c₁ < c₂))) := by
  constructor
  · intro h
    rcases List.lt_iff_strictPrefix_or_exists.mp h with hsp | ⟨i, hi, hp, hg⟩
    · exact absurd hsp.length_lt (by simp)
    · simp only [List.length_cons, List.length_nil, min_self] at hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact Or.inl hg
      · exact Or.inr ⟨hp 0 (by omega), Or.inl hg⟩
      · exact Or.inr ⟨hp 0 (by omega), Or.inr ⟨hp 1 (by omega), hg⟩⟩
  · rintro (h | ⟨rfl, h | ⟨rfl, h⟩⟩)
    · exact lt_of_take_eq_of_getElem_lt (idx := 0) (by simp) (by simp) (by simp) h
    · exact lt_of_take_eq_of_getElem_lt (idx := 1) (by simp) (by simp)
        (fun j hj ↦ by rcases (by omega : j = 0) with rfl; rfl) h
    · exact lt_of_take_eq_of_getElem_lt (idx := 2) (by simp) (by simp)
        (fun j hj ↦ by rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl) h

private theorem beta_eq_of_adjacent_necklaces {k n : ℕ} (hk : 1 < k) (hn : 1 < n)
    {s u v : List ℕ} (hs : s ∈ karyStrings k n) (hu : u ∈ necklaces k n)
    (hv : v ∈ necklaces k n) (huv : u < v)
    (hgap : ∀ γ ∈ necklaces k n, ¬ (u < γ ∧ γ < v))
    (hpu : splitP s <:+ u) (hqv : splitQ s <+: v) :
    beta1 k n s = u ∧ beta2 k n s = v := by
  have hpw := pairwise_lt_necklaces k n
  rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
  rcases List.mem_iff_getElem.mp hv with ⟨j, hj, rfl⟩
  have hij : i < j := by
    by_contra hji; exact not_lt_of_ge (getElem_le_getElem_of_le hpw (by omega) hi) huv
  have hj_eq : j = i + 1 := by
    by_contra hne
    exact hgap ((necklaces k n)[i + 1]'(by omega)) (List.getElem_mem (by omega))
      ⟨pairwise_lt_getElem hpw (by omega) (by omega), pairwise_lt_getElem hpw (by omega) hj⟩
  subst hj_eq
  have htrip : granddaddyTripleIdx k n s = i := by
    rw [granddaddyTripleIdx_eq_iff hk hn hs]
    refine ⟨hi, ?_, ?_⟩
    · rwa [getD_eq_getElem _ [] hi]
    · rw [Nat.mod_eq_of_lt hj, getD_eq_getElem _ [] hj]; exact hqv
  rcases beta1_beta2_beta3_spec hk hn hs with ⟨hidx, hb1, hb2, _, _, _⟩
  refine ⟨hb1.trans (getElem_congr_idx _ htrip hidx), hb2.trans ?_⟩
  exact getElem_congr_idx _ (by rw [htrip, Nat.mod_eq_of_lt hj])
    (Nat.mod_lt _ (Nat.zero_lt_of_lt hi))

/-- Boundary witness at $k = 4, n = 3, w = 9, \mathbf{s} = \alpha_1 = \mathtt{144}$: $\mathbf{s}$
is non-wraparound in $\mathbf{S}_4(3, 9^\uparrow)$ and has $\beta_1 = \mathtt{143}$, so no
necklace in $\mathbf{N}_4(3, 9^\uparrow)$ is $\le \beta_1$, whereas cyclic indexing gives
$\delta_1 = \mathtt{444}$ and $\delta_2 = \mathtt{144}$. -/
theorem not_exists_linear_delta1_firstActualNecklace :
    [1, 4, 4] = firstActualNecklace 4 3 9 ∧
      [1, 4, 4] ∈ lowerWeightStrings 4 3 9 ∧
      [1, 4, 4] ∉ (Finset.range 3).image (boundedWraparound 4 3 9) ∧
      beta1 4 3 [1, 4, 4] = [1, 4, 3] ∧
      (¬ ∃ δ ∈ lowerWeightNecklaces 4 3 9, δ ≤ beta1 4 3 [1, 4, 4]) ∧
      delta1 4 3 9 [1, 4, 4] = [4, 4, 4] ∧
      delta2 4 3 9 [1, 4, 4] = [1, 4, 4] := by
  set s : List ℕ := [1, 4, 4]
  have hfirst : s = firstActualNecklace 4 3 9 := by
    rw [firstActualNecklace_def, lowerWeightNecklaces_four_three_nine]; rfl
  have hs_lws : s ∈ lowerWeightStrings 4 3 9 :=
    mem_lowerWeightStrings_iff.mpr ⟨⟨rfl, by decide⟩, by rw [weight_def]; decide⟩
  have hs_kary : s ∈ karyStrings 4 3 := mem_karyStrings_iff.mpr ⟨rfl, by decide⟩
  have hwrap : s ∉ (Finset.range 3).image (boundedWraparound 4 3 9) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, hj, heq⟩
    have hj3 : j < 3 := Finset.mem_range.mp hj
    rw [boundedWraparound_def, ← hfirst] at heq
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> revert heq <;> decide
  have hsplit : splitIdx s = 0 :=
    (splitIdx_eq_zero_iff (by decide)).mpr (isNecklace_iff_forall_lt.mpr (by decide))
  have hp : splitP s = [] := by rw [splitP_def, hsplit]; rfl
  have hq : splitQ s = s := by rw [splitQ_def, hsplit]; rfl
  have hgap : ∀ γ ∈ necklaces 4 3, ¬ ([1, 4, 3] < γ ∧ γ < [1, 4, 4]) := by
    intro γ hγ ⟨h1, h2⟩
    rcases mem_karyStrings_iff.mp (mem_necklaces_iff.mp hγ).1 with ⟨hlen, _⟩
    rcases γ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
    rw [list3_lt_iff] at h1 h2; omega
  have hu : [1, 4, 3] ∈ necklaces 4 3 := mem_necklaces_iff.mpr
    ⟨mem_karyStrings_iff.mpr ⟨rfl, by decide⟩, isNecklace_iff_forall_lt.mpr (by decide)⟩
  have hv : [1, 4, 4] ∈ necklaces 4 3 := mem_necklaces_iff.mpr
    ⟨hs_kary, isNecklace_iff_forall_lt.mpr (by decide)⟩
  rcases beta_eq_of_adjacent_necklaces (by omega) (by omega) hs_kary hu hv (by decide) hgap
    (by rw [hp]; exact List.nil_suffix) (by rw [hq]) with ⟨hb1, _⟩
  have hno : ¬ ∃ δ ∈ lowerWeightNecklaces 4 3 9, δ ≤ beta1 4 3 s := by
    rintro ⟨δ, hδ, hle⟩
    rw [lowerWeightNecklaces_four_three_nine] at hδ
    rw [hb1] at hle
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
    rcases hδ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert hle <;> decide
  rcases delta2_spec (by omega) (by omega) (by omega : 9 < 4 * 3) hs_lws hwrap with
    ⟨i₂, hi₂, _, hδ2, _, hδ1, _, _, _, hiff⟩
  have hi₂0 : i₂ = 0 := hiff.mp hfirst
  have hlen8 : (lowerWeightNecklaces 4 3 9).length = 8 := by
    rw [lowerWeightNecklaces_four_three_nine]; rfl
  have hδ1_eq : delta1 4 3 9 s = [4, 4, 4] := by
    have hget : delta1 4 3 9 s = (lowerWeightNecklaces 4 3 9).getD 7 [] := by
      rw [hδ1, getD_eq_getElem _ [] (by omega)]
      exact getElem_congr_idx _ (by rw [hi₂0, hlen8]) _
    rw [hget, lowerWeightNecklaces_four_three_nine]; rfl
  have hδ2_eq : delta2 4 3 9 s = [1, 4, 4] := by
    have hget : delta2 4 3 9 s = (lowerWeightNecklaces 4 3 9).getD 0 [] := by
      rw [hδ2, getD_eq_getElem _ [] (by omega)]
      exact getElem_congr_idx _ hi₂0 _
    rw [hget, lowerWeightNecklaces_four_three_nine]; rfl
  exact ⟨hfirst, hs_lws, hwrap, hb1, hno, hδ1_eq, hδ2_eq⟩

/-- Section example ($n = 3, k = 4, w = 9, \mathbf{s} = \mathtt{423}$):
$\mathrm{splitPQ}(\mathtt{423}) = (\mathtt{4}, \mathtt{23})$, $\beta_1 = \mathtt{224}$,
$\beta_2 = \mathtt{233}$, $\delta_1 = \mathtt{144}$, $\delta_2 = \mathtt{234}$, and
$\mathrm{boundedRank}(4, 3, 9, \mathtt{423}) = 3$. -/
theorem bounded_example_423 :
    splitPQ [4, 2, 3] = ([4], [2, 3]) ∧
      beta1 4 3 [4, 2, 3] = [2, 2, 4] ∧
      beta2 4 3 [4, 2, 3] = [2, 3, 3] ∧
      delta1 4 3 9 [4, 2, 3] = [1, 4, 4] ∧
      delta2 4 3 9 [4, 2, 3] = [2, 3, 4] ∧
      boundedRank 4 3 9 [4, 2, 3] = 3 ∧
      cyclicSubstring (boundedGranddaddy 4 3 9) 3 3 = [4, 2, 3] := by
  set s : List ℕ := [4, 2, 3]
  have hs_lws : s ∈ lowerWeightStrings 4 3 9 :=
    mem_lowerWeightStrings_iff.mpr ⟨⟨rfl, by decide⟩, by rw [weight_def]; decide⟩
  have hs_kary : s ∈ karyStrings 4 3 := mem_karyStrings_iff.mpr ⟨rfl, by decide⟩
  have hsplit : splitIdx s = 1 := by
    by_contra hne
    have hlt := splitIdx_lt_length (by decide : s ≠ [])
    have hneck := isNecklace_rotate_splitIdx (by decide : s ≠ [])
    have h0 : ¬ IsNecklace (s.rotate 0) := by rw [isNecklace_iff_forall_lt]; decide
    have h1 : IsNecklace (s.rotate 1) := by rw [isNecklace_iff_forall_lt]; decide
    have hle1 : splitIdx s ≤ 1 := splitIdx_le_of_isNecklace_rotate (by decide) h1
    rw [show splitIdx s = 0 by omega] at hneck; exact h0 hneck
  have hp : splitP s = [4] := by rw [splitP_def, hsplit]; rfl
  have hq : splitQ s = [2, 3] := by rw [splitQ_def, hsplit]; rfl
  have hgap : ∀ γ ∈ necklaces 4 3, ¬ ([2, 2, 4] < γ ∧ γ < [2, 3, 3]) := by
    intro γ hγ ⟨h1, h2⟩
    rcases mem_karyStrings_iff.mp (mem_necklaces_iff.mp hγ).1 with ⟨hlen, hsym⟩
    have hneck := isNecklace_iff_forall_lt.mp (mem_necklaces_iff.mp hγ).2
    rcases γ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
    rw [list3_lt_iff] at h1 h2
    have hc4 : c ≤ 4 := (hsym c (by simp)).2
    have hrot2 : [a, b, c] ≤ [c, a, b] := hneck.2 2 (by simp)
    rcases (by omega : a = 2 ∧ b = 3 ∧ c < 3) with ⟨rfl, rfl, hc⟩
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> revert hrot2 <;> decide
  have hu : [2, 2, 4] ∈ necklaces 4 3 := mem_necklaces_iff.mpr
    ⟨mem_karyStrings_iff.mpr ⟨rfl, by decide⟩, isNecklace_iff_forall_lt.mpr (by decide)⟩
  have hv : [2, 3, 3] ∈ necklaces 4 3 := mem_necklaces_iff.mpr
    ⟨mem_karyStrings_iff.mpr ⟨rfl, by decide⟩, isNecklace_iff_forall_lt.mpr (by decide)⟩
  rcases beta_eq_of_adjacent_necklaces (by omega) (by omega) hs_kary hu hv (by decide) hgap
    (by rw [hp]; exact ⟨[2, 2], rfl⟩) (by rw [hq]; exact ⟨[3], rfl⟩) with
    ⟨hb1, hb2⟩
  have hwrap : s ∉ (Finset.range 3).image (boundedWraparound 4 3 9) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, hj, heq⟩
    have hj3 : j < 3 := Finset.mem_range.mp hj
    rw [boundedWraparound_def, firstActualNecklace_def, lowerWeightNecklaces_four_three_nine] at heq
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> revert heq <;> decide
  have hne_first : s ≠ firstActualNecklace 4 3 9 := by
    rw [firstActualNecklace_def, lowerWeightNecklaces_four_three_nine]; decide
  have hlen8 : (lowerWeightNecklaces 4 3 9).length = 8 := by
    rw [lowerWeightNecklaces_four_three_nine]; rfl
  rcases delta2_spec (by omega) (by omega) (by omega : 9 < 4 * 3) hs_lws hwrap with
    ⟨i₂, hi₂, hi₂_min, hδ2, _, _, hβ2_le, _, _, hiff⟩
  have hi₂_pos : 0 < i₂ := Nat.pos_of_ne_zero (mt hiff.mpr hne_first)
  have hi₂_le1 : i₂ ≤ 1 := by
    by_contra hgt
    have hlt := hi₂_min 1 (by omega)
    rw [← getD_eq_getElem _ [] (by omega), lowerWeightNecklaces_four_three_nine, hb2] at hlt
    revert hlt; decide
  have hi₂_eq1 : i₂ = 1 := by omega
  have hδ2_eq : delta2 4 3 9 s = [2, 3, 4] := by
    have hget : delta2 4 3 9 s = (lowerWeightNecklaces 4 3 9).getD 1 [] := by
      rw [hδ2, getD_eq_getElem _ [] (by omega)]
      exact getElem_congr_idx _ hi₂_eq1 _
    rw [hget, lowerWeightNecklaces_four_three_nine]; rfl
  rcases delta1_spec_of_ne_firstActualNecklace (by omega) (by omega) (by omega : 9 < 4 * 3)
    hs_lws hwrap hne_first with ⟨i₁, hi₁, _, hδ1, hδ2', _, _, _, _⟩
  have hi₁_eq0 : i₁ = 0 := by
    by_contra hi₁_ne0
    have hlt := pairwise_lt_getElem (pairwise_lt_lowerWeightNecklaces 4 3 9) (a := 1)
      (b := i₁ + 1) (by omega) (by omega)
    rw [← hδ2', hδ2_eq, ← getD_eq_getElem _ [] (by omega),
      lowerWeightNecklaces_four_three_nine] at hlt
    revert hlt; decide
  have hδ1_eq : delta1 4 3 9 s = [1, 4, 4] := by
    have hget : delta1 4 3 9 s = (lowerWeightNecklaces 4 3 9).getD 0 [] := by
      rw [hδ1, getD_eq_getElem _ [] (by omega)]
      exact getElem_congr_idx _ hi₁_eq0 _
    rw [hget, lowerWeightNecklaces_four_three_nine]; rfl
  have hct : countT 4 3 9 [2, 3, 3] = 3 := by
    rw [← hb2, ← countT_delta2_eq_countT_beta2 (by omega) (by omega) (by omega : 9 < 4 * 3)
      hs_lws hwrap, hδ2_eq]
    have h1lt : 1 < (lowerWeightNecklaces 4 3 9).length := by omega
    have hL1 : (lowerWeightNecklaces 4 3 9)[1]'h1lt = [2, 3, 4] := by
      rw [← getD_eq_getElem _ [] h1lt, lowerWeightNecklaces_four_three_nine]; rfl
    rw [← hL1, countT_eq_length_flatten_take 4 (by omega) 9 h1lt,
      lowerWeightNecklaces_four_three_nine]
    simp [ap_144]
  have hrank : boundedRank 4 3 9 s = 3 := by
    rw [boundedRank_of_notMem_wraparound (by omega : 9 < 4 * 3) hwrap, hb2, hct, hp]; rfl
  exact ⟨by rw [splitPQ_def, hp, hq], hb1, hb2, hδ1_eq, hδ2_eq, hrank,
    by rw [boundedGranddaddy_four_three_nine, cyclicSubstring_def]; rfl⟩

end Papers.arxiv_2603_11934
