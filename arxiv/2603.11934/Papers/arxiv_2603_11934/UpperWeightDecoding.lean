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

public import Papers.arxiv_2603_11934.DecodingComplexity

/-!
# Upper-Weight Bounded De Bruijn Decoding and Section 2.1 Examples

Formalizes the concrete Section 2.1 bounded-weight examples (`subset.tex:237, 248, 252`) and the
full Section 5 complement reduction (`\label{sec:upper}`, `subset.tex:615–635`) reducing universal
cycle construction, ranking, and unranking for $\mathbf{S}_k(n, w_\downarrow)$ to
$\mathbf{S}_k(n, (kn - w + n)^\uparrow)$ via symbolwise complementation $\mathrm{comp}(\mathbf{s})$.

## Main declarations

- `Papers.arxiv_2603_11934.lowerWeightNecklaces_two_four_six`,
  `Papers.arxiv_2603_11934.boundedGranddaddy_two_four_six`,
  `Papers.arxiv_2603_11934.not_isUniversalCycle_upper_two_four_six`.
- `Papers.arxiv_2603_11934.compSym`, `Papers.arxiv_2603_11934.compWord`,
  `Papers.arxiv_2603_11934.mem_upperWeightStrings_iff_compWord_mem_lowerWeightStrings`,
  `Papers.arxiv_2603_11934.cardUpperWeightStrings_eq_cardLowerWeightStrings`.
- `Papers.arxiv_2603_11934.upperGranddaddy`,
  `Papers.arxiv_2603_11934.isUniversalCycle_upperGranddaddy`,
  `Papers.arxiv_2603_11934.list_isUniversalCycleFor_upperGranddaddy`.
- `Papers.arxiv_2603_11934.upperRank`, `Papers.arxiv_2603_11934.upperUnrank`,
  `Papers.arxiv_2603_11934.dpSpaceUpperRank`, `Papers.arxiv_2603_11934.dpStepsUpperRank`,
  `Papers.arxiv_2603_11934.dpSpaceUpperUnrank`, `Papers.arxiv_2603_11934.dpStepsUpperUnrank`.
- `Papers.arxiv_2603_11934.upper_decoding_corollary`,
  `Papers.arxiv_2603_11934.upper_decoding_corollary_all`,
  `Papers.arxiv_2603_11934.compWord_example_12443`.

## Source correspondence

- `subset.tex` (`arXiv:2603.11934v1`):
  - Section 2.1 (lines 237, 248, 252): $\mathbf{N}_2(4, 6^\uparrow)$,
    $\mathcal{G}_2(4, 6^\uparrow)$, and the non-universal-cycle counterexample for
    $\mathbf{S}_2(4, 6_\downarrow)$.
  - Section 5 (`\label{sec:upper}`, lines 615–635): complement $\mathrm{comp}$, Example at
    `subset.tex:623`, $\mathcal{G}_k(n, w_\downarrow)$, and Corollary `\ref{cor:S2}`
    (`subset.tex:632`).

## Formalization Notes

- Section 5 (`subset.tex:629`) writes `\comp(\mathcal{G}_k(n,kn-w+n)^\uparrow)` with a misplaced
  closing parenthesis; the intended expression `\comp(\mathcal{G}_k(n,(kn-w+n)^\uparrow))` is
  formalized in `upperGranddaddy`.
-/

public section

namespace Papers.arxiv_2603_11934

/-! ### Section 2.1 concrete examples -/

private theorem eq_of_pairwise_lt_of_mem_iff_u {l₁ l₂ : List (List ℕ)}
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

private theorem ap_eq_of_lyndon_wordPow_u {t s : List ℕ} {j : ℕ}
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

/-- Section 2.1 example (`subset.tex:237`):
$\mathbf{N}_2(4, 6^\uparrow) = (\mathtt{1122}, \mathtt{1212}, \mathtt{1222}, \mathtt{2222})$. -/
theorem lowerWeightNecklaces_two_four_six :
    lowerWeightNecklaces 2 4 6 =
      [[1, 1, 2, 2], [1, 2, 1, 2], [1, 2, 2, 2], [2, 2, 2, 2]] := by
  refine eq_of_pairwise_lt_of_mem_iff_u (pairwise_lt_lowerWeightNecklaces 2 4 6) (by decide)
    fun x ↦ ?_
  rw [mem_lowerWeightNecklaces_iff, mem_lowerWeightStrings_iff, isNecklace_iff_forall_lt]
  constructor
  · rintro ⟨⟨⟨hlen, hsym⟩, hwt⟩, hneck⟩
    rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨_, _⟩⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · have ha : a = 1 ∨ a = 2 := by have := hsym a (by simp); omega
      have hb : b = 1 ∨ b = 2 := by have := hsym b (by simp); omega
      have hc : c = 1 ∨ c = 2 := by have := hsym c (by simp); omega
      have hd : d = 1 ∨ d = 2 := by have := hsym d (by simp); omega
      have hwt' : 6 ≤ a + (b + (c + d)) := by simpa [weight_def] using hwt
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
        (try omega) <;> revert hneck <;> decide
    · simp at hlen
  · intro hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      refine ⟨⟨⟨rfl, by decide⟩, by rw [weight_def]; decide⟩, by decide⟩

private theorem ap_1122 : ap [1, 1, 2, 2] = [1, 1, 2, 2] :=
  ap_eq_of_lyndon_wordPow_u (by decide) (j := 1) le_rfl (wordPow_one _)

private theorem ap_1212 : ap [1, 2, 1, 2] = [1, 2] :=
  ap_eq_of_lyndon_wordPow_u (by decide) (j := 2) (by omega) (by rw [wordPow_def]; decide)

private theorem ap_1222 : ap [1, 2, 2, 2] = [1, 2, 2, 2] :=
  ap_eq_of_lyndon_wordPow_u (by decide) (j := 1) le_rfl (wordPow_one _)

private theorem ap_2222 : ap [2, 2, 2, 2] = [2] := ap_replicate (n := 4) (by omega) 2

/-- Section 2.1 example (`subset.tex:248`):
$\mathcal{G}_2(4, 6^\uparrow) = \mathtt{1122 \cdot 12 \cdot 1222 \cdot 2}$. -/
theorem boundedGranddaddy_two_four_six :
    boundedGranddaddy 2 4 6 = [1, 1, 2, 2, 1, 2, 1, 2, 2, 2, 2] := by
  rw [boundedGranddaddy_def, lowerWeightNecklaces_two_four_six]
  simp only [List.map_cons, List.map_nil, ap_1122, ap_1212, ap_1222, ap_2222]
  rfl

/-- Section 2.1 counterexample (`subset.tex:252`): concatenating aperiodic prefixes of necklaces
in $\mathbf{S}_2(4, 6_\downarrow)$ gives $\mathtt{1 \cdot 1112 \cdot 1122 \cdot 12}$, which omits
$\mathtt{2211} \in \mathbf{S}_2(4, 6_\downarrow)$ and is therefore not a universal cycle for
$\mathbf{S}_2(4, 6_\downarrow)$. -/
theorem not_isUniversalCycle_upper_two_four_six :
    [2, 2, 1, 1] ∈ upperWeightStrings 2 4 6 ∧
      (∀ r, 1 ≤ r → r ≤ 11 →
        cyclicSubstring [1, 1, 1, 1, 2, 1, 1, 2, 2, 1, 2] 4 r ≠ [2, 2, 1, 1]) ∧
      ¬ IsUniversalCycle [1, 1, 1, 1, 2, 1, 1, 2, 2, 1, 2] 4 (upperWeightStrings 2 4 6) := by
  have hmem : [2, 2, 1, 1] ∈ upperWeightStrings 2 4 6 := by
    rw [mem_upperWeightStrings_iff]
    exact ⟨⟨rfl, by decide⟩, by rw [weight_def]; decide⟩
  have hmiss : ∀ r, 1 ≤ r → r ≤ 11 →
      cyclicSubstring [1, 1, 1, 1, 2, 1, 1, 2, 2, 1, 2] 4 r ≠ [2, 2, 1, 1] := by
    intro r hr1 hr2
    have hcases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨
        r = 9 ∨ r = 10 ∨ r = 11 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [cyclicSubstring_def] <;> decide
  refine ⟨hmem, hmiss, ?_⟩
  intro huc
  rcases (isUniversalCycle_iff.mp huc).2 [2, 2, 1, 1] hmem with ⟨r, ⟨⟨hr1, hr2⟩, hcs⟩, _⟩
  exact hmiss r hr1 (by simpa using hr2) hcs

/-! ### Section 5: Symbolwise complement and upper-weight bijection -/

/-- Complement of a symbol $x \in \{1, \ldots, k\}$: $k + 1 - x$. -/
def compSym (k x : ℕ) : ℕ := k + 1 - x

/-- Definitional unfolding of `compSym`. -/
theorem compSym_def (k x : ℕ) : compSym k x = k + 1 - x := by rfl

/-- Symbolwise complement is an involution on $\{1, \ldots, k\}$. -/
theorem compSym_compSym {k x : ℕ} (hx1 : 1 ≤ x) (hxk : x ≤ k) :
    compSym k (compSym k x) = x := by
  rw [compSym_def, compSym_def]
  omega

/-- Symbolwise complement preserves membership in $\{1, \ldots, k\}$ bijectively. -/
theorem compSym_bounds_iff {k x : ℕ} :
    (1 ≤ compSym k x ∧ compSym k x ≤ k) ↔ (1 ≤ x ∧ x ≤ k) := by
  rw [compSym_def]
  omega

/-- Complement $\mathrm{comp}(\mathbf{s})$ of a string $\mathbf{s}$ over $\{1, \ldots, k\}$,
replacing each symbol $x$ by $k + 1 - x$. -/
def compWord (k : ℕ) (s : List ℕ) : List ℕ := s.map (compSym k)

/-- Definitional unfolding of `compWord`. -/
theorem compWord_def (k : ℕ) (s : List ℕ) : compWord k s = s.map (compSym k) := by rfl

/-- Complement preserves string length. -/
@[simp, grind =] theorem length_compWord (k : ℕ) (s : List ℕ) :
    (compWord k s).length = s.length := by
  rw [compWord_def, List.length_map]

/-- Complement is an involution on strings whose symbols lie in $\{1, \ldots, k\}$. -/
theorem compWord_compWord {k : ℕ} {s : List ℕ} (hs : ∀ x ∈ s, 1 ≤ x ∧ x ≤ k) :
    compWord k (compWord k s) = s := by
  rw [compWord_def, compWord_def, List.map_map]
  conv_rhs => rw [← List.map_id s]
  exact List.map_congr_left fun x hx ↦ compSym_compSym (hs x hx).1 (hs x hx).2

/-- Weight of the complement: if all symbols of $\mathbf{s}$ satisfy $x \le k + 1$, then
$\mathrm{wt}(\mathrm{comp}(\mathbf{s})) = (k + 1) |\mathbf{s}| - \mathrm{wt}(\mathbf{s})$. -/
theorem weight_compWord {k : ℕ} {s : List ℕ} (hs : ∀ x ∈ s, x ≤ k + 1) :
    weight (compWord k s) = (k + 1) * s.length - weight s := by
  induction s with
  | nil => simp [compWord_def]
  | cons a t ih =>
    have ha : a ≤ k + 1 := hs a List.mem_cons_self
    have ht : ∀ x ∈ t, x ≤ k + 1 := fun x hx ↦ hs x (List.mem_cons_of_mem a hx)
    have hwt_t : weight t ≤ (k + 1) * t.length := by
      have hle := weight_le_of_getElem (s := t) (φ := List.replicate t.length (k + 1)) (by simp)
        fun i hi ↦ by rw [List.getElem_replicate]; exact ht _ (List.getElem_mem hi)
      simpa only [weight_replicate, Nat.mul_comm] using hle
    have hih := ih ht
    rw [compWord_def, List.map_cons, ← compWord_def, weight_cons, compSym_def, hih,
      List.length_cons, weight_cons, Nat.mul_succ]
    omega

/-- Complement maps $\mathbf{S}_k(n)$ bijectively onto itself (in fact unconditionally as a
membership equivalence). -/
theorem compWord_mem_karyStrings_iff {k n : ℕ} {s : List ℕ} :
    compWord k s ∈ karyStrings k n ↔ s ∈ karyStrings k n := by
  rw [mem_karyStrings_iff, mem_karyStrings_iff, length_compWord]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h x hx
    exact compSym_bounds_iff.mp
      (h (compSym k x) (by rw [compWord_def]; exact List.mem_map_of_mem hx))
  · intro h y hy
    rw [compWord_def] at hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact compSym_bounds_iff.mpr (h x hx)

/-- Fundamental upper/lower weight equivalence:
$\mathbf{s} \in \mathbf{S}_k(n, w_\downarrow) \iff
\mathrm{comp}(\mathbf{s}) \in \mathbf{S}_k(n, (kn - w + n)^\uparrow)$. -/
theorem mem_upperWeightStrings_iff_compWord_mem_lowerWeightStrings (k n w : ℕ) (s : List ℕ) :
    s ∈ upperWeightStrings k n w ↔ compWord k s ∈ lowerWeightStrings k n (k * n - w + n) := by
  rw [upperWeightStrings_def, lowerWeightStrings_def, Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨hs, hwt⟩
    have hcs : compWord k s ∈ karyStrings k n := compWord_mem_karyStrings_iff.mpr hs
    refine ⟨hcs, ?_⟩
    rcases mem_karyStrings_iff.mp hs with ⟨hlen, hsym⟩
    have hw_c : weight (compWord k s) = (k + 1) * n - weight s := by
      rw [weight_compWord (fun x hx ↦ by have := (hsym x hx).2; omega), hlen]
    have hbounds := weight_bounds_of_mem_karyStrings hs
    have hmul : (k + 1) * n = k * n + n := by ring
    omega
  · rintro ⟨hcs, hwt⟩
    have hs : s ∈ karyStrings k n := compWord_mem_karyStrings_iff.mp hcs
    refine ⟨hs, ?_⟩
    rcases mem_karyStrings_iff.mp hs with ⟨hlen, hsym⟩
    have hw_c : weight (compWord k s) = (k + 1) * n - weight s := by
      rw [weight_compWord (fun x hx ↦ by have := (hsym x hx).2; omega), hlen]
    have hbounds := weight_bounds_of_mem_karyStrings hs
    have hmul : (k + 1) * n = k * n + n := by ring
    omega

/-- Cardinality duality $|\mathbf{S}_k(n, w_\downarrow)| = S_k(n, (kn - w + n)^\uparrow)$. -/
theorem cardUpperWeightStrings_eq_cardLowerWeightStrings (k n w : ℕ) :
    cardUpperWeightStrings k n w = cardLowerWeightStrings k n (k * n - w + n) := by
  rw [cardUpperWeightStrings_def, cardLowerWeightStrings_def]
  refine Finset.card_bij (fun s _ ↦ compWord k s)
    (fun s hs ↦ (mem_upperWeightStrings_iff_compWord_mem_lowerWeightStrings k n w s).mp hs)
    (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_) (fun t ht ↦ ?_)
  · have h1 := (mem_upperWeightStrings_iff.mp hs₁).1.2
    have h2 := (mem_upperWeightStrings_iff.mp hs₂).1.2
    have := congrArg (compWord k) heq
    rwa [compWord_compWord h1, compWord_compWord h2] at this
  · have ht_sym := (mem_lowerWeightStrings_iff.mp ht).1.2
    refine ⟨compWord k t, ?_, compWord_compWord ht_sym⟩
    rw [mem_upperWeightStrings_iff_compWord_mem_lowerWeightStrings, compWord_compWord ht_sym]
    exact ht

/-- Section 5 worked example (`subset.tex:623`): for $n = 5, k = 4$, $\mathbf{s} = \mathtt{12443}$
has weight $14$, and $\mathrm{comp}(\mathbf{s}) = \mathtt{43112}$ has weight $11$. -/
theorem compWord_example_12443 :
    weight [1, 2, 4, 4, 3] = 14 ∧
      compWord 4 [1, 2, 4, 4, 3] = [4, 3, 1, 1, 2] ∧
      weight (compWord 4 [1, 2, 4, 4, 3]) = 11 := by
  refine ⟨by rw [weight_def]; decide, by rw [compWord_def]; decide,
    by rw [compWord_def, weight_def]; decide⟩

/-! ### Upper-weight Granddaddy cycle $\mathcal{G}_k(n, w_\downarrow)$ -/

/-- The upper-weight bounded de Bruijn sequence
$\mathcal{G}_k(n, w_\downarrow) = \mathrm{comp}(\mathcal{G}_k(n, (kn - w + n)^\uparrow))$. -/
def upperGranddaddy (k n w : ℕ) : List ℕ :=
  compWord k (boundedGranddaddy k n (k * n - w + n))

/-- Definitional unfolding of `upperGranddaddy`. -/
theorem upperGranddaddy_def (k n w : ℕ) :
    upperGranddaddy k n w = compWord k (boundedGranddaddy k n (k * n - w + n)) := by rfl

/-- For $1 \le n$, $|\mathcal{G}_k(n, w_\downarrow)| = |\mathbf{S}_k(n, w_\downarrow)|$. -/
theorem length_upperGranddaddy (k : ℕ) {n : ℕ} (hn : 1 ≤ n) (w : ℕ) :
    (upperGranddaddy k n w).length = cardUpperWeightStrings k n w := by
  rw [upperGranddaddy_def, length_compWord, length_boundedGranddaddy k hn,
    cardUpperWeightStrings_eq_cardLowerWeightStrings]

/-- Complement commutes with taking length-$n$ cyclic substrings on any nonempty sequence. -/
theorem cyclicSubstring_compWord {k : ℕ} {U : List ℕ} (hU : 1 ≤ U.length) (n r : ℕ) :
    cyclicSubstring (compWord k U) n r = compWord k (cyclicSubstring U n r) := by
  rw [cyclicSubstring_def, cyclicSubstring_def]
  conv_rhs => rw [compWord_def, List.map_map]
  refine List.map_congr_left fun i _ ↦ ?_
  have hlt : (r - 1 + i) % U.length < U.length := Nat.mod_lt _ hU
  have hlen : (compWord k U).length = U.length := length_compWord k U
  simp only [Function.comp_apply]
  rw [hlen, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [hlen]; exact hlt),
    List.getElem?_eq_getElem hlt, Option.getD_some, Option.getD_some]
  simp only [compWord_def, List.getElem_map]

/-- For all $1 \le k$, $1 \le n$, and $w$, $\mathcal{G}_k(n, w_\downarrow)$ is a universal cycle
for $\mathbf{S}_k(n, w_\downarrow)$. -/
theorem isUniversalCycle_upperGranddaddy {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (w : ℕ) :
    IsUniversalCycle (upperGranddaddy k n w) n (upperWeightStrings k n w) := by
  have hlow := isUniversalCycle_boundedGranddaddy hk hn (k * n - w + n)
  rw [isUniversalCycle_iff] at hlow ⊢
  refine ⟨?_, ?_⟩
  · rw [length_upperGranddaddy k hn w, cardUpperWeightStrings_def]
  · intro s hs
    have hcs : compWord k s ∈ lowerWeightStrings k n (k * n - w + n) :=
      (mem_upperWeightStrings_iff_compWord_mem_lowerWeightStrings k n w s).mp hs
    have hcard_pos : 0 < (lowerWeightStrings k n (k * n - w + n)).card :=
      Finset.card_pos.mpr ⟨_, hcs⟩
    have hU_pos : 1 ≤ (boundedGranddaddy k n (k * n - w + n)).length := by
      rw [hlow.1]; exact hcard_pos
    have hlen_eq : (upperGranddaddy k n w).length =
        (boundedGranddaddy k n (k * n - w + n)).length := by
      rw [upperGranddaddy_def, length_compWord]
    have hsym_s := (mem_upperWeightStrings_iff.mp hs).1.2
    rcases hlow.2 (compWord k s) hcs with ⟨r, ⟨hr, hcs_eq⟩, huniq⟩
    refine ⟨r, ⟨by rwa [hlen_eq], ?_⟩, ?_⟩
    · rw [upperGranddaddy_def, cyclicSubstring_compWord hU_pos, hcs_eq, compWord_compWord hsym_s]
    · intro r' ⟨hr', hcs'⟩
      refine huniq r' ⟨by rwa [← hlen_eq], ?_⟩
      rw [upperGranddaddy_def, cyclicSubstring_compWord hU_pos] at hcs'
      have hsym_cs : ∀ x ∈ cyclicSubstring (boundedGranddaddy k n (k * n - w + n)) n r',
          1 ≤ x ∧ x ≤ k := by
        intro x hx
        have hmem_c : compSym k x ∈ s := by
          rw [← hcs', compWord_def]
          exact List.mem_map_of_mem hx
        exact compSym_bounds_iff.mp (hsym_s _ hmem_c)
      have hinv := congrArg (compWord k) hcs'
      rwa [compWord_compWord hsym_cs] at hinv

/-- Bridge to `PaperLib.Combinatorics.Words.DeBruijnCycle`: for $1 \le k$, $1 \le n$, and
$n \le w$, $\mathcal{G}_k(n, w_\downarrow)$ satisfies
`List.IsUniversalCycleFor (upperWeightStrings k n w) n`. -/
theorem list_isUniversalCycleFor_upperGranddaddy {k n w : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hw : n ≤ w) :
    (upperGranddaddy k n w).IsUniversalCycleFor (upperWeightStrings k n w) n := by
  have hrep : List.replicate n 1 ∈ upperWeightStrings k n w := by
    rw [mem_upperWeightStrings_iff]
    refine ⟨⟨List.length_replicate, fun x hx ↦ ?_⟩, ?_⟩
    · rw [List.eq_of_mem_replicate hx]; exact ⟨le_rfl, hk⟩
    · rw [weight_replicate, Nat.mul_one]; exact hw
  have hpos : 0 < (upperWeightStrings k n w).card := Finset.card_pos.mpr ⟨_, hrep⟩
  have hlen : ∀ s ∈ upperWeightStrings k n w, s.length = n := fun _ hs ↦
    (mem_upperWeightStrings_iff.mp hs).1.1
  exact (isUniversalCycle_iff_list_isUniversalCycleFor hpos hlen).mp
    (isUniversalCycle_upperGranddaddy hk hn w)

/-! ### Ranking, unranking, and Corollary `\ref{cor:S2}` -/

private theorem dual_weight_le {k n w : ℕ} (hk : 1 ≤ k) (hw : n ≤ w) :
    k * n - w + n ≤ k * n := by
  have hn_le_kn : n ≤ k * n := by
    calc n = 1 * n := (Nat.one_mul n).symm
      _ ≤ k * n := Nat.mul_le_mul_right n hk
  omega

/-- DP ranking function for $\mathcal{G}_k(n, w_\downarrow)$: ranks $\mathbf{s}$ by returning
the rank of $\mathrm{comp}(\mathbf{s})$ in $\mathcal{G}_k(n, (kn - w + n)^\uparrow)$. -/
def upperRank (k n w : ℕ) (s : List ℕ) : ℕ :=
  boundedRankDP k n (k * n - w + n) (compWord k s)

/-- Definitional unfolding of `upperRank`. -/
theorem upperRank_def (k n w : ℕ) (s : List ℕ) :
    upperRank k n w s = boundedRankDP k n (k * n - w + n) (compWord k s) := by rfl

/-- Correctness of `upperRank` on $\mathbf{S}_k(n, w_\downarrow)$. -/
theorem upperRank_spec {k n w : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {s : List ℕ}
    (hs : s ∈ upperWeightStrings k n w) :
    1 ≤ upperRank k n w s ∧
      upperRank k n w s ≤ cardUpperWeightStrings k n w ∧
      cyclicSubstring (upperGranddaddy k n w) n (upperRank k n w s) = s := by
  have hcs : compWord k s ∈ lowerWeightStrings k n (k * n - w + n) :=
    (mem_upperWeightStrings_iff_compWord_mem_lowerWeightStrings k n w s).mp hs
  rcases boundedRankDP_spec hk hn hcs with ⟨h1, h2, h3⟩
  have hU_pos : 1 ≤ (boundedGranddaddy k n (k * n - w + n)).length := by
    rw [length_boundedGranddaddy k hn, cardLowerWeightStrings_def]
    exact Finset.card_pos.mpr ⟨_, hcs⟩
  have hsym := (mem_upperWeightStrings_iff.mp hs).1.2
  refine ⟨h1, ?_, ?_⟩
  · rwa [cardUpperWeightStrings_eq_cardLowerWeightStrings]
  · rw [upperRank_def, upperGranddaddy_def, cyclicSubstring_compWord hU_pos, h3,
      compWord_compWord hsym]

/-- Uniqueness of `upperRank`: any valid cyclic occurrence of $\mathbf{s}$ in
$\mathcal{G}_k(n, w_\downarrow)$ occurs at index `upperRank k n w s`. -/
theorem upperRank_unique {k n w r : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {s : List ℕ}
    (hs : s ∈ upperWeightStrings k n w) (hr1 : 1 ≤ r)
    (hr2 : r ≤ cardUpperWeightStrings k n w)
    (hcs : cyclicSubstring (upperGranddaddy k n w) n r = s) :
    r = upperRank k n w s := by
  have huc := isUniversalCycle_upperGranddaddy hk hn w
  rcases (isUniversalCycle_iff.mp huc).2 s hs with ⟨r₀, _, huniq⟩
  have hlen : (upperGranddaddy k n w).length = cardUpperWeightStrings k n w :=
    length_upperGranddaddy k hn w
  rcases upperRank_spec hk hn hs with ⟨ha1, ha2, ha3⟩
  have h1 := huniq r ⟨⟨hr1, hlen ▸ hr2⟩, hcs⟩
  have h2 := huniq (upperRank k n w s) ⟨⟨ha1, hlen ▸ ha2⟩, ha3⟩
  exact h1.trans h2.symm

/-- DP unranking function for $\mathcal{G}_k(n, w_\downarrow)$: returns the complement of the
rank-$r$ string in $\mathcal{G}_k(n, (kn - w + n)^\uparrow)$. -/
def upperUnrank (k n w r : ℕ) : List ℕ :=
  compWord k (boundedUnrankDP k n (k * n - w + n) r)

/-- Definitional unfolding of `upperUnrank`. -/
theorem upperUnrank_def (k n w r : ℕ) :
    upperUnrank k n w r = compWord k (boundedUnrankDP k n (k * n - w + n) r) := by rfl

/-- Correctness of `upperUnrank` on valid ranks $1 \le r \le |\mathbf{S}_k(n, w_\downarrow)|$. -/
theorem upperUnrank_spec {k n w r : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hw : n ≤ w)
    (hr1 : 1 ≤ r) (hr2 : r ≤ cardUpperWeightStrings k n w) :
    upperUnrank k n w r ∈ upperWeightStrings k n w ∧
      cyclicSubstring (upperGranddaddy k n w) n r = upperUnrank k n w r := by
  have hdw : k * n - w + n ≤ k * n := dual_weight_le hk hw
  have hr2' : r ≤ cardLowerWeightStrings k n (k * n - w + n) := by
    rwa [← cardUpperWeightStrings_eq_cardLowerWeightStrings]
  rcases boundedUnrankDP_spec hk hn hdw hr1 hr2' with ⟨hmem, hcs⟩
  have hsym := (mem_lowerWeightStrings_iff.mp hmem).1.2
  have hU_pos : 1 ≤ (boundedGranddaddy k n (k * n - w + n)).length := by
    rw [length_boundedGranddaddy k hn, cardLowerWeightStrings_def]
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  refine ⟨?_, ?_⟩
  · rw [mem_upperWeightStrings_iff_compWord_mem_lowerWeightStrings, upperUnrank_def,
      compWord_compWord hsym]
    exact hmem
  · rw [upperGranddaddy_def, upperUnrank_def, cyclicSubstring_compWord hU_pos, hcs]

/-- Left-inverse property: ranking the unranked string recovers $r$. -/
theorem upperRank_upperUnrank {k n w r : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hw : n ≤ w)
    (hr1 : 1 ≤ r) (hr2 : r ≤ cardUpperWeightStrings k n w) :
    upperRank k n w (upperUnrank k n w r) = r := by
  rcases upperUnrank_spec hk hn hw hr1 hr2 with ⟨hmem, hcs⟩
  exact (upperRank_unique hk hn hmem hr1 hr2 hcs).symm

/-- Right-inverse property: unranking the rank of $\mathbf{s}$ recovers $\mathbf{s}$. -/
theorem upperUnrank_upperRank {k n w : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hw : n ≤ w) {s : List ℕ}
    (hs : s ∈ upperWeightStrings k n w) :
    upperUnrank k n w (upperRank k n w s) = s := by
  rcases upperRank_spec hk hn hs with ⟨h1, h2, h3⟩
  rcases upperUnrank_spec hk hn hw h1 h2 with ⟨_, hcs⟩
  exact hcs.symm.trans h3

/-- Space bound (number of machine words) for `upperRank k n w s`: `dpSpaceRank k n` plus
$n$ words for the complemented string. -/
def dpSpaceUpperRank (k n : ℕ) : ℕ := dpSpaceRank k n + n

/-- Definitional unfolding of `dpSpaceUpperRank`. -/
theorem dpSpaceUpperRank_def (k n : ℕ) : dpSpaceUpperRank k n = dpSpaceRank k n + n := by rfl

/-- Time bound (elementary operations) for `upperRank k n w s`: `dpStepsRank k n` plus
$n$ operations to compute `compWord k s`. -/
def dpStepsUpperRank (k n : ℕ) : ℕ := dpStepsRank k n + n

/-- Definitional unfolding of `dpStepsUpperRank`. -/
theorem dpStepsUpperRank_def (k n : ℕ) : dpStepsUpperRank k n = dpStepsRank k n + n := by rfl

/-- Exact instrumented operation count executed by `upperRank k n w s`. -/
def upperRankSteps (k n w : ℕ) (s : List ℕ) : ℕ :=
  boundedRankDPSteps k n (k * n - w + n) (compWord k s) + s.length

/-- Coupled step bound for `upperRank`: for all $1 \le k$, $1 \le n$, and
$\mathbf{s} \in \mathbf{S}_k(n, w_\downarrow)$, `upperRankSteps k n w s ≤ dpStepsUpperRank k n`. -/
theorem upperRankSteps_le_dpStepsUpperRank {k n w : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {s : List ℕ} (hs : s ∈ upperWeightStrings k n w) :
    upperRankSteps k n w s ≤ dpStepsUpperRank k n := by
  have hslen : s.length = n := (mem_upperWeightStrings_iff.mp hs).1.1
  have hcomp : compWord k s ∈ lowerWeightStrings k n (k * n - w + n) :=
    (mem_upperWeightStrings_iff_compWord_mem_lowerWeightStrings k n w s).mp hs
  have hsteps := boundedRankDPSteps_le_dpStepsRank hk hn hcomp
  rw [upperRankSteps, dpStepsUpperRank_def, hslen]
  exact Nat.add_le_add_right hsteps n

/-- Space bound (number of machine words) for `upperUnrank k n w r`: `dpSpaceUnrank k n` plus
$n$ words for the complemented output string. -/
def dpSpaceUpperUnrank (k n : ℕ) : ℕ := dpSpaceUnrank k n + n

/-- Definitional unfolding of `dpSpaceUpperUnrank`. -/
theorem dpSpaceUpperUnrank_def (k n : ℕ) :
    dpSpaceUpperUnrank k n = dpSpaceUnrank k n + n := by rfl

/-- Time bound (elementary operations) for `upperUnrank k n w r`: `dpStepsUnrank k n` plus
$n$ operations to complement the output string. -/
def dpStepsUpperUnrank (k n : ℕ) : ℕ := dpStepsUnrank k n + n

/-- Definitional unfolding of `dpStepsUpperUnrank`. -/
theorem dpStepsUpperUnrank_def (k n : ℕ) :
    dpStepsUpperUnrank k n = dpStepsUnrank k n + n := by rfl

/-- Exact instrumented operation count executed by `upperUnrank k n w r`. -/
def upperUnrankSteps (k n w r : ℕ) : ℕ :=
  boundedUnrankDPSteps k n (k * n - w + n) r +
    (boundedUnrankDP k n (k * n - w + n) r).length

/-- Coupled step bound for `upperUnrank`: for all $1 \le k$, $1 \le n$, $n \le w$, and
$1 \le r \le |\mathbf{S}_k(n, w_\downarrow)|$,
`upperUnrankSteps k n w r ≤ dpStepsUpperUnrank k n`. -/
theorem upperUnrankSteps_le_dpStepsUpperUnrank {k n w r : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hw : n ≤ w) (hr1 : 1 ≤ r) (hr2 : r ≤ cardUpperWeightStrings k n w) :
    upperUnrankSteps k n w r ≤ dpStepsUpperUnrank k n := by
  have hdw : k * n - w + n ≤ k * n := dual_weight_le hk hw
  have hr2' : r ≤ cardLowerWeightStrings k n (k * n - w + n) := by
    rwa [← cardUpperWeightStrings_eq_cardLowerWeightStrings]
  have hmem := (boundedUnrankDP_spec hk hn hdw hr1 hr2').1
  have hlen : (boundedUnrankDP k n (k * n - w + n) r).length = n :=
    (mem_lowerWeightStrings_iff.mp hmem).1.1
  have hsteps := boundedUnrankDPSteps_le_dpStepsUnrank k n (k * n - w + n) r
  rw [upperUnrankSteps, dpStepsUpperUnrank_def, hlen]
  exact Nat.add_le_add_right hsteps n

private theorem n_le_n3_k {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) : n ≤ n ^ 3 * k := by
  calc n = n * 1 * 1 * 1 := by ring
    _ ≤ n * n * n * k := by gcongr
    _ = n ^ 3 * k := by ring

private theorem n_le_n3_k2 {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) : n ≤ n ^ 3 * k ^ 2 := by
  calc n = n * 1 * 1 * (1 * 1) := by ring
    _ ≤ n * n * n * (k * k) := by gcongr
    _ = n ^ 3 * k ^ 2 := by ring

private theorem n_le_n4_k2_max_clog {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    n ≤ n ^ 4 * k ^ 2 * max 1 (Nat.clog 2 k) := by
  calc n = n * 1 * 1 * 1 * (1 * 1) * 1 := by ring
    _ ≤ n * n * n * n * (k * k) * max 1 (Nat.clog 2 k) := by
        gcongr
        exact le_max_left 1 _
    _ = n ^ 4 * k ^ 2 * max 1 (Nat.clog 2 k) := by ring

/-- Space bound for `upperRank`: $\mathcal{O}(n^3 k)$. -/
theorem dpSpaceUpperRank_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    dpSpaceUpperRank k n ≤ 21 * n ^ 3 * k := by
  calc dpSpaceUpperRank k n = dpSpaceRank k n + n := dpSpaceUpperRank_def k n
    _ ≤ 20 * n ^ 3 * k + n ^ 3 * k := Nat.add_le_add (dpSpaceRank_le hk hn) (n_le_n3_k hk hn)
    _ = 21 * n ^ 3 * k := by ring

/-- Time bound for `upperRank`: $\mathcal{O}(n^3 k^2)$. -/
theorem dpStepsUpperRank_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    dpStepsUpperRank k n ≤ 66 * n ^ 3 * k ^ 2 := by
  calc dpStepsUpperRank k n = dpStepsRank k n + n := dpStepsUpperRank_def k n
    _ ≤ 65 * n ^ 3 * k ^ 2 + n ^ 3 * k ^ 2 :=
        Nat.add_le_add (dpStepsRank_le hk hn) (n_le_n3_k2 hk hn)
    _ = 66 * n ^ 3 * k ^ 2 := by ring

/-- Coupled $\mathcal{O}(n^3 k^2)$ running-time bound on the actual execution steps of
`upperRank`. -/
theorem upperRankSteps_le {k n w : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {s : List ℕ}
    (hs : s ∈ upperWeightStrings k n w) :
    upperRankSteps k n w s ≤ 66 * n ^ 3 * k ^ 2 :=
  (upperRankSteps_le_dpStepsUpperRank hk hn hs).trans (dpStepsUpperRank_le hk hn)

/-- Space bound for `upperUnrank`: $\mathcal{O}(n^3 k)$. -/
theorem dpSpaceUpperUnrank_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    dpSpaceUpperUnrank k n ≤ 26 * n ^ 3 * k := by
  calc dpSpaceUpperUnrank k n = dpSpaceUnrank k n + n := dpSpaceUpperUnrank_def k n
    _ ≤ 25 * n ^ 3 * k + n ^ 3 * k := Nat.add_le_add (dpSpaceUnrank_le hk hn) (n_le_n3_k hk hn)
    _ = 26 * n ^ 3 * k := by ring

/-- Time bound for `upperUnrank` ($1 < k$, $1 \le n$): $\mathcal{O}(n^4 k^2 \log k)$. -/
theorem dpStepsUpperUnrank_le {k n : ℕ} (hk : 1 < k) (hn : 1 ≤ n) :
    dpStepsUpperUnrank k n ≤ 251 * n ^ 4 * k ^ 2 * Nat.clog 2 k := by
  have hlog : 1 ≤ Nat.clog 2 k := by
    rw [Nat.clog_of_two_le (by omega) hk]
    omega
  have h2 : n ≤ n ^ 4 * k ^ 2 * Nat.clog 2 k := by
    calc n = n * 1 * 1 * 1 * (1 * 1) * 1 := by ring
      _ ≤ n * n * n * n * (k * k) * Nat.clog 2 k := by gcongr
      _ = n ^ 4 * k ^ 2 * Nat.clog 2 k := by ring
  calc dpStepsUpperUnrank k n = dpStepsUnrank k n + n := dpStepsUpperUnrank_def k n
    _ ≤ 250 * n ^ 4 * k ^ 2 * Nat.clog 2 k + n ^ 4 * k ^ 2 * Nat.clog 2 k :=
        Nat.add_le_add (dpStepsUnrank_le hk hn) h2
    _ = 251 * n ^ 4 * k ^ 2 * Nat.clog 2 k := by ring

/-- Uniform time bound for `upperUnrank` valid for all $1 \le k$ and $1 \le n$. -/
theorem dpStepsUpperUnrank_le_max {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    dpStepsUpperUnrank k n ≤ 251 * n ^ 4 * k ^ 2 * max 1 (Nat.clog 2 k) := by
  calc dpStepsUpperUnrank k n = dpStepsUnrank k n + n := dpStepsUpperUnrank_def k n
    _ ≤ 250 * n ^ 4 * k ^ 2 * max 1 (Nat.clog 2 k) + n ^ 4 * k ^ 2 * max 1 (Nat.clog 2 k) :=
        Nat.add_le_add (dpStepsUnrank_le_max hk hn) (n_le_n4_k2_max_clog hk hn)
    _ = 251 * n ^ 4 * k ^ 2 * max 1 (Nat.clog 2 k) := by ring

/-- Coupled $\mathcal{O}(n^4 k^2 \log k)$ running-time bound on the actual execution steps of
`upperUnrank` ($1 < k$, $1 \le n$). -/
theorem upperUnrankSteps_le {k n w r : ℕ} (hk : 1 < k) (hn : 1 ≤ n) (hw : n ≤ w)
    (hr1 : 1 ≤ r) (hr2 : r ≤ cardUpperWeightStrings k n w) :
    upperUnrankSteps k n w r ≤ 251 * n ^ 4 * k ^ 2 * Nat.clog 2 k :=
  (upperUnrankSteps_le_dpStepsUpperUnrank hk.le hn hw hr1 hr2).trans (dpStepsUpperUnrank_le hk hn)

/-- Uniform coupled running-time bound on the actual execution steps of `upperUnrank`
($1 \le k$, $1 \le n$). -/
theorem upperUnrankSteps_le_max {k n w r : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hw : n ≤ w)
    (hr1 : 1 ≤ r) (hr2 : r ≤ cardUpperWeightStrings k n w) :
    upperUnrankSteps k n w r ≤ 251 * n ^ 4 * k ^ 2 * max 1 (Nat.clog 2 k) :=
  (upperUnrankSteps_le_dpStepsUpperUnrank hk hn hw hr1 hr2).trans
    (dpStepsUpperUnrank_le_max hk hn)

/-- Corollary `\ref{cor:S2}` (`subset.tex:632`): for $1 < k$ and $1 \le n$, the universal cycle
$\mathcal{G}_k(n, w_\downarrow)$ for $\mathbf{S}_k(n, w_\downarrow)$ can be ranked in
$\mathcal{O}(n^3 k^2)$ time and unranked in $\mathcal{O}(n^4 k^2 \log k)$ time using
$\mathcal{O}(n^3 k)$ space (both abstract bounds and actual step counters `upperRankSteps` and
`upperUnrankSteps`). -/
theorem upper_decoding_corollary {k n : ℕ} (hk : 1 < k) (hn : 1 ≤ n) :
    dpSpaceUpperRank k n ≤ 21 * n ^ 3 * k ∧
      dpStepsUpperRank k n ≤ 66 * n ^ 3 * k ^ 2 ∧
      dpSpaceUpperUnrank k n ≤ 26 * n ^ 3 * k ∧
      dpStepsUpperUnrank k n ≤ 251 * n ^ 4 * k ^ 2 * Nat.clog 2 k ∧
      (∀ w, IsUniversalCycle (upperGranddaddy k n w) n (upperWeightStrings k n w)) ∧
      (∀ w s, s ∈ upperWeightStrings k n w →
        upperRankSteps k n w s ≤ 66 * n ^ 3 * k ^ 2 ∧
          1 ≤ upperRank k n w s ∧
          upperRank k n w s ≤ cardUpperWeightStrings k n w ∧
          cyclicSubstring (upperGranddaddy k n w) n (upperRank k n w s) = s) ∧
      (∀ w r, n ≤ w → 1 ≤ r → r ≤ cardUpperWeightStrings k n w →
        upperUnrankSteps k n w r ≤ 251 * n ^ 4 * k ^ 2 * Nat.clog 2 k ∧
          upperUnrank k n w r ∈ upperWeightStrings k n w ∧
          cyclicSubstring (upperGranddaddy k n w) n r = upperUnrank k n w r ∧
          upperRank k n w (upperUnrank k n w r) = r) := by
  refine ⟨dpSpaceUpperRank_le hk.le hn, dpStepsUpperRank_le hk.le hn,
    dpSpaceUpperUnrank_le hk.le hn, dpStepsUpperUnrank_le hk hn,
    fun w ↦ isUniversalCycle_upperGranddaddy hk.le hn w,
    fun w s hs ↦ ?_, fun w r hw hr1 hr2 ↦ ?_⟩
  · rcases upperRank_spec hk.le hn hs with ⟨h1, h2, h3⟩
    exact ⟨upperRankSteps_le hk.le hn hs, h1, h2, h3⟩
  · rcases upperUnrank_spec hk.le hn hw hr1 hr2 with ⟨hmem, hcs⟩
    exact ⟨upperUnrankSteps_le hk hn hw hr1 hr2, hmem, hcs,
      upperRank_upperUnrank hk.le hn hw hr1 hr2⟩

/-- Uniform version of Corollary `\ref{cor:S2}` covering all $1 \le k$ and $1 \le n$ via
`max 1 (Nat.clog 2 k)`. -/
theorem upper_decoding_corollary_all {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    dpSpaceUpperRank k n ≤ 21 * n ^ 3 * k ∧
      dpStepsUpperRank k n ≤ 66 * n ^ 3 * k ^ 2 ∧
      dpSpaceUpperUnrank k n ≤ 26 * n ^ 3 * k ∧
      dpStepsUpperUnrank k n ≤ 251 * n ^ 4 * k ^ 2 * max 1 (Nat.clog 2 k) ∧
      (∀ w, IsUniversalCycle (upperGranddaddy k n w) n (upperWeightStrings k n w)) ∧
      (∀ w s, s ∈ upperWeightStrings k n w →
        upperRankSteps k n w s ≤ 66 * n ^ 3 * k ^ 2 ∧
          1 ≤ upperRank k n w s ∧
          upperRank k n w s ≤ cardUpperWeightStrings k n w ∧
          cyclicSubstring (upperGranddaddy k n w) n (upperRank k n w s) = s) ∧
      (∀ w r, n ≤ w → 1 ≤ r → r ≤ cardUpperWeightStrings k n w →
        upperUnrankSteps k n w r ≤ 251 * n ^ 4 * k ^ 2 * max 1 (Nat.clog 2 k) ∧
          upperUnrank k n w r ∈ upperWeightStrings k n w ∧
          cyclicSubstring (upperGranddaddy k n w) n r = upperUnrank k n w r ∧
          upperRank k n w (upperUnrank k n w r) = r) := by
  refine ⟨dpSpaceUpperRank_le hk hn, dpStepsUpperRank_le hk hn,
    dpSpaceUpperUnrank_le hk hn, dpStepsUpperUnrank_le_max hk hn,
    fun w ↦ isUniversalCycle_upperGranddaddy hk hn w,
    fun w s hs ↦ ?_, fun w r hw hr1 hr2 ↦ ?_⟩
  · rcases upperRank_spec hk hn hs with ⟨h1, h2, h3⟩
    exact ⟨upperRankSteps_le hk hn hs, h1, h2, h3⟩
  · rcases upperUnrank_spec hk hn hw hr1 hr2 with ⟨hmem, hcs⟩
    exact ⟨upperUnrankSteps_le_max hk hn hw hr1 hr2, hmem, hcs,
      upperRank_upperUnrank hk hn hw hr1 hr2⟩

end Papers.arxiv_2603_11934
