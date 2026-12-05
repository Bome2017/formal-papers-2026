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

public import Papers.arxiv_2603_11934.BoundedWraparound

/-!
# Consecutive Necklace Triple $(\delta_1, \delta_2, \delta_3)$ and Lemmas 7–8

Formalizes the cyclic consecutive necklace triple $(\delta_1, \delta_2, \delta_3)$ in
$\mathbf{N}_k(n, w^\uparrow)$ and Lemmas 7–8 together with
the substring corollary from Section 4 (`\label{sec:bounded}`, lines 401–448) of Gabric, Imam,
Janik-Jones, and Sawada (`arXiv:2603.11934v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_11934.boundedTripleIdx`, `Papers.arxiv_2603_11934.delta1`,
  `Papers.arxiv_2603_11934.delta2`, `Papers.arxiv_2603_11934.delta3`.
- `Papers.arxiv_2603_11934.delta2_spec`,
  `Papers.arxiv_2603_11934.delta1_spec_of_ne_firstActualNecklace`,
  `Papers.arxiv_2603_11934.delta1_spec_of_le`.
- `Papers.arxiv_2603_11934.splitP_isSuffix_ap_delta1`,
  `Papers.arxiv_2603_11934.splitQ_isPrefix_ap_delta2_append_ap_delta3`,
  `Papers.arxiv_2603_11934.infix_ap_bounded_triple`.

## Source correspondence

- `subset.tex` (`arXiv:2603.11934v1`), Section 4 (lines 401–448).

## Formalization Notes

- Section 4 (line 405) defines $\delta_1$ linearly as the largest necklace in
  $\mathbf{N}_k(n, w^\uparrow)$ at most $\beta_1$. When $n < w < kn$ and
  $\mathbf{s} = \alpha_1$, $\beta_1 < \alpha_1$ and no necklace in
  $\mathbf{N}_k(n, w^\uparrow)$ is $\le \beta_1$; defining $\delta_1$ cyclically as the
  predecessor of $\delta_2$ resolves this boundary case and preserves Lemmas 7–8. See
  `Papers/arxiv_2603_11934/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2603_11934

open Finset

/-! ### Private list and order helpers -/

private theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem getElem_congr_idx {α : Type*} (l : List α) {i j : ℕ} (h : i = j)
    (hi : i < l.length) : l[i] = l[j]'(h ▸ hi) := by subst h; rfl

private theorem headD_eq_head {α : Type*} {l : List α} (h : l ≠ []) (d : α) :
    l.headD d = l.head h := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

private theorem lt_of_take_eq_of_getElem_lt {u v : List ℕ} {idx : ℕ} (hu : idx < u.length)
    (hv : idx < v.length) (htake : ∀ j (hj : j < idx), u[j] = v[j]) (hlt : u[idx] < v[idx]) :
    u < v :=
  List.lt_iff_strictPrefix_or_exists.mpr (Or.inr ⟨idx, lt_min hu hv, htake, hlt⟩)

private theorem le_replicate_of_forall_le {s : List ℕ} {k : ℕ} (h : ∀ x ∈ s, x ≤ k) :
    s ≤ List.replicate s.length k := by
  by_contra hgt; push Not at hgt
  rcases List.lt_iff_strictPrefix_or_exists.mp hgt with hsp | ⟨idx, hidx, _, hlt⟩
  · exact absurd (List.length_replicate (n := s.length) (a := k)) hsp.length_lt.ne
  · rw [List.length_replicate, min_self] at hidx; rw [List.getElem_replicate] at hlt
    exact not_le_of_gt hlt (h _ (List.getElem_mem hidx))

private theorem append_lt_of_lt_prefix {b q v : List ℕ} (hlen : b.length = q.length)
    (hlt : b < q) (hqv : q <+: v) (r : List ℕ) : b ++ r < v := by
  rcases List.lt_iff_strictPrefix_or_exists.mp hlt with hsp | ⟨idx, hidx, hp, hg⟩
  · exact absurd hlen hsp.length_lt.ne
  · rcases hqv with ⟨u, rfl⟩; rw [hlen, min_self] at hidx
    refine lt_of_take_eq_of_getElem_lt (idx := idx) (by simp [hlen]; omega)
      (by simp; omega) (fun i hi ↦ ?_) ?_
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]; exact hp i hi
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hidx]; exact hg

private theorem take_le_take_of_le {u v : List ℕ} (h : u ≤ v) (m : ℕ)
    (hum : m ≤ u.length) (hvm : m ≤ v.length) : u.take m ≤ v.take m := by
  by_contra hgt; push Not at hgt
  rcases List.lt_iff_strictPrefix_or_exists.mp hgt with hsp | ⟨idx, hidx, hp, hg⟩
  · exact absurd ((List.length_take_of_le hvm).trans (List.length_take_of_le hum).symm)
      hsp.length_lt.ne
  · simp only [List.length_take, min_eq_left hum, min_eq_left hvm, min_self] at hidx
    exact not_lt_of_ge h (lt_of_take_eq_of_getElem_lt (idx := idx) (by omega) (by omega)
      (fun i hi ↦ by simpa only [List.getElem_take] using hp i hi)
      (by simpa only [List.getElem_take] using hg))

private theorem eq_take_of_isPrefix {u v : List ℕ} (h : u <+: v) : u = v.take u.length := by
  rcases h with ⟨w, rfl⟩; exact List.take_left.symm

private theorem eq_drop_of_isSuffix {u v : List ℕ} (h : u <:+ v) :
    u = v.drop (v.length - u.length) := by
  rcases h with ⟨w, rfl⟩; rw [List.length_append, Nat.add_sub_cancel, List.drop_left]

private theorem isPrefix_of_isPrefix_of_length_le {u v w : List ℕ} (hu : u <+: w) (hv : v <+: w)
    (hlen : u.length ≤ v.length) : u <+: v := by
  rw [eq_take_of_isPrefix hu, eq_take_of_isPrefix hv]
  conv_lhs => rw [← min_eq_left hlen, ← List.take_take]
  exact List.take_prefix _ _

private theorem isSuffix_of_isSuffix_of_length_le {u v w : List ℕ} (hu : u <:+ w) (hv : v <:+ w)
    (hlen : u.length ≤ v.length) : u <:+ v := by
  rw [← List.reverse_prefix] at hu hv ⊢
  exact isPrefix_of_isPrefix_of_length_le hu hv (by simpa using hlen)

private theorem eq_append_of_isPrefix_of_isSuffix {q p w : List ℕ} (hq : q <+: w) (hp : p <:+ w)
    (hlen : q.length + p.length = w.length) : w = q ++ p := by
  rw [eq_take_of_isPrefix hq, eq_drop_of_isSuffix hp, show w.length - p.length = q.length by omega,
    List.take_append_drop]

private theorem pairwise_lt_getElem {l : List (List ℕ)} (hl : l.Pairwise (· < ·)) {a b : ℕ}
    (hab : a < b) (hb : b < l.length) : l[a] < l[b] :=
  List.pairwise_iff_getElem.mp hl a b (by omega) hb hab

private theorem getElem_le_getElem_of_le {l : List (List ℕ)} (hl : l.Pairwise (· < ·)) {a b : ℕ}
    (hab : a ≤ b) (hb : b < l.length) : l[a] ≤ l[b] := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (pairwise_lt_getElem hl hlt hb).le

/-! ### Consecutive necklace triple $(\delta_1, \delta_2, \delta_3)$ and Lemmas 7–8 -/

private def boundedSecondIdx (k n w : ℕ) (s : List ℕ) : ℕ :=
  let L := lowerWeightNecklaces k n w
  (List.range L.length).findIdx (fun i ↦ decide (beta2 k n s ≤ L.getD i []))

/-- The $0$-based index in $\mathbf{N}_k(n, w^\uparrow)$ of $\delta_1$, defined cyclically as
one step before the first index `i₂` where $\beta_2 \le \mathbf{N}_k(n, w^\uparrow)_{i_2}$. -/
def boundedTripleIdx (k n w : ℕ) (s : List ℕ) : ℕ :=
  let L := lowerWeightNecklaces k n w
  (boundedSecondIdx k n w s + L.length - 1) % L.length

theorem boundedTripleIdx_def (k n w : ℕ) (s : List ℕ) :
    boundedTripleIdx k n w s =
      let L := lowerWeightNecklaces k n w
      ((List.range L.length).findIdx (fun i ↦ decide (beta2 k n s ≤ L.getD i [])) +
        L.length - 1) % L.length := by rfl

/-- The necklace $\delta_1 \in \mathbf{N}_k(n, w^\uparrow)$ preceding $\delta_2$ cyclically. -/
def delta1 (k n w : ℕ) (s : List ℕ) : List ℕ :=
  (lowerWeightNecklaces k n w).getD (boundedTripleIdx k n w s) []

theorem delta1_def (k n w : ℕ) (s : List ℕ) :
    delta1 k n w s = (lowerWeightNecklaces k n w).getD (boundedTripleIdx k n w s) [] := by rfl

/-- The smallest necklace $\delta_2 \in \mathbf{N}_k(n, w^\uparrow)$ lexicographically at least
$\beta_2$. -/
def delta2 (k n w : ℕ) (s : List ℕ) : List ℕ :=
  let L := lowerWeightNecklaces k n w
  if boundedTripleIdx k n w s < L.length then
    L.getD ((boundedTripleIdx k n w s + 1) % L.length) []
  else []

theorem delta2_def (k n w : ℕ) (s : List ℕ) :
    delta2 k n w s =
      let L := lowerWeightNecklaces k n w
      if boundedTripleIdx k n w s < L.length then
        L.getD ((boundedTripleIdx k n w s + 1) % L.length) []
      else [] := by rfl

/-- The necklace $\delta_3 \in \mathbf{N}_k(n, w^\uparrow)$ following $\delta_2$. -/
def delta3 (k n w : ℕ) (s : List ℕ) : List ℕ :=
  let L := lowerWeightNecklaces k n w
  if boundedTripleIdx k n w s < L.length then
    L.getD ((boundedTripleIdx k n w s + 2) % L.length) []
  else []

theorem delta3_def (k n w : ℕ) (s : List ℕ) :
    delta3 k n w s =
      let L := lowerWeightNecklaces k n w
      if boundedTripleIdx k n w s < L.length then
        L.getD ((boundedTripleIdx k n w s + 2) % L.length) []
      else [] := by rfl

private theorem beta1_eq_neck_of_splitP_ne_replicate {k n : ℕ} (hk : 1 < k) (hn : 1 < n)
    {s : List ℕ} (hs : s ∈ karyStrings k n) (_hp_ne : splitP s ≠ [])
    (hp_nrep : splitP s ≠ List.replicate (splitP s).length k) :
    beta1 k n s = neck s := by
  set N := necklaces k n
  set p := splitP s
  set q := splitQ s
  set j := p.length
  have hslen : s.length = n := (mem_karyStrings_iff.mp hs).1
  have hs_ne : s ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hj_lt : j < n := by rw [← hslen]; exact length_splitP_lt hs_ne
  have hq_len : q.length = n - j := by rw [length_splitQ, ← length_splitP s, hslen]
  have hqp_mem : q ++ p ∈ N := by
    rw [splitQ_append_splitP_eq_neck]
    exact mem_necklaces_iff.mpr ⟨neck_mem_karyStrings hs, isNecklace_neck hs_ne⟩
  rcases List.mem_iff_getElem.mp hqp_mem with ⟨idx₀, hidx₀, hNidx₀⟩
  have htake_qp : (q ++ p).take (n - j) = q := by rw [← hq_len, List.take_left]
  rcases isNecklace_replace_suffix_replicate (m := j)
    (mem_necklaces_iff.mp hqp_mem).1 (mem_necklaces_iff.mp hqp_mem).2 hj_lt.le with
    ⟨hδ_kary, hδ_neck, hqp_le_δ⟩
  rw [htake_qp] at hδ_kary hδ_neck hqp_le_δ
  set δ := q ++ List.replicate j k
  have hqp_lt_δ : q ++ p < δ := lt_of_le_of_ne hqp_le_δ fun heq ↦
    hp_nrep (List.append_cancel_left heq)
  rcases List.mem_iff_getElem.mp (mem_necklaces_iff.mpr ⟨hδ_kary, hδ_neck⟩ : δ ∈ N) with
    ⟨iδ, hiδ, hNiδ⟩
  have hpw := pairwise_lt_necklaces k n
  have hiδ' : iδ < N.length := hiδ
  have hidx₀_lt_iδ : idx₀ < iδ := by
    by_contra hle
    exact not_lt_of_ge (getElem_le_getElem_of_le (a := iδ) (b := idx₀) hpw (by omega) hidx₀)
      (by rwa [hNidx₀, hNiδ])
  have hsucc_lt : idx₀ + 1 < N.length := by omega
  have hsucc_le_δ : N[idx₀ + 1] ≤ δ := hNiδ ▸ getElem_le_getElem_of_le hpw (by omega) hiδ'
  have hidx₀_lt_succ : N[idx₀] < N[idx₀ + 1] := pairwise_lt_getElem hpw (by omega) hsucc_lt
  have hq_succ : q <+: N[idx₀ + 1] :=
    List.isPrefix_of_le_of_le_of_isPrefix
      ((List.le_of_isPrefix (List.prefix_append q p)).trans (hNidx₀ ▸ hidx₀_lt_succ.le))
      hsucc_le_δ (List.prefix_append q _)
  have htrip : granddaddyTripleIdx k n s = idx₀ := by
    rw [granddaddyTripleIdx_eq_iff hk hn hs]
    refine ⟨hidx₀, ?_, ?_⟩
    · rw [getD_eq_getElem N [] hidx₀, hNidx₀]; exact List.suffix_append _ _
    · rw [Nat.mod_eq_of_lt hsucc_lt, getD_eq_getElem N [] hsucc_lt]; exact hq_succ
  rw [beta1_def, htrip, getD_eq_getElem N [] hidx₀, hNidx₀, splitQ_append_splitP_eq_neck]

private theorem firstActualNecklace_lt_beta2_of_ne {k n w : ℕ} (hk : 1 < k) (hn : 1 < n)
    (hw : w < k * n) {s : List ℕ} (hs : s ∈ lowerWeightStrings k n w)
    (hnw : s ∉ (Finset.range n).image (boundedWraparound k n w))
    (hne : s ≠ firstActualNecklace k n w) : firstActualNecklace k n w < beta2 k n s := by
  rcases notMem_granddaddyWraparound_of_notMem_boundedWraparound hk hn hw hs hnw with
    ⟨hs_kary, hnw_gd⟩
  have hne1 : s ≠ List.replicate n 1 := by
    rintro rfl
    have hw_le : w ≤ n := by
      have := (mem_lowerWeightStrings_iff.mp hs).2; simpa [weight_replicate] using this
    exact hne (firstActualNecklace_eq_replicate_one hk.le hn.le hw_le).symm
  rcases granddaddyTripleIdx_add_two_lt_of_notMem_wraparound hk hn hs_kary hnw_gd hne1 with
    ⟨_, hlt12, _, _, _⟩
  set α₁ := firstActualNecklace k n w
  set p := splitP s
  set q := splitQ s
  have hslen : s.length = n := (mem_lowerWeightStrings_iff.mp hs).1.1
  have hs_ne : s ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hpq_len : p.length + q.length = n := hslen ▸ length_splitP_add_length_splitQ s
  by_cases hp0 : p = []
  · have hneck_s : IsNecklace s := (splitP_eq_nil_iff hs_ne).mp hp0
    rw [beta2_eq_self_of_isNecklace hk hn hs_kary hneck_s]
    exact lt_of_le_of_ne
      (firstActualNecklace_le_of_mem_lowerWeightNecklaces (mem_lowerWeightNecklaces_iff.mpr
        ⟨hs, hneck_s⟩)) hne.symm
  · by_cases hp_rep : p = List.replicate p.length k
    · have hα₁_len : α₁.length = n := length_firstActualNecklace hk.le hn.le hw.le
      have hq_len : q.length ≤ n := by omega
      have hα₁_le_neck : α₁ ≤ q ++ p := by
        rw [splitQ_append_splitP_eq_neck]; exact firstActualNecklace_le_neck hn.le hs
      have htake_le : α₁.take q.length ≤ q := by
        have h1 := take_le_take_of_le hα₁_le_neck q.length (by rw [hα₁_len]; exact hq_len)
          (by simp)
        simpa only [List.take_left] using h1
      have htake_lt : α₁.take q.length < q := by
        refine lt_of_le_of_ne htake_le fun heq ↦ hnw ?_
        have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp0
        refine Finset.mem_image.mpr ⟨q.length, Finset.mem_range.mpr (by omega), ?_⟩
        rw [boundedWraparound_def, show n - q.length = p.length by omega, ← hp_rep, heq,
          splitP_append_splitQ]
      exact append_lt_of_lt_prefix (by simp [hα₁_len, hq_len]) htake_lt
        (splitQ_isPrefix_beta2 hk hn hs_kary) (α₁.drop q.length) |>
        fun h ↦ by simpa only [List.take_append_drop] using h
    · exact lt_of_le_of_lt
        (beta1_eq_neck_of_splitP_ne_replicate hk hn hs_kary hp0 hp_rep ▸
          firstActualNecklace_le_neck hn.le hs) hlt12

private theorem beta2_le_secondLastNecklace_of_notMem_wraparound {k n w : ℕ} (hk : 1 < k)
    (hn : 1 < n) (hw : w < k * n) {s : List ℕ} (hs : s ∈ lowerWeightStrings k n w)
    (hnw : s ∉ (Finset.range n).image (boundedWraparound k n w)) :
    beta2 k n s ≤ secondLastNecklace k n := by
  rcases notMem_granddaddyWraparound_of_notMem_boundedWraparound hk hn hw hs hnw with
    ⟨hs_kary, hnw_gd⟩
  by_cases hs1 : s = List.replicate n 1
  · subst hs1
    rw [(granddaddy_triple_of_replicate_one hk hn).2.2.2.2.1]
    have hulen : (secondLastNecklace k n).length = n := by
      simp [secondLastNecklace_def]; omega
    by_contra hgt; push Not at hgt
    rcases List.lt_iff_strictPrefix_or_exists.mp hgt with hsp | ⟨idx, hidx, _, hlt⟩
    · exact absurd (by simp [hulen]) hsp.length_lt.ne
    · simp only [hulen, List.length_replicate, min_self] at hidx
      rw [List.getElem_replicate] at hlt
      set a := (secondLastNecklace k n)[idx]'(by rw [hulen]; exact hidx)
      have h1 : 1 ≤ a := by
        have hx : a ∈ secondLastNecklace k n := List.getElem_mem _
        rw [secondLastNecklace_def, List.mem_cons, List.mem_replicate] at hx
        rcases hx with heq | ⟨_, heq⟩ <;> omega
      omega
  · rcases granddaddyTripleIdx_add_two_lt_of_notMem_wraparound hk hn hs_kary hnw_gd hs1 with
      ⟨_, _, _, _, hb2_ne⟩
    have hb2_mem : beta2 k n s ∈ lowerWeightNecklaces k n 0 := by
      rw [lowerWeightNecklaces_eq_necklaces_of_le (Nat.zero_le n)]
      exact beta2_mem_necklaces hk hn hs_kary
    rcases last_two_lowerWeightNecklaces hn hk (by nlinarith : 0 < k * n) with
      ⟨hm0, hpen0, hlast0, _, _, _⟩
    set N0 := lowerWeightNecklaces k n 0
    have hm0' : 2 ≤ N0.length := hm0
    have hpen0' : N0[N0.length - 2]'(by omega) = secondLastNecklace k n := hpen0
    rcases List.mem_iff_getElem.mp hb2_mem with ⟨j, hj, hN0j⟩
    have hj' : j < N0.length := hj
    have hj_lt : j < N0.length - 1 := by
      by_contra hge
      apply hb2_ne
      rw [← hN0j, getElem_congr_idx N0 (by omega : j = N0.length - 1) hj', hlast0, lastNecklace_def]
    rw [← hN0j, ← hpen0']
    exact getElem_le_getElem_of_le (pairwise_lt_lowerWeightNecklaces k n 0) (by omega)
      (by change N0.length - 2 < N0.length; omega)

/-- Structural specification of `delta2` and `delta3` for a non-wraparound string
$\mathbf{s} \in \mathbf{S}_k(n, w^\uparrow)$ ($1 < k, 1 < n, w < kn$). -/
theorem delta2_spec {k n w : ℕ} (hk : 1 < k) (hn : 1 < n) (hw : w < k * n) {s : List ℕ}
    (hs : s ∈ lowerWeightStrings k n w)
    (hnw : s ∉ (Finset.range n).image (boundedWraparound k n w)) :
    ∃ i₂ : ℕ, ∃ hi₂ : i₂ + 1 < (lowerWeightNecklaces k n w).length,
      (∀ (j : ℕ) (hj : j < i₂),
        (lowerWeightNecklaces k n w)[j]'(hj.trans (by omega)) < beta2 k n s) ∧
      delta2 k n w s = (lowerWeightNecklaces k n w)[i₂]'(by omega) ∧
      delta3 k n w s = (lowerWeightNecklaces k n w)[i₂ + 1]'hi₂ ∧
      delta1 k n w s =
        (lowerWeightNecklaces k n w)[(i₂ + (lowerWeightNecklaces k n w).length - 1) %
          (lowerWeightNecklaces k n w).length]'(Nat.mod_lt _ (by omega)) ∧
      beta2 k n s ≤ delta2 k n w s ∧
      (∀ α ∈ lowerWeightNecklaces k n w, beta2 k n s ≤ α → delta2 k n w s ≤ α) ∧
      delta2 k n w s ≠ lastNecklace k n ∧
      (s = firstActualNecklace k n w ↔ i₂ = 0) := by
  set L := lowerWeightNecklaces k n w
  rcases last_two_lowerWeightNecklaces hn hk hw with ⟨hm, hpen, hlast, _, _, _⟩
  have hm' : 2 ≤ L.length := hm
  have hpen' : L[L.length - 2]'(by omega) = secondLastNecklace k n := hpen
  have hlast' : L[L.length - 1]'(by omega) = lastNecklace k n := hlast
  have hpen_le := beta2_le_secondLastNecklace_of_notMem_wraparound hk hn hw hs hnw
  let pPred : ℕ → Bool := fun i ↦ decide (beta2 k n s ≤ L.getD i [])
  have hex : ∃ i ∈ List.range L.length, pPred i = true :=
    ⟨L.length - 2, List.mem_range.mpr (by omega),
      decide_eq_true (by rwa [getD_eq_getElem L [] (by omega), hpen'])⟩
  set i₂ := (List.range L.length).findIdx pPred
  have hi₂_eq : boundedSecondIdx k n w s = i₂ := rfl
  have hi₂_lt : i₂ < L.length := by
    simpa only [List.length_range] using List.findIdx_lt_length_of_exists hex
  have hi₂_lt_range : i₂ < (List.range L.length).length := by
    simpa only [List.length_range] using hi₂_lt
  have hi₂_spec : beta2 k n s ≤ L[i₂] := by
    have h := List.findIdx_getElem (w := hi₂_lt_range)
    simp only [List.getElem_range, pPred, decide_eq_true_eq] at h
    rwa [getD_eq_getElem L [] hi₂_lt] at h
  have hi₂_min : ∀ (j : ℕ) (hj : j < i₂), L[j]'(hj.trans hi₂_lt) < beta2 k n s := fun j hj ↦ by
    have h := List.not_of_lt_findIdx (xs := List.range L.length) (p := pPred) hj
    simp only [List.getElem_range, pPred, decide_eq_false_iff_not, not_le] at h
    rwa [getD_eq_getElem L [] (hj.trans hi₂_lt)] at h
  have hi₂_le_pen : i₂ ≤ L.length - 2 := by
    by_contra hgt
    have := hi₂_min (L.length - 2) (by omega)
    rw [hpen'] at this
    exact not_lt_of_ge hpen_le this
  have hi₂_add : i₂ + 1 < L.length := by omega
  have hbt : boundedTripleIdx k n w s = (i₂ + L.length - 1) % L.length := by
    rw [← hi₂_eq]; rfl
  have hidx_lt : boundedTripleIdx k n w s < L.length := hbt ▸ Nat.mod_lt _ (by omega)
  have hmod1 : (boundedTripleIdx k n w s + 1) % L.length = i₂ := by
    rw [hbt, Nat.mod_add_mod, show i₂ + L.length - 1 + 1 = L.length + i₂ by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hi₂_lt]
  have hmod2 : (boundedTripleIdx k n w s + 2) % L.length = i₂ + 1 := by
    rw [hbt, Nat.mod_add_mod, show i₂ + L.length - 1 + 2 = L.length + (i₂ + 1) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hi₂_add]
  have hδ1 : delta1 k n w s = L[(i₂ + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
    rw [delta1_def, hbt, getD_eq_getElem L [] (Nat.mod_lt _ (by omega))]
  have hδ2 : delta2 k n w s = L[i₂] := by
    rw [delta2_def, ite_eq_left_iff.mpr (fun nh ↦ absurd hidx_lt nh), hmod1,
      getD_eq_getElem L [] hi₂_lt]
  have hδ3 : delta3 k n w s = L[i₂ + 1] := by
    rw [delta3_def, ite_eq_left_iff.mpr (fun nh ↦ absurd hidx_lt nh), hmod2,
      getD_eq_getElem L [] hi₂_add]
  have hmin_all : ∀ α ∈ L, beta2 k n s ≤ α → delta2 k n w s ≤ α := fun α hα hle ↦ by
    rcases List.mem_iff_getElem.mp hα with ⟨j, hj, rfl⟩
    have hij : i₂ ≤ j := by
      by_contra hji; exact not_le_of_gt (hi₂_min j (by omega)) hle
    rw [hδ2]
    exact getElem_le_getElem_of_le (pairwise_lt_lowerWeightNecklaces k n w) hij hj
  have hne_last : delta2 k n w s ≠ lastNecklace k n := by
    rw [hδ2, ← hlast']
    exact (pairwise_lt_getElem (pairwise_lt_lowerWeightNecklaces k n w)
      (by omega : i₂ < L.length - 1) (by omega : L.length - 1 < L.length)).ne
  have hL0 : L[0]'(by omega) = firstActualNecklace k n w := by
    rw [firstActualNecklace_def, headD_eq_head (lowerWeightNecklaces_ne_nil hk.le hn.le hw.le),
      List.head_eq_getElem_zero]
  have hiff_first : s = firstActualNecklace k n w ↔ i₂ = 0 := by
    constructor
    · rintro rfl
      have hb2_eq := beta2_eq_self_of_isNecklace hk hn
        (mem_karyStrings_iff.mpr (mem_lowerWeightStrings_iff.mp hs).1)
        (firstActualNecklace_isNecklace hk.le hn.le hw.le)
      by_contra hi₂_ne0
      have h0_lt := hi₂_min 0 (Nat.pos_of_ne_zero hi₂_ne0)
      rw [hb2_eq, hL0] at h0_lt
      exact lt_irrefl _ h0_lt
    · intro hi₂0
      by_contra hne_first
      have h0_le := getElem_congr_idx L hi₂0 hi₂_lt ▸ hi₂_spec
      rw [hL0] at h0_le
      exact not_lt_of_ge h0_le (firstActualNecklace_lt_beta2_of_ne hk hn hw hs hnw hne_first)
  exact ⟨i₂, hi₂_add, hi₂_min, hδ2, hδ3, hδ1, hδ2 ▸ hi₂_spec, hmin_all, hne_last, hiff_first⟩

/-- When $\mathbf{s} \ne \alpha_1$ is non-wraparound ($1 < k, 1 < n, w < kn$),
`delta1 k n w s` precedes `delta2 k n w s` linearly and is the largest necklace in
$\mathbf{N}_k(n, w^\uparrow)$ at most $\beta_1$. -/
theorem delta1_spec_of_ne_firstActualNecklace {k n w : ℕ} (hk : 1 < k) (hn : 1 < n)
    (hw : w < k * n) {s : List ℕ} (hs : s ∈ lowerWeightStrings k n w)
    (hnw : s ∉ (Finset.range n).image (boundedWraparound k n w))
    (hne : s ≠ firstActualNecklace k n w) :
    ∃ i₁ : ℕ, ∃ hi₁ : i₁ + 2 < (lowerWeightNecklaces k n w).length,
      boundedTripleIdx k n w s = i₁ ∧
      delta1 k n w s = (lowerWeightNecklaces k n w)[i₁]'(by omega) ∧
      delta2 k n w s = (lowerWeightNecklaces k n w)[i₁ + 1]'(by omega) ∧
      delta3 k n w s = (lowerWeightNecklaces k n w)[i₁ + 2]'hi₁ ∧
      delta1 k n w s ∈ lowerWeightNecklaces k n w ∧
      delta1 k n w s ≤ beta1 k n s ∧
      (∀ α ∈ lowerWeightNecklaces k n w, α ≤ beta1 k n s → α ≤ delta1 k n w s) := by
  set L := lowerWeightNecklaces k n w
  rcases delta2_spec hk hn hw hs hnw with ⟨i₂, hi₂, hi₂_min, hδ2, hδ3, hδ1, hβ2_le, _, _, hiff⟩
  have hi₂' : i₂ + 1 < L.length := hi₂
  have hi₂_pos : 0 < i₂ := Nat.pos_of_ne_zero (mt hiff.mpr hne)
  set i₁ := i₂ - 1
  have hi₁_add2 : i₁ + 2 < L.length := by omega
  have hmod_eq : (i₂ + L.length - 1) % L.length = i₁ := by
    rw [show i₂ + L.length - 1 = L.length + i₁ by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  have hδ1' : delta1 k n w s = L[i₁] :=
    hδ1.trans (getElem_congr_idx L hmod_eq (Nat.mod_lt _ (by omega)))
  have hbt_lt : boundedTripleIdx k n w s < L.length := by
    rw [boundedTripleIdx_def]; exact Nat.mod_lt _ (by omega)
  have hidx_eq : boundedTripleIdx k n w s = i₁ := by
    have hget : L[boundedTripleIdx k n w s]'hbt_lt = L[i₁] := by
      rw [← getD_eq_getElem L [] hbt_lt, ← delta1_def, hδ1']
    rcases lt_trichotomy (boundedTripleIdx k n w s) i₁ with hlt | heq | hgt
    · exact absurd hget (pairwise_lt_getElem (pairwise_lt_lowerWeightNecklaces k n w) hlt
        (by omega)).ne
    · exact heq
    · exact absurd hget.symm (pairwise_lt_getElem (pairwise_lt_lowerWeightNecklaces k n w) hgt
        hbt_lt).ne
  have hδ2' : delta2 k n w s = L[i₁ + 1] := hδ2.trans (getElem_congr_idx L (by omega) (by omega))
  have hδ3' : delta3 k n w s = L[i₁ + 2] := hδ3.trans (getElem_congr_idx L (by omega) hi₂')
  rcases notMem_granddaddyWraparound_of_notMem_boundedWraparound hk hn hw hs hnw with
    ⟨hs_kary, hnw_gd⟩
  have hne1 : s ≠ List.replicate n 1 := by
    rintro rfl
    have hw_le : w ≤ n := by
      have := (mem_lowerWeightStrings_iff.mp hs).2; simpa [weight_replicate] using this
    exact hne (firstActualNecklace_eq_replicate_one hk.le hn.le hw_le).symm
  rcases granddaddyTripleIdx_add_two_lt_of_notMem_wraparound hk hn hs_kary hnw_gd hne1 with
    ⟨hNadd2, _, _, _, _⟩
  rcases beta1_beta2_beta3_spec hk hn hs_kary with ⟨hNidx, hb1, hb2, _, _, _⟩
  set N := necklaces k n
  set nidx := granddaddyTripleIdx k n s
  have hNadd2' : nidx + 2 < N.length := hNadd2
  have hNidx' : nidx < N.length := hNidx
  have hb2' : beta2 k n s = N[nidx + 1]'(by omega) :=
    hb2.trans (getElem_congr_idx N (Nat.mod_eq_of_lt (by omega)) (Nat.mod_lt _ (by omega)))
  have hlt_iff_le : ∀ α ∈ N, α < beta2 k n s ↔ α ≤ beta1 k n s := fun α hα ↦ by
    rcases List.mem_iff_getElem.mp hα with ⟨m, hm, rfl⟩
    have hm' : m < N.length := hm
    rw [hb1, hb2']
    constructor
    · intro hlt
      have hm_lt : m < nidx + 1 := by
        by_contra hge
        exact not_lt_of_ge (getElem_le_getElem_of_le (pairwise_lt_necklaces k n) (by omega) hm')
          hlt
      exact getElem_le_getElem_of_le (pairwise_lt_necklaces k n) (by omega) hNidx'
    · intro hle
      have hm_le : m ≤ nidx := by
        by_contra hgt
        exact not_lt_of_ge hle (pairwise_lt_getElem (pairwise_lt_necklaces k n) (by omega) hm')
      exact pairwise_lt_getElem (pairwise_lt_necklaces k n) (by omega)
        (Nat.lt_trans (Nat.lt_succ_self _) hNadd2)
  have hδ1_mem : delta1 k n w s ∈ L := hδ1' ▸ List.getElem_mem (by omega)
  have hL_to_N : ∀ {α}, α ∈ L → α ∈ N := fun hα ↦ mem_necklaces_iff.mpr
    ⟨mem_karyStrings_iff.mpr
      (mem_lowerWeightStrings_iff.mp (mem_lowerWeightNecklaces_iff.mp hα).1).1,
      (mem_lowerWeightNecklaces_iff.mp hα).2⟩
  have hδ1_le : delta1 k n w s ≤ beta1 k n s := by
    rw [← hlt_iff_le _ (hL_to_N hδ1_mem), hδ1']; exact hi₂_min i₁ (by omega)
  have hδ1_max : ∀ α ∈ L, α ≤ beta1 k n s → α ≤ delta1 k n w s := fun α hα hle ↦ by
    have hα_lt : α < beta2 k n s := (hlt_iff_le α (hL_to_N hα)).mpr hle
    rcases List.mem_iff_getElem.mp hα with ⟨j, hj, rfl⟩
    have hj' : j < L.length := hj
    have hj_lt : j < i₂ := by
      by_contra hge
      have h_i2_le := getElem_le_getElem_of_le (pairwise_lt_lowerWeightNecklaces k n w)
        (by omega : i₂ ≤ j) hj'
      rw [← hδ2] at h_i2_le
      exact not_le_of_gt hα_lt (hβ2_le.trans h_i2_le)
    rw [hδ1']
    exact getElem_le_getElem_of_le (pairwise_lt_lowerWeightNecklaces k n w) (by omega) (by omega)
  exact ⟨i₁, hi₁_add2, hidx_eq, hδ1', hδ2', hδ3', hδ1_mem, hδ1_le, hδ1_max⟩

/-- When $w \le n$, `delta1 k n w s` is the largest necklace in $\mathbf{N}_k(n, w^\uparrow)$ at
most $\beta_1$ even at $\mathbf{s} = \alpha_1 = \mathtt{1}^n$. -/
theorem delta1_spec_of_le {k n w : ℕ} (hk : 1 < k) (hn : 1 < n) (hw : w ≤ n) {s : List ℕ}
    (hs : s ∈ lowerWeightStrings k n w)
    (hnw : s ∉ (Finset.range n).image (boundedWraparound k n w)) :
    delta1 k n w s ∈ lowerWeightNecklaces k n w ∧
      delta1 k n w s ≤ beta1 k n s ∧
      ∀ α ∈ lowerWeightNecklaces k n w, α ≤ beta1 k n s → α ≤ delta1 k n w s := by
  have hwkn : w < k * n := by nlinarith
  by_cases hne : s = firstActualNecklace k n w
  · have hs1 : s = List.replicate n 1 :=
      hne.trans (firstActualNecklace_eq_replicate_one hk.le hn.le hw)
    rcases delta2_spec hk hn hwkn hs hnw with ⟨i₂, hi₂, _, _, _, hδ1, _, _, _, hiff⟩
    have hi₂0 : i₂ = 0 := hiff.mp hne
    subst hi₂0
    rcases last_two_lowerWeightNecklaces hn hk hwkn with ⟨hm, _, hlast, _, _, _⟩
    have hδ1_eq : delta1 k n w s = List.replicate n k := by
      rw [hδ1]
      have hmod : (0 + (lowerWeightNecklaces k n w).length - 1) %
          (lowerWeightNecklaces k n w).length = (lowerWeightNecklaces k n w).length - 1 := by
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [getElem_congr_idx _ hmod (Nat.mod_lt _ (by omega)), hlast, lastNecklace_def]
    have hb1_eq : beta1 k n s = List.replicate n k :=
      hs1 ▸ (granddaddy_triple_of_replicate_one hk hn).2.2.2.1
    refine ⟨?_, by rw [hδ1_eq, hb1_eq], fun α hα _ ↦ ?_⟩
    · rw [hδ1]; exact List.getElem_mem (Nat.mod_lt _ (by omega))
    · rw [hδ1_eq]
      have hlen := (mem_lowerWeightStrings_iff.mp (mem_lowerWeightNecklaces_iff.mp hα).1).1.1
      have hsym := (mem_lowerWeightStrings_iff.mp (mem_lowerWeightNecklaces_iff.mp hα).1).1.2
      simpa only [hlen] using le_replicate_of_forall_le fun x hx ↦ (hsym x hx).2
  · rcases delta1_spec_of_ne_firstActualNecklace hk hn hwkn hs hnw hne with
      ⟨_, _, _, _, _, _, hmem, hle, hmax⟩
    exact ⟨hmem, hle, hmax⟩

private theorem splitQ_isPrefix_delta2 {k n w : ℕ} (hk : 1 < k) (hn : 1 < n) (hw : w < k * n)
    {s : List ℕ} (hs : s ∈ lowerWeightStrings k n w)
    (hnw : s ∉ (Finset.range n).image (boundedWraparound k n w)) :
    splitQ s <+: delta2 k n w s := by
  have hs_kary := mem_karyStrings_iff.mpr (mem_lowerWeightStrings_iff.mp hs).1
  have hslen : s.length = n := (mem_lowerWeightStrings_iff.mp hs).1.1
  have hsym := (mem_lowerWeightStrings_iff.mp hs).1.2
  have hs_ne : s ≠ [] := List.ne_nil_of_length_pos (by omega)
  rcases delta2_spec hk hn hw hs hnw with ⟨i₂, hi₂, _, hδ2, _, _, hβ2_le, hδ2_min, _, _⟩
  set L := lowerWeightNecklaces k n w
  by_cases hp0 : splitP s = []
  · have hneck : IsNecklace s := (splitP_eq_nil_iff hs_ne).mp hp0
    have hb2_eq := beta2_eq_self_of_isNecklace hk hn hs_kary hneck
    rw [hb2_eq] at hβ2_le
    have hδ2_eq : delta2 k n w s = s := le_antisymm
      (hδ2_min s (mem_lowerWeightNecklaces_iff.mpr ⟨hs, hneck⟩) hb2_eq.le) hβ2_le
    rw [(splitQ_eq_self_iff hs_ne).mpr hneck, hδ2_eq]
  · set p := splitP s; set q := splitQ s; set j := p.length
    have hj_lt : j < n := by rw [← hslen]; exact length_splitP_lt hs_ne
    have hq_len : q.length = n - j := by rw [length_splitQ, ← length_splitP s, hslen]
    have hqp_mem : q ++ p ∈ lowerWeightStrings k n w := by
      rw [splitQ_append_splitP_eq_neck]; exact neck_mem_lowerWeightStrings hs
    have hqp_neck : IsNecklace (q ++ p) := by
      rw [splitQ_append_splitP_eq_neck]; exact isNecklace_neck hs_ne
    have htake_qp : (q ++ p).take (n - j) = q := by rw [← hq_len, List.take_left]
    rcases isNecklace_replace_suffix_replicate (m := j)
      (mem_karyStrings_iff.mpr (mem_lowerWeightStrings_iff.mp hqp_mem).1) hqp_neck hj_lt.le with
      ⟨hδ_kary, hδ_neck, _⟩
    rw [htake_qp] at hδ_kary hδ_neck
    set δ := q ++ List.replicate j k
    have hδ_wt : w ≤ weight δ := by
      have hp_wt : weight p ≤ j * k := by
        have hle := weight_le_of_getElem (s := p) (φ := List.replicate j k) (by simp [j])
          fun i hi ↦ by
            rw [List.getElem_replicate]
            have hmem : p[i] ∈ splitP s ++ splitQ s :=
              List.mem_append_left _ (List.getElem_mem hi)
            rw [splitP_append_splitQ s] at hmem
            exact (hsym _ hmem).2
        simpa only [weight_replicate] using hle
      have hsw := (mem_lowerWeightStrings_iff.mp hs).2
      have hspq : weight p + weight q = weight s := weight_splitP_add_weight_splitQ s
      simp only [δ, weight_append, weight_replicate]
      omega
    have hδ_L : δ ∈ L := mem_lowerWeightNecklaces_iff.mpr ⟨mem_lowerWeightStrings_iff.mpr
      ⟨mem_karyStrings_iff.mp hδ_kary, hδ_wt⟩, hδ_neck⟩
    have hq_b2 : q <+: beta2 k n s := splitQ_isPrefix_beta2 hk hn hs_kary
    have hβ2_le_δ : beta2 k n s ≤ δ := by
      rcases hq_b2 with ⟨tail, htail⟩
      have hb2_len : (beta2 k n s).length = n :=
        (mem_karyStrings_iff.mp (mem_necklaces_iff.mp (beta2_mem_necklaces hk hn hs_kary)).1).1
      have htail_len : tail.length = j := by
        have := congrArg List.length htail; rw [List.length_append, hq_len, hb2_len] at this; omega
      have htail_sym : ∀ y ∈ tail, y ≤ k := fun y hy ↦
        ((mem_karyStrings_iff.mp (mem_necklaces_iff.mp
          (beta2_mem_necklaces hk hn hs_kary)).1).2 y (htail ▸ List.mem_append_right _ hy)).2
      rw [← htail]
      have hle_tail : tail ≤ List.replicate j k := htail_len ▸ le_replicate_of_forall_le htail_sym
      by_contra hgt; push Not at hgt
      rcases List.lt_iff_strictPrefix_or_exists.mp hgt with hsp | ⟨idx, hidx, hp, hg⟩
      · exact absurd (by simp [δ, htail_len] : (q ++ tail).length = δ.length) hsp.length_lt.ne'
      · have hidx' : idx < q.length + j := by
          simp only [δ, List.length_append, htail_len, List.length_replicate, min_self] at hidx
          exact hidx
        by_cases hqidx : idx < q.length
        · rw [List.getElem_append_left hqidx, List.getElem_append_left hqidx] at hg
          exact lt_irrefl _ hg
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hg
          exact not_lt_of_ge hle_tail (lt_of_take_eq_of_getElem_lt (idx := idx - q.length)
            (by simp only [List.length_replicate]; omega) (by rw [htail_len]; omega)
            (fun i hi ↦ by
              have h := hp (q.length + i) (by omega)
              rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at h
              simpa only [Nat.add_sub_cancel_left] using h) hg)
    exact List.isPrefix_of_le_of_le_of_isPrefix
      ((List.le_of_isPrefix hq_b2).trans hβ2_le) (hδ2_min δ hδ_L hβ2_le_δ) (List.prefix_append q _)

/-- For $1 < k$, $1 < n$, $w < kn$, and any non-wraparound string
$\mathbf{s} \in \mathbf{S}_k(n, w^\uparrow)$, $\mathrm{splitP}(\mathbf{s})$ is a suffix of
$\mathrm{ap}(\delta_1)$. -/
theorem splitP_isSuffix_ap_delta1 {k n w : ℕ} (hk : 1 < k) (hn : 1 < n) (hw : w < k * n)
    {s : List ℕ} (hs : s ∈ lowerWeightStrings k n w)
    (hnw : s ∉ (Finset.range n).image (boundedWraparound k n w)) :
    splitP s <:+ ap (delta1 k n w s) := by
  by_cases hp0 : splitP s = []
  · exact hp0 ▸ List.nil_suffix
  · have hs_kary := mem_karyStrings_iff.mpr (mem_lowerWeightStrings_iff.mp hs).1
    have hslen : s.length = n := (mem_lowerWeightStrings_iff.mp hs).1.1
    have hs_ne : s ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hne_first : s ≠ firstActualNecklace k n w := fun heq ↦
      hp0 ((splitP_eq_nil_iff hs_ne).mpr (heq ▸ firstActualNecklace_isNecklace hk.le hn.le hw.le))
    rcases delta1_spec_of_ne_firstActualNecklace hk hn hw hs hnw hne_first with
      ⟨i₁, hi₁_add2, _, hδ1, hδ2, _, hδ1_mem, hδ1_le, hδ1_max⟩
    set L := lowerWeightNecklaces k n w; set δ₁ := delta1 k n w s; set δ₂ := delta2 k n w s
    set p := splitP s; set q := splitQ s; set j := p.length
    have hj_lt : j < n := by rw [← hslen]; exact length_splitP_lt hs_ne
    have hδ1_lws := (mem_lowerWeightNecklaces_iff.mp hδ1_mem).1
    have hδ1_neck : IsNecklace δ₁ := (mem_lowerWeightNecklaces_iff.mp hδ1_mem).2
    have hδ1_len : δ₁.length = n := (mem_lowerWeightStrings_iff.mp hδ1_lws).1.1
    have hδ1_sym := (mem_lowerWeightStrings_iff.mp hδ1_lws).1.2
    have hδ1_wt := (mem_lowerWeightStrings_iff.mp hδ1_lws).2
    have hp_δ1 : p <:+ δ₁ := by
      have hp_b1 := splitP_isSuffix_beta1 hk hn hs_kary
      by_cases hp_rep : p = List.replicate j k
      · by_cases hb1_L : beta1 k n s ∈ L
        · rwa [le_antisymm hδ1_le (hδ1_max _ hb1_L le_rfl)]
        · have hb1_mem := beta1_mem_necklaces hk hn hs_kary
          have hb1_lws := mem_karyStrings_iff.mp (mem_necklaces_iff.mp hb1_mem).1
          have hb1_neck := (mem_necklaces_iff.mp hb1_mem).2
          have hb1_len : (beta1 k n s).length = n := hb1_lws.1
          have hb1_lt : δ₁ < beta1 k n s := lt_of_le_of_ne hδ1_le fun heq ↦ hb1_L (heq ▸ hδ1_mem)
          set b := (beta1 k n s).take (n - j)
          have hb_len : b.length = n - j := by simp [b, hb1_len]
          have hb1_split : beta1 k n s = b ++ p := by
            change beta1 k n s = (beta1 k n s).take (n - j) ++ splitP s
            rw [eq_drop_of_isSuffix hp_b1, hb1_len, List.take_append_drop]
          set d₁p := δ₁.take (n - j); set d₁s := δ₁.drop (n - j)
          have hd₁p_len : d₁p.length = n - j := by simp [d₁p, hδ1_len]
          have hd₁s_len : d₁s.length = j := by simp [d₁s, hδ1_len]; omega
          have hδ1_split : δ₁ = d₁p ++ d₁s := (List.take_append_drop (n - j) δ₁).symm
          have hd₁_wsum : weight d₁p + weight d₁s = weight δ₁ :=
            weight_take_add_weight_drop δ₁ (n - j)
          by_contra hp_nsuf
          have hd₁s_ne : d₁s ≠ List.replicate j k := fun heq ↦
            hp_nsuf (by rw [hδ1_split, heq, ← hp_rep]; exact List.suffix_append _ _)
          have hd₁s_lt_wt : weight d₁s < j * k := by
            by_contra hge
            exact hd₁s_ne (hd₁s_len ▸ eq_replicate_of_weight_ge
              (fun y hy ↦ (hδ1_sym y (List.mem_of_mem_drop hy)).2)
              (by rw [hd₁s_len, Nat.mul_comm]; omega))
          have hd₁p_le_b : d₁p ≤ b := take_le_take_of_le hb1_lt.le (n - j)
            (by rw [hδ1_len]; exact Nat.sub_le _ _) (by rw [hb1_len]; exact Nat.sub_le _ _)
          by_cases heqb : d₁p = b
          · have hwt_lt : weight δ₁ < weight (beta1 k n s) := by
              rw [hδ1_split, hb1_split, heqb, hp_rep, weight_append, weight_append,
                weight_replicate]; omega
            exact hb1_L (mem_lowerWeightNecklaces_iff.mpr ⟨mem_lowerWeightStrings_iff.mpr
              ⟨hb1_lws, by omega⟩, hb1_neck⟩)
          · rcases isNecklace_replace_suffix_replicate (m := j)
              (mem_karyStrings_iff.mpr hb1_lws |> fun _ ↦ mem_karyStrings_iff.mpr
                (mem_lowerWeightStrings_iff.mp hδ1_lws).1)
              hδ1_neck hj_lt.le with ⟨hδ'_kary, hδ'_neck, hδ1_le_δ'⟩
            set δ' := d₁p ++ List.replicate j k
            have hδ'_lt_wt : δ₁ < δ' := lt_of_le_of_ne hδ1_le_δ' fun heq ↦
              hd₁s_ne (List.append_cancel_left (hδ1_split.symm.trans heq))
            have hδ'_wt : w ≤ weight δ' := by
              simp only [δ', weight_append, weight_replicate]; omega
            have hδ'_L : δ' ∈ L := mem_lowerWeightNecklaces_iff.mpr
              ⟨mem_lowerWeightStrings_iff.mpr ⟨mem_karyStrings_iff.mp hδ'_kary, hδ'_wt⟩, hδ'_neck⟩
            have hδ'_lt_b1 : δ' < beta1 k n s := append_lt_of_lt_prefix
              (hd₁p_len.trans hb_len.symm) (lt_of_le_of_ne hd₁p_le_b heqb) ⟨p, hb1_split.symm⟩ _
            exact not_lt_of_ge (hδ1_max δ' hδ'_L hδ'_lt_b1.le) hδ'_lt_wt
      · have hb1_L : beta1 k n s ∈ L := by
          rw [beta1_eq_neck_of_splitP_ne_replicate hk hn hs_kary hp0 hp_rep]
          exact mem_lowerWeightNecklaces_iff.mpr ⟨neck_mem_lowerWeightStrings hs,
            isNecklace_neck hs_ne⟩
        rwa [le_antisymm hδ1_le (hδ1_max _ hb1_L le_rfl)]
    by_cases hap : ap δ₁ = δ₁
    · rwa [hap]
    · set γ := ap δ₁; set g := γ.length; set d := n / g
      have hg_pos : 0 < g := length_ap_pos hδ1_neck.ne_nil
      have hdg : d * g = n := Nat.div_mul_cancel (hδ1_len ▸ length_ap_dvd δ₁)
      have hpow : wordPow γ d = δ₁ := by simpa [d, g, γ, hδ1_len] using wordPow_ap hδ1_neck.ne_nil
      have hg_lt_n : g < n := lt_of_le_of_ne (hδ1_len ▸ length_ap_le δ₁) fun heq ↦ hap <| by
        change ap δ₁ = δ₁; rw [ap_eq_take_length_ap, show (ap δ₁).length = g from rfl, heq,
          ← hδ1_len, List.take_length]
      have hd2 : 2 ≤ d := by
        by_contra hd1; have := Nat.mul_le_mul_right g (by omega : d ≤ 1); omega
      by_cases hplen : j ≤ g
      · exact isSuffix_of_isSuffix_of_length_le hp_δ1 (ap_isSuffix δ₁) hplen
      · push Not at hplen
        have hper : IsPeriodic L[i₁] := hδ1 ▸ isPeriodic_iff.mpr ⟨hδ1_neck.ne_nil, hap⟩
        rcases periodic_consecutive_prefix_and_aperiodic (by omega : i₁ + 1 < L.length) hper with
          ⟨hpref_ap, haper_succ⟩
        rw [← hδ1, ← hδ2] at hpref_ap; rw [← hδ2] at haper_succ
        rw [(isAperiodic_iff.mp haper_succ).2] at hpref_ap
        have hδ1_split : δ₁ = γ ++ wordPow γ (d - 1) := by
          conv_lhs => rw [← hpow, show d = 1 + (d - 1) by omega, wordPow_add, wordPow_one]
        have hpref_ap' : γ ++ wordPow γ (d - 1) <+: γ ++ δ₂ := by
          conv at hpref_ap => lhs; rw [hδ1_split]
          exact hpref_ap
        rcases hpref_ap' with ⟨rest, hrest⟩
        rw [List.append_assoc] at hrest
        have hw_pref_δ₂ : wordPow γ (d - 1) <+: δ₂ := ⟨rest, List.append_cancel_left hrest⟩
        have hq_len_le : q.length ≤ (wordPow γ (d - 1)).length := by
          rw [length_splitQ, hslen, length_wordPow]
          have hd_sub : (d - 1) * g + g = n := by
            calc (d - 1) * g + g = ((d - 1) + 1) * g := by ring
              _ = n := by rw [Nat.sub_add_cancel (by omega : 1 ≤ d), hdg]
          have hps : j = splitIdx s := length_splitP s
          change n - splitIdx s ≤ (d - 1) * g
          omega
        have hq_pref_w : q <+: wordPow γ (d - 1) := isPrefix_of_isPrefix_of_length_le
          (splitQ_isPrefix_delta2 hk hn hw hs hnw) hw_pref_δ₂ hq_len_le
        have hw_pref_δ₁ : wordPow γ (d - 1) <+: δ₁ := by
          rw [← hpow, show d = (d - 1) + 1 by omega, wordPow_add]; exact List.prefix_append _ _
        have hδ1_qp : δ₁ = q ++ p := eq_append_of_isPrefix_of_isSuffix
          (hq_pref_w.trans hw_pref_δ₁) hp_δ1
          (by
            rw [Nat.add_comm]
            exact (length_splitP_add_length_splitQ s).trans (hslen.trans hδ1_len.symm))
        have hps_idx : j = splitIdx s := length_splitP s
        set r := splitIdx s - g
        have hr_add : r + g = splitIdx s := by omega
        have hr_lt : r < s.length := by have := splitIdx_lt_length hs_ne; omega
        have hrot_rg : (s.rotate r).rotate g = δ₁ := by
          rw [List.rotate_rotate, hr_add, ← splitQ_append_splitP_eq_rotate, hδ1_qp]
        have hrot_δ₁ : δ₁.rotate ((d - 1) * g) = δ₁ :=
          (rotate_eq_self_iff_length_ap_dvd hδ1_neck.ne_nil ((d - 1) * g)).mpr
            (dvd_mul_left g (d - 1))
        have hg_add : g + (d - 1) * g = (s.rotate r).length := by
          rw [List.length_rotate, hslen]
          calc g + (d - 1) * g = (1 + (d - 1)) * g := by ring
            _ = n := by rw [show 1 + (d - 1) = d by omega, hdg]
        have hsr_eq_δ₁ : s.rotate r = δ₁ := by
          calc s.rotate r = (s.rotate r).rotate (s.rotate r).length := (List.rotate_length _).symm
            _ = (s.rotate r).rotate (g + (d - 1) * g) := by rw [← hg_add]
            _ = ((s.rotate r).rotate g).rotate ((d - 1) * g) := (List.rotate_rotate _ _ _).symm
            _ = δ₁ := hrot_rg ▸ hrot_δ₁
        have := splitIdx_le_of_isNecklace_rotate hr_lt (hsr_eq_δ₁.symm ▸ hδ1_neck)
        omega

/-- For $1 < k$, $1 < n$, $w < kn$, and any non-wraparound string
$\mathbf{s} \in \mathbf{S}_k(n, w^\uparrow)$, $\mathrm{splitQ}(\mathbf{s})$ is a prefix of
$\mathrm{ap}(\delta_2)\mathrm{ap}(\delta_3)$. -/
theorem splitQ_isPrefix_ap_delta2_append_ap_delta3 {k n w : ℕ} (hk : 1 < k) (hn : 1 < n)
    (hw : w < k * n) {s : List ℕ} (hs : s ∈ lowerWeightStrings k n w)
    (hnw : s ∉ (Finset.range n).image (boundedWraparound k n w)) :
    splitQ s <+: ap (delta2 k n w s) ++ ap (delta3 k n w s) := by
  rcases delta2_spec hk hn hw hs hnw with ⟨i₂, hi₂, _, hδ2, hδ3, _, _, _, _, _⟩
  have hq_δ2 := splitQ_isPrefix_delta2 hk hn hw hs hnw
  have hδ2_ne : delta2 k n w s ≠ [] :=
    hδ2 ▸ (mem_lowerWeightNecklaces_iff.mp (List.getElem_mem (by omega))).2.ne_nil
  by_cases hap : ap (delta2 k n w s) = delta2 k n w s
  · rw [hap]; exact hq_δ2.trans (List.prefix_append _ _)
  · have hper : IsPeriodic (lowerWeightNecklaces k n w)[i₂] :=
      hδ2 ▸ isPeriodic_iff.mpr ⟨hδ2_ne, hap⟩
    have hpref := (periodic_consecutive_prefix_and_aperiodic hi₂ hper).1
    rw [← hδ2, ← hδ3] at hpref
    exact hq_δ2.trans hpref

/-- For $1 < k$, $1 < n$, $w < kn$, and any non-wraparound string
$\mathbf{s} \in \mathbf{S}_k(n, w^\uparrow)$, $\mathbf{s}$ is a substring (infix) of
$\mathrm{ap}(\delta_1)\mathrm{ap}(\delta_2)\mathrm{ap}(\delta_3)$. -/
theorem infix_ap_bounded_triple {k n w : ℕ} (hk : 1 < k) (hn : 1 < n) (hw : w < k * n)
    {s : List ℕ} (hs : s ∈ lowerWeightStrings k n w)
    (hnw : s ∉ (Finset.range n).image (boundedWraparound k n w)) :
    s <:+: ap (delta1 k n w s) ++ ap (delta2 k n w s) ++ ap (delta3 k n w s) := by
  rcases splitP_isSuffix_ap_delta1 hk hn hw hs hnw with ⟨u, hu⟩
  rcases splitQ_isPrefix_ap_delta2_append_ap_delta3 hk hn hw hs hnw with ⟨v, hv⟩
  refine ⟨u, v, ?_⟩
  calc u ++ s ++ v = u ++ (splitP s ++ splitQ s) ++ v := by rw [splitP_append_splitQ]
    _ = (u ++ splitP s) ++ (splitQ s ++ v) := by simp only [List.append_assoc]
    _ = ap (delta1 k n w s) ++ ap (delta2 k n w s) ++ ap (delta3 k n w s) := by
        rw [hu, hv, List.append_assoc]

end Papers.arxiv_2603_11934
