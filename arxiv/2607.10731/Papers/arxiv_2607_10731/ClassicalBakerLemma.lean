module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Kumar Baghel, "On the upper bound of
   the generalization of $\mathsf{FFD}$ to solve $q$BP for some special cases",
   arXiv:2607.10731, https://arxiv.org/abs/2607.10731. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10731.Defs
public import Papers.arxiv_2607_10731.Structure
public import Papers.arxiv_2607_10731.WeightingFramework

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Classical $q = 1$ (Baker 1985) FFD Invariants, Case (A2), and Lemma 3.1.1

Establishes the $q = 1$ (classical First-Fit Decreasing) history invariants and proves the first
two $q = 1$ specializations of `arXiv:2607.10731`:

- **Core $q = 1$ FFD history invariant** (`ffdqPackRealStream_earlier_blocks_item`,
  `bin_pairwise_of_ffdqPackRealStream`, `dropLast_load_gt_sub_x_q1`).
- **Case (A2) at $q = 1$** (`case_A2_q_eq_one`, `main.tex:506-509`):
  $x > S / 2 \implies \mathsf{FFDq}(D'_1) = \mathsf{OPT}(D'_1)$.
- **Lemma 3.1.1 at $q = 1$ (Baker 1985, Lemma 1)** (`lemma_3_1_1_q_eq_one`, `main.tex:363-366`):
  for $x > S / 6$, any valid packing `opt` of $D'_1$, and any `WeightingFunction`,
  $W(2, L_{\mathrm{OPT}}) \le W(2, L_{\mathrm{FFD}}) + W(3, L_{\mathrm{FFD}})$ with zero
  exceptions.
-/

public section

namespace Papers.arxiv_2607_10731

open scoped List

/-! ## Core $q = 1$ FFD history and blocking invariants -/

private theorem sum_nonneg_of_pos {n : ℕ} {size : Fin n → ℝ} (hpos : ∀ i, 0 < size i)
    (b : List (Fin n)) : 0 ≤ (b.map size).sum := by
  induction b with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [hpos a]

private theorem sum_sublist_le {n : ℕ} {size : Fin n → ℝ} (hpos : ∀ i, 0 < size i)
    {b₁ b₂ : List (Fin n)} (hsub : b₁ <+ b₂) :
    (b₁.map size).sum ≤ (b₂.map size).sum := by
  induction hsub with
  | slnil => simp
  | cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [hpos a]
  | cons_cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith

private theorem ffdqInsert_earlier_blocks {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    [LinearOrder R] [DecidableLE R] {S : R} {size : ι → R} {a : ι}
    {bins : List (List ι)} (ha_fresh : ∀ b ∈ bins, a ∉ b)
    (r s : ℕ) (hrs : r < s) (hs : s < (ffdqInsert S size a bins).length)
    (ha_in : a ∈ (ffdqInsert S size a bins)[s]'hs) :
    ∃ hr : r < bins.length, S < ((bins[r]'hr).map size).sum + size a := by
  induction bins generalizing r s with
  | nil =>
    rw [ffdqInsert_nil, List.length_singleton] at hs
    omega
  | cons b bs ih =>
    by_cases hcond : (b.map size).sum + size a ≤ S ∧ a ∉ b
    · have hins : ffdqInsert S size a (b :: bs) = (b ++ [a]) :: bs :=
        ffdqInsert_cons_of_fits hcond
      cases s with
      | zero => omega
      | succ s' =>
        have hmem : a ∈ bs[s']'(by simp [hins] at hs; omega) := by
          simpa [hins] using ha_in
        exact absurd hmem (ha_fresh _ (List.mem_cons_of_mem _ (List.getElem_mem _)))
    · have hins : ffdqInsert S size a (b :: bs) = b :: ffdqInsert S size a bs :=
        ffdqInsert_cons_of_not_fits hcond
      cases r with
      | zero =>
        refine ⟨Nat.zero_lt_succ _, ?_⟩
        have hna : a ∉ b := ha_fresh b List.mem_cons_self
        have hnotle : ¬ (b.map size).sum + size a ≤ S := fun hle ↦ hcond ⟨hle, hna⟩
        exact not_le.mp hnotle
      | succ r' =>
        cases s with
        | zero => omega
        | succ s' =>
          have hs' : s' < (ffdqInsert S size a bs).length := by simp [hins] at hs; omega
          have ha_in' : a ∈ (ffdqInsert S size a bs)[s']'hs' := by simpa [hins] using ha_in
          obtain ⟨hr', hgt⟩ := ih (fun c hc ↦ ha_fresh c (List.mem_cons_of_mem _ hc))
            r' s' (by omega) hs' ha_in'
          exact ⟨Nat.succ_lt_succ hr', hgt⟩

private theorem mem_ffdqInsert_getElem {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    [LinearOrder R] [DecidableLE R] {S : R} {size : ι → R} (a : ι) (bs : List (List ι))
    (j : ℕ) (hj : j < bs.length) (z : ι)
    (hz : z ∈ (ffdqInsert S size a bs)[j]'(lt_of_lt_of_le hj (length_ffdqInsert_le S size a bs))) :
    z ∈ bs[j]'hj ∨ z = a := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    by_cases hcond : (b.map size).sum + size a ≤ S ∧ a ∉ b
    · have hins : ffdqInsert S size a (b :: bs) = (b ++ [a]) :: bs :=
        ffdqInsert_cons_of_fits hcond
      cases j with
      | zero =>
        have hz' : z ∈ b ++ [a] := by simpa [hins] using hz
        simpa using hz'
      | succ j' =>
        left; simpa [hins] using hz
    · have hins : ffdqInsert S size a (b :: bs) = b :: ffdqInsert S size a bs :=
        ffdqInsert_cons_of_not_fits hcond
      cases j with
      | zero => left; simpa [hins] using hz
      | succ j' =>
        have hj' : j' < bs.length := Nat.lt_of_succ_lt_succ hj
        have hz' : z ∈ (ffdqInsert S size a bs)[j']'(lt_of_lt_of_le hj'
            (length_ffdqInsert_le S size a bs)) := by simpa [hins] using hz
        exact ih j' hj' hz'

private theorem ffdqPackFrom_earlier_blocks_item {n : ℕ} {S : ℝ} {size : Fin n → ℝ}
    (hpos : ∀ i, 0 < size i)
    {acc : List (List (Fin n))} {s : List (Fin n)}
    (hs_nd : s.Nodup)
    (hs_sorted : s.Pairwise (fun i j ↦ size j ≤ size i))
    (hdisj : ∀ a ∈ s, ∀ b ∈ acc, a ∉ b)
    (hacc_ge : ∀ a ∈ s, ∀ b ∈ acc, ∀ z ∈ b, size a ≤ size z)
    (hacc_inv : ∀ {r k : ℕ} (hrk : r < k) (hk : k < acc.length) (y : Fin n),
      y ∈ acc[k]'hk →
      S < (((acc[r]'(lt_trans hrk hk)).filter
        (fun z ↦ @decide (size y ≤ size z) (Classical.propDecidable _))).map size).sum + size y) :
    ∀ {r k : ℕ} (hrk : r < k)
      (hk : k < (@ffdqPackFrom (Fin n) ℝ _ _ _ (Classical.decRel (· ≤ ·)) S size acc s).length)
      (y : Fin n),
      y ∈ (@ffdqPackFrom (Fin n) ℝ _ _ _ (Classical.decRel (· ≤ ·)) S size acc s)[k]'hk →
      S < ((((@ffdqPackFrom (Fin n) ℝ _ _ _ (Classical.decRel (· ≤ ·)) S size acc s)[r]'(
        lt_trans hrk hk)).filter
        (fun z ↦ @decide (size y ≤ size z) (Classical.propDecidable _))).map size).sum +
        size y := by
  induction s generalizing acc with
  | nil =>
    intro r k hrk hk y hy
    exact hacc_inv hrk hk y hy
  | cons a s ih =>
    rw [List.nodup_cons] at hs_nd
    rw [List.pairwise_cons] at hs_sorted
    let acc' := @ffdqInsert (Fin n) ℝ _ _ _ (Classical.decRel (· ≤ ·)) S size a acc
    have hdisj' : ∀ x ∈ s, ∀ b ∈ acc', x ∉ b := by
      intro x hx b hb
      rcases @mem_ffdqInsert (Fin n) ℝ _ _ _ (Classical.decRel (· ≤ ·)) _ _ _ _ _ hb with
        hb0 | ⟨b₀, hb₀, _, _, rfl⟩ | rfl
      · exact hdisj x (List.mem_cons_of_mem _ hx) b hb0
      · intro hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · exact hdisj x (List.mem_cons_of_mem _ hx) b₀ hb₀ h1
        · rw [List.mem_singleton.mp h2] at hx
          exact hs_nd.1 hx
      · intro hmem
        rw [List.mem_singleton.mp hmem] at hx
        exact hs_nd.1 hx
    have hacc_ge' : ∀ x ∈ s, ∀ b ∈ acc', ∀ z ∈ b, size x ≤ size z := by
      intro x hx b hb z hz
      rcases @mem_ffdqInsert (Fin n) ℝ _ _ _ (Classical.decRel (· ≤ ·)) _ _ _ _ _ hb with
        hb0 | ⟨b₀, hb₀, _, _, rfl⟩ | rfl
      · exact hacc_ge x (List.mem_cons_of_mem _ hx) b hb0 z hz
      · rcases List.mem_append.mp hz with h1 | h2
        · exact hacc_ge x (List.mem_cons_of_mem _ hx) b₀ hb₀ z h1
        · rw [List.mem_singleton.mp h2]
          exact hs_sorted.1 x hx
      · rw [List.mem_singleton.mp hz]
        exact hs_sorted.1 x hx
    have hacc_inv' : ∀ {r k : ℕ} (hrk : r < k) (hk : k < acc'.length) (y : Fin n),
        y ∈ acc'[k]'hk →
        S < (((acc'[r]'(lt_trans hrk hk)).filter
          (fun z ↦ @decide (size y ≤ size z) (Classical.propDecidable _))).map size).sum +
            size y := by
      intro r k hrk hk y hy
      by_cases hya : y = a
      · subst hya
        obtain ⟨hr_acc, hgt⟩ := @ffdqInsert_earlier_blocks (Fin n) ℝ _ _ _
          (Classical.decRel (· ≤ ·)) S size y acc (hdisj y List.mem_cons_self) r k hrk hk hy
        obtain ⟨ext, hext⟩ := @ffdqInsert_prefix_mono (Fin n) ℝ _ _ _
          (Classical.decRel (· ≤ ·)) S size y acc r hr_acc
        have hall : (acc[r]'hr_acc).filter
            (fun z ↦ @decide (size y ≤ size z) (Classical.propDecidable _)) = acc[r]'hr_acc := by
          rw [List.filter_eq_self]
          intro z hz
          exact decide_eq_true (hacc_ge y List.mem_cons_self _ (List.getElem_mem hr_acc) z hz)
        have hsub : acc[r]'hr_acc <+ (acc'[r]'(lt_trans hrk hk)).filter
            (fun z ↦ @decide (size y ≤ size z) (Classical.propDecidable _)) := by
          rw [show acc'[r]'(lt_trans hrk hk) = acc[r]'hr_acc ++ ext from hext,
            List.filter_append, hall]
          exact List.sublist_append_left _ _
        have hle := sum_sublist_le hpos hsub
        linarith
      · have hk_acc : k < acc.length := by
          by_contra hge
          have hlen_le := @length_ffdqInsert_le_succ (Fin n) ℝ _ _ _
            (Classical.decRel (· ≤ ·)) S size a acc
          have hlen_succ : acc'.length = acc.length + 1 := by
            dsimp only [acc'] at hk ⊢; omega
          have hblk := (@ffdqInsert_length_eq_succ_iff (Fin n) ℝ _ _ _
            (Classical.decRel (· ≤ ·)) S size a acc).mp hlen_succ
          have heq := @ffdqInsert_of_opens (Fin n) ℝ _ _ _
            (Classical.decRel (· ≤ ·)) S size a acc hblk
          have hk_eq : k = acc.length := by omega
          have hget : acc'[k]'hk = [a] := by simp [acc', heq, hk_eq]
          rw [hget, List.mem_singleton] at hy
          exact hya hy
        have hy_acc : y ∈ acc[k]'hk_acc := by
          rcases @mem_ffdqInsert_getElem (Fin n) ℝ _ _ _ (Classical.decRel (· ≤ ·))
              S size a acc k hk_acc y hy with h1 | hEq
          · exact h1
          · exact absurd hEq hya
        have hr_acc : r < acc.length := lt_trans hrk hk_acc
        obtain ⟨ext_r, hext_r⟩ := @ffdqInsert_prefix_mono (Fin n) ℝ _ _ _
          (Classical.decRel (· ≤ ·)) S size a acc r hr_acc
        have hgt := hacc_inv hrk hk_acc y hy_acc
        have hsub : (acc[r]'hr_acc).filter
            (fun z ↦ @decide (size y ≤ size z) (Classical.propDecidable _)) <+
            (acc'[r]'(lt_trans hrk hk)).filter
              (fun z ↦ @decide (size y ≤ size z) (Classical.propDecidable _)) := by
          rw [show acc'[r]'(lt_trans hrk hk) = acc[r]'hr_acc ++ ext_r from hext_r,
            List.filter_append]
          exact List.sublist_append_left _ _
        have hle := sum_sublist_le hpos hsub
        linarith
    intro r k hrk hk y hy
    exact ih hs_nd.2 hs_sorted.2 hdisj' hacc_ge' hacc_inv' hrk hk y hy

/-- **Core $q = 1$ FFD history invariant**: when packing a `Nodup` stream `s` ordered in
non-increasing size, for any bins `r < k` and any item `y ∈ bins[k]`, the items in `bins[r]` of
size `≥ size y` already blocked `y` by capacity. -/
theorem ffdqPackRealStream_earlier_blocks_item {n : ℕ} {S : ℝ} {size : Fin n → ℝ}
    (hpos : ∀ i, 0 < size i) {s : List (Fin n)} (hs_nd : s.Nodup)
    (hs_sorted : s.Pairwise (fun i j ↦ size j ≤ size i))
    {r k : ℕ} (hrk : r < k) (hk : k < (ffdqPackRealStream S size s).length) (y : Fin n)
    (hy : y ∈ (ffdqPackRealStream S size s)[k]'hk) :
    S < ((((ffdqPackRealStream S size s)[r]'(lt_trans hrk hk)).filter
      (fun z ↦ @decide (size y ≤ size z) (Classical.propDecidable _))).map size).sum + size y := by
  have h := ffdqPackFrom_earlier_blocks_item (acc := []) hpos hs_nd hs_sorted
    (by simp) (by simp) (by simp) hrk
    (by simpa [ffdqPackRealStream_eq_stream, ffdqPackStream_eq] using hk) y
    (by simpa [ffdqPackRealStream_eq_stream, ffdqPackStream_eq] using hy)
  simpa [ffdqPackRealStream_eq_stream, ffdqPackStream_eq] using h

private theorem bin_pairwise_of_ffdqPackFrom {n : ℕ} {S : ℝ} {size : Fin n → ℝ}
    {acc : List (List (Fin n))} {s : List (Fin n)}
    (hs_sorted : s.Pairwise (fun i j ↦ size j ≤ size i))
    (hacc_ge : ∀ a ∈ s, ∀ b ∈ acc, ∀ z ∈ b, size a ≤ size z)
    (hacc_pw : ∀ b ∈ acc, b.Pairwise (fun i j ↦ size j ≤ size i)) :
    ∀ b ∈ @ffdqPackFrom (Fin n) ℝ _ _ _ (Classical.decRel (· ≤ ·)) S size acc s,
      b.Pairwise (fun i j ↦ size j ≤ size i) := by
  induction s generalizing acc with
  | nil => exact hacc_pw
  | cons a s ih =>
    rw [List.pairwise_cons] at hs_sorted
    apply ih hs_sorted.2
    · intro x hx b hb z hz
      rcases @mem_ffdqInsert (Fin n) ℝ _ _ _ (Classical.decRel (· ≤ ·)) _ _ _ _ _ hb with
        hb0 | ⟨b₀, hb₀, _, _, rfl⟩ | rfl
      · exact hacc_ge x (List.mem_cons_of_mem _ hx) b hb0 z hz
      · rcases List.mem_append.mp hz with h1 | h2
        · exact hacc_ge x (List.mem_cons_of_mem _ hx) b₀ hb₀ z h1
        · rw [List.mem_singleton.mp h2]; exact hs_sorted.1 x hx
      · rw [List.mem_singleton.mp hz]; exact hs_sorted.1 x hx
    · intro b hb
      rcases @mem_ffdqInsert (Fin n) ℝ _ _ _ (Classical.decRel (· ≤ ·)) _ _ _ _ _ hb with
        hb0 | ⟨b₀, hb₀, _, _, rfl⟩ | rfl
      · exact hacc_pw b hb0
      · rw [List.pairwise_append]
        exact ⟨hacc_pw b₀ hb₀, List.pairwise_singleton _ _, fun z hz w hw ↦ by
          rw [List.mem_singleton.mp hw]
          exact hacc_ge a List.mem_cons_self b₀ hb₀ z hz⟩
      · exact List.pairwise_singleton _ _

/-- Every bin produced by `ffdqPackRealStream` on a non-increasing stream is itself non-increasing
in size. -/
theorem bin_pairwise_of_ffdqPackRealStream {n : ℕ} {S : ℝ} {size : Fin n → ℝ}
    {s : List (Fin n)} (hs_sorted : s.Pairwise (fun i j ↦ size j ≤ size i)) :
    ∀ b ∈ ffdqPackRealStream S size s, b.Pairwise (fun i j ↦ size j ≤ size i) := by
  rw [ffdqPackRealStream_eq_stream]
  exact bin_pairwise_of_ffdqPackFrom hs_sorted (by simp) (by simp)

/-! ## Basic $q = 1$ subinstance properties -/

/-- At $q = 1$, the subinstance stream $D'_1$ is the prefix of `finRange` through `x`. -/
theorem subinstanceStream_one_eq (inst : QBPInstance) (hD : 0 < inst.numItems) :
    subinstanceStream inst 1 hD (le_refl 1) =
      (List.finRange inst.numItems).take ((lastBinFirstItem inst 1 hD (le_refl 1)).val + 1) := by
  rw [subinstanceStream_eq_append]
  simp [qCopies_zero]

/-- At $q = 1$, the subinstance stream $D'_1$ has no duplicate item indices. -/
theorem subinstanceStream_one_nodup (inst : QBPInstance) (hD : 0 < inst.numItems) :
    (subinstanceStream inst 1 hD (le_refl 1)).Nodup := by
  rw [subinstanceStream_one_eq]
  exact (List.nodup_finRange inst.numItems).take

/-- At $q = 1$, the subinstance stream $D'_1$ is sorted in non-increasing order of size. -/
theorem subinstanceStream_one_sorted (inst : QBPInstance) (hD : 0 < inst.numItems) :
    (subinstanceStream inst 1 hD (le_refl 1)).Pairwise (fun i j ↦ inst.size j ≤ inst.size i) := by
  rw [subinstanceStream_one_eq]
  have hfr : (List.finRange inst.numItems).Pairwise (fun i j ↦ i ≤ j) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.getElem_finRange]
    exact Fin.mk_le_mk.mpr (le_of_lt hab)
  exact (hfr.imp fun h ↦ inst.antitone h).sublist (List.take_sublist _ _)

/-- Every item in $D'_1$ has size at least $x$. -/
theorem size_ge_x_of_mem_subOne (inst : QBPInstance) (hD : 0 < inst.numItems)
    {i : Fin inst.numItems} (hi : i ∈ subinstanceStream inst 1 hD (le_refl 1)) :
    lastBinFirstSize inst 1 hD (le_refl 1) ≤ inst.size i := by
  rw [subinstanceStream_one_eq] at hi
  rw [lastBinFirstSize_eq]
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hi
  rw [List.length_take, List.length_finRange] at hk
  rw [List.getElem_take, List.getElem_finRange] at hget
  have hle : i ≤ lastBinFirstItem inst 1 hD (le_refl 1) := by
    have hval : i.val = k := congrArg Fin.val hget.symm
    exact Fin.mk_le_mk.mpr (by omega)
  exact inst.antitone hle

/-- At $q = 1$, every non-last bin of $\mathsf{FFDq}(D'_1)$ has load strictly greater than
$S - x$. -/
theorem dropLast_load_gt_sub_x_q1 (inst : QBPInstance) (hD : 0 < inst.numItems) :
    ∀ b ∈ (ffdqPackSub inst 1 hD (le_refl 1)).dropLast,
      inst.cap - lastBinFirstSize inst 1 hD (le_refl 1) < (b.map inst.size).sum := by
  let pack := ffdqPackSub inst 1 hD (le_refl 1)
  let u := lastBinFirstItem inst 1 hD (le_refl 1)
  let stream := subinstanceStream inst 1 hD (le_refl 1)
  have hstream_ne : stream ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    dsimp only [stream] at hlen
    rw [subinstanceStream_one_eq, List.length_take, List.length_finRange, List.length_nil] at hlen
    omega
  have hpack_ne : pack ≠ [] := by
    dsimp only [pack]
    rw [ffdqPackSub_eq_realStream]
    exact ffdqPackRealStream_ne_nil hstream_ne
  have hlast_eq : pack.getLast hpack_ne = [u] :=
    ffdqPackSub_getLast_eq_singleton inst 1 hD (le_refl 1) hpack_ne
  have hpack_valid : IsQBPPacking inst.cap inst.size stream pack := by
    dsimp only [pack, stream]
    rw [ffdqPackSub_eq_realStream]
    exact isQBPPacking_ffdqPackRealStream fun i _ ↦ inst.size_le i
  have hnd_flat : pack.flatten.Nodup :=
    hpack_valid.perm.nodup_iff.mpr (subinstanceStream_one_nodup inst hD)
  intro b hb
  have hblk := lastBin_head_blocks_dropLast_real (S := inst.cap) (size := inst.size)
    (fun i ↦ le_of_lt (inst.size_pos i)) hstream_ne b
    (by simpa [pack, ffdqPackSub_eq_realStream] using hb)
  have hhead : ((ffdqPackRealStream inst.cap inst.size stream).getLast
      (ffdqPackRealStream_ne_nil hstream_ne)).head
      (ne_nil_of_mem_ffdqPackRealStream (List.getLast_mem _)) = u := by
    have h1 : (ffdqPackRealStream inst.cap inst.size stream).getLast
        (ffdqPackRealStream_ne_nil hstream_ne) = [u] := by
      simpa [pack, ffdqPackSub_eq_realStream] using hlast_eq
    simp [h1]
  rw [hhead] at hblk
  rcases hblk with hgt | hmem
  · rw [lastBinFirstSize_eq]; linarith
  · exfalso
    have hsplit : pack = pack.dropLast ++ [[u]] := by
      have h := (List.dropLast_append_getLast hpack_ne).symm
      rwa [hlast_eq] at h
    rw [hsplit, List.flatten_append, List.flatten_singleton, List.nodup_append] at hnd_flat
    have hu_in_drop : u ∈ pack.dropLast.flatten := List.mem_flatten.mpr ⟨b, hb, hmem⟩
    exact hnd_flat.2.2 u hu_in_drop u List.mem_cons_self rfl

/-! ## 1. Case (A2) at $q = 1$ (`main.tex:506-509`) -/

/-- **Proposition 3.1.1, Case (A2) at $q = 1$** (`main.tex:506-509`):
when $q = 1$ and $x > S / 2$, every item of $D'_1$ exceeds $S / 2$, so every bin of any valid
packing holds at most one item and $\mathsf{FFDq}(D'_1) = \mathsf{OPT}(D'_1)$. -/
theorem case_A2_q_eq_one (inst : QBPInstance) (hD : 0 < inst.numItems)
    (hx : inst.cap / 2 < lastBinFirstSize inst 1 hD (le_refl 1)) :
    ffdqBinsSub inst 1 hD (le_refl 1) =
      optBins inst.cap inst.size (subinstanceStream inst 1 hD (le_refl 1)) := by
  let stream := subinstanceStream inst 1 hD (le_refl 1)
  have hpack : IsQBPPacking inst.cap inst.size stream (ffdqPackSub inst 1 hD (le_refl 1)) := by
    rw [ffdqPackSub_eq_realStream]
    exact isQBPPacking_ffdqPackRealStream fun i _ ↦ inst.size_le i
  apply le_antisymm
  · obtain ⟨opt, hopt_opt⟩ := exists_optimal_packing (S := inst.cap) (size := inst.size)
      (stream := stream) (fun i _ ↦ inst.size_le i)
    obtain ⟨hopt, hopt_len⟩ := isOptimalQBPPacking_iff.mp hopt_opt
    have hopt_one : ∀ b ∈ opt, b.length ≤ 1 := by
      intro b hb
      cases b with
      | nil => simp
      | cons i₁ t =>
        cases t with
        | nil => simp
        | cons i₂ rest =>
          exfalso
          have hi₁ : i₁ ∈ stream := hopt.perm.subset (List.mem_flatten.mpr ⟨_, hb, by simp⟩)
          have hi₂ : i₂ ∈ stream := hopt.perm.subset (List.mem_flatten.mpr ⟨_, hb, by simp⟩)
          have hs₁ := size_ge_x_of_mem_subOne inst hD hi₁
          have hs₂ := size_ge_x_of_mem_subOne inst hD hi₂
          have hcap := hopt.sum_le _ hb
          have hrem : 0 ≤ (rest.map inst.size).sum := sum_nonneg_of_pos inst.size_pos rest
          simp only [List.map_cons, List.sum_cons] at hcap
          linarith
    have hlen_le : ∀ bs : List (List (Fin inst.numItems)),
        (∀ b ∈ bs, b.length ≤ 1) → bs.flatten.length ≤ bs.length := by
      intro bs hbs
      induction bs with
      | nil => simp
      | cons b bs ih =>
        simp only [List.flatten_cons, List.length_append, List.length_cons]
        have hb := hbs b List.mem_cons_self
        have ht := ih fun c hc ↦ hbs c (List.mem_cons_of_mem _ hc)
        omega
    have hffd_ge : ∀ bs : List (List (Fin inst.numItems)),
        (∀ b ∈ bs, b ≠ []) → bs.length ≤ bs.flatten.length := by
      intro bs hbs
      induction bs with
      | nil => simp
      | cons b bs ih =>
        simp only [List.flatten_cons, List.length_append, List.length_cons]
        have hb : 1 ≤ b.length := List.length_pos_iff.mpr (hbs b List.mem_cons_self)
        have ht := ih fun c hc ↦ hbs c (List.mem_cons_of_mem _ hc)
        omega
    have h1 := hffd_ge (ffdqPackSub inst 1 hD (le_refl 1)) fun b hb ↦ by
      rw [ffdqPackSub_eq_realStream] at hb
      exact ne_nil_of_mem_ffdqPackRealStream hb
    have h2 := hlen_le opt hopt_one
    rw [hpack.perm.length_eq] at h1
    rw [hopt.perm.length_eq] at h2
    rw [ffdqBinsSub_eq_length, ← hopt_len]
    omega
  · rw [ffdqBinsSub_eq_length]
    exact optBins_le_of_isQBPPacking hpack

/-! ## 2. Lemma 3.1.1 at $q = 1$ (Baker 1985, Lemma 1, `main.tex:363-366`) -/

private theorem sorted_dominance_sum_le_aux (W : WeightingFunction) :
    ∀ (ys' zs' : List ℝ),
      ys'.Pairwise (fun x y ↦ y ≤ x) →
      zs'.Pairwise (fun x y ↦ y ≤ x) →
      (∀ t : ℝ,
        (ys'.filter (fun y ↦ @decide (t ≤ y) (Classical.propDecidable _))).length ≤
        (zs'.filter (fun z ↦ @decide (t ≤ z) (Classical.propDecidable _))).length) →
      (ys'.map W.weight).sum ≤ (zs'.map W.weight).sum
  | [], zs', _, _, _ => by
    simp only [List.map_nil, List.sum_nil]
    exact List.sum_nonneg fun x hx ↦ by
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
      exact W.nonneg z
  | y :: yt, [], _, _, hdom' => by
    exfalso
    have h1 := hdom' y
    simp only [List.filter_cons, @decide_eq_true _ (Classical.propDecidable _) (le_refl y),
      ↓reduceIte, List.length_cons, List.filter_nil, List.length_nil] at h1
    omega
  | y :: yt, z :: zt, hy_pw, hz_pw, hdom' => by
    have hyz : y ≤ z := by
      by_contra hlt
      push Not at hlt
      have hz_all : ∀ w ∈ z :: zt, ¬ (y ≤ w) := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact not_le.mpr hlt
        · have hle : w ≤ z := (List.pairwise_cons.mp hz_pw).1 w hw'
          linarith
      have hzero : ((z :: zt).filter
          (fun w ↦ @decide (y ≤ w) (Classical.propDecidable _))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro w hw
        simp [hz_all w hw]
      have h1 := hdom' y
      rw [hzero] at h1
      simp only [List.filter_cons, @decide_eq_true _ (Classical.propDecidable _) (le_refl y),
        ↓reduceIte, List.length_cons] at h1
      omega
    have hdom_tail : ∀ t : ℝ,
        (yt.filter (fun w ↦ @decide (t ≤ w) (Classical.propDecidable _))).length ≤
        (zt.filter (fun w ↦ @decide (t ≤ w) (Classical.propDecidable _))).length := by
      intro t
      by_cases hty : t ≤ y
      · have htz : t ≤ z := le_trans hty hyz
        have h1 := hdom' t
        simp only [List.filter_cons, @decide_eq_true _ (Classical.propDecidable _) hty,
          @decide_eq_true _ (Classical.propDecidable _) htz, ↓reduceIte, List.length_cons] at h1
        omega
      · have hzero : (yt.filter
            (fun w ↦ @decide (t ≤ w) (Classical.propDecidable _))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro w hw
          have hwy : w ≤ y := (List.pairwise_cons.mp hy_pw).1 w hw
          have hnot : ¬ t ≤ w := fun htw ↦ hty (le_trans htw hwy)
          simp [hnot]
        omega
    simp only [List.map_cons, List.sum_cons]
    have hhead := W.mono hyz
    have htail := sorted_dominance_sum_le_aux W yt zt (List.pairwise_cons.mp hy_pw).2
      (List.pairwise_cons.mp hz_pw).2 hdom_tail
    linarith

private theorem sorted_dominance_sum_le (W : WeightingFunction) (ys zs : List ℝ)
    (hdom : ∀ t : ℝ,
      (ys.filter (fun y ↦ @decide (t ≤ y) (Classical.propDecidable _))).length ≤
      (zs.filter (fun z ↦ @decide (t ≤ z) (Classical.propDecidable _))).length) :
    (ys.map W.weight).sum ≤ (zs.map W.weight).sum := by
  let leR : ℝ → ℝ → Bool := fun x y ↦ @decide (y ≤ x) (Classical.propDecidable _)
  let ys' := ys.mergeSort leR
  let zs' := zs.mergeSort leR
  have hyp : ys' ~ ys := List.mergeSort_perm ys leR
  have hzp : zs' ~ zs := List.mergeSort_perm zs leR
  have hy_pw : ys'.Pairwise (fun x y ↦ y ≤ x) := by
    have hp := List.pairwise_mergeSort (le := leR)
      (by intro a b c h1 h2; simp only [leR, @decide_eq_true_eq _ (Classical.propDecidable _)]
          at h1 h2 ⊢; exact le_trans h2 h1)
      (by intro a b
          simp only [leR, Bool.or_eq_true, @decide_eq_true_eq _ (Classical.propDecidable _)]
          exact le_total b a)
      ys
    exact hp.imp fun h ↦ by
      simpa only [leR, @decide_eq_true_eq _ (Classical.propDecidable _)] using h
  have hz_pw : zs'.Pairwise (fun x y ↦ y ≤ x) := by
    have hp := List.pairwise_mergeSort (le := leR)
      (by intro a b c h1 h2; simp only [leR, @decide_eq_true_eq _ (Classical.propDecidable _)]
          at h1 h2 ⊢; exact le_trans h2 h1)
      (by intro a b
          simp only [leR, Bool.or_eq_true, @decide_eq_true_eq _ (Classical.propDecidable _)]
          exact le_total b a)
      zs
    exact hp.imp fun h ↦ by
      simpa only [leR, @decide_eq_true_eq _ (Classical.propDecidable _)] using h
  have hdom' : ∀ t : ℝ,
      (ys'.filter (fun y ↦ @decide (t ≤ y) (Classical.propDecidable _))).length ≤
      (zs'.filter (fun z ↦ @decide (t ≤ z) (Classical.propDecidable _))).length := by
    intro t
    rw [(hyp.filter _).length_eq, (hzp.filter _).length_eq]
    exact hdom t
  rw [← (hyp.map W.weight).sum_eq, ← (hzp.map W.weight).sum_eq]
  exact sorted_dominance_sum_le_aux W ys' zs' hy_pw hz_pw hdom'

private theorem ffdqInsert_getElem_eq_or_append {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    [LinearOrder R] [DecidableLE R] (S : R) (size : ι → R) (a : ι) (bs : List (List ι))
    (idx : ℕ) (hidx : idx < bs.length) :
    (ffdqInsert S size a bs)[idx]'(lt_of_lt_of_le hidx (length_ffdqInsert_le S size a bs)) =
      bs[idx]'hidx ∨
    (ffdqInsert S size a bs)[idx]'(lt_of_lt_of_le hidx (length_ffdqInsert_le S size a bs)) =
      bs[idx]'hidx ++ [a] := by
  induction bs generalizing idx with
  | nil => simp at hidx
  | cons b bs ih =>
    by_cases hcond : (b.map size).sum + size a ≤ S ∧ a ∉ b
    · have hins : ffdqInsert S size a (b :: bs) = (b ++ [a]) :: bs :=
        ffdqInsert_cons_of_fits hcond
      cases idx with
      | zero => right; simp [hins]
      | succ idx' => left; simp [hins]
    · have hins : ffdqInsert S size a (b :: bs) = b :: ffdqInsert S size a bs :=
        ffdqInsert_cons_of_not_fits hcond
      cases idx with
      | zero => left; simp [hins]
      | succ idx' => simpa [hins] using ih idx' (Nat.lt_of_succ_lt_succ hidx)

private theorem list_head_of_eq_cons {α : Type*} {l : List α} {a : α} {t : List α}
    (hne : l ≠ []) (h : l = a :: t) : l.head hne = a := by
  subst h; rfl

/-- In $D'_1$, the large items ($> S / 2$) open the first $L$ bins of $\mathsf{FFDq}(D'_1)$ in
non-increasing size order, and all remaining bins are non-$L$-bins. -/
private theorem lBins_prefix_of_q1 (inst : QBPInstance) (hD : 0 < inst.numItems) :
    let stream := subinstanceStream inst 1 hD (le_refl 1)
    let ffd := ffdqPackSub inst 1 hD (le_refl 1)
    let L := (stream.filter (fun i ↦ @decide (inst.cap / 2 < inst.size i)
      (Classical.propDecidable _))).length
    ∃ hL : L ≤ ffd.length,
      lBins inst.cap inst.size ffd = ffd.take L ∧
      (∀ r (hr : r < L), ∃ hne : ffd[r]'(lt_of_lt_of_le hr hL) ≠ [],
        let headItem := (ffd[r]'(lt_of_lt_of_le hr hL)).head hne
        inst.cap / 2 < inst.size headItem ∧
        (∀ z ∈ (ffd[r]'(lt_of_lt_of_le hr hL)).tail, inst.size z ≤ inst.cap / 2)) ∧
      (∀ r₁ r₂ (h₁ : r₁ < L) (h₂ : r₂ < L), r₁ ≤ r₂ →
        ∀ (hne₁ : ffd[r₁]'(lt_of_lt_of_le h₁ hL) ≠ [])
          (hne₂ : ffd[r₂]'(lt_of_lt_of_le h₂ hL) ≠ []),
          inst.size ((ffd[r₂]'(lt_of_lt_of_le h₂ hL)).head hne₂) ≤
            inst.size ((ffd[r₁]'(lt_of_lt_of_le h₁ hL)).head hne₁)) := by
  let stream := subinstanceStream inst 1 hD (le_refl 1)
  let ffd := ffdqPackSub inst 1 hD (le_refl 1)
  let isLarge : Fin inst.numItems → Bool :=
    fun i ↦ @decide (inst.cap / 2 < inst.size i) (Classical.propDecidable _)
  let large := stream.filter isLarge
  let small := stream.filter (fun i ↦ !isLarge i)
  have hs_pw := subinstanceStream_one_sorted inst hD
  have hsplit : stream = large ++ small := by
    have haux : ∀ l : List (Fin inst.numItems),
        l.Pairwise (fun i j ↦ inst.size j ≤ inst.size i) →
        l = l.filter isLarge ++ l.filter (fun i ↦ !isLarge i) := by
      intro l hpw
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.pairwise_cons] at hpw
        by_cases ha : inst.cap / 2 < inst.size a
        · have hta : isLarge a = true := decide_eq_true ha
          simp only [List.filter_cons, hta, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.cons_append]
          congr 1
          exact ih hpw.2
        · have hta : isLarge a = false := decide_eq_false ha
          have ht_none : t.filter isLarge = [] := by
            rw [List.filter_eq_nil_iff]
            intro b hb
            have hle := hpw.1 b hb
            simp [isLarge, show ¬ inst.cap / 2 < inst.size b by linarith]
          have ht_all : t.filter (fun i ↦ !isLarge i) = t := by
            rw [List.filter_eq_self]
            intro b hb
            have hle := hpw.1 b hb
            simp [isLarge, show ¬ inst.cap / 2 < inst.size b by linarith]
          simp [hta, ht_none, ht_all]
    exact haux stream hs_pw
  have hpack_large :
      @ffdqPackStream (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
        inst.cap inst.size large = large.map fun i ↦ [i] := by
    have hlarge_gt : ∀ i ∈ large, inst.cap / 2 < inst.size i := fun i hi ↦
      of_decide_eq_true (List.mem_filter.mp hi).2
    have haux : ∀ (acc : List (List (Fin inst.numItems))) (l : List (Fin inst.numItems)),
        (∀ b ∈ acc, ∃ j ∈ b, inst.cap / 2 < inst.size j) →
        (∀ i ∈ l, inst.cap / 2 < inst.size i) →
        @ffdqPackFrom (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
          inst.cap inst.size acc l = acc ++ l.map fun i ↦ [i] := by
      intro acc l
      induction l generalizing acc with
      | nil => intro _ _; simp
      | cons a t ih =>
        intro hacc hl
        have ha := hl a List.mem_cons_self
        have hblk : ∀ b ∈ acc, inst.cap < (b.map inst.size).sum + inst.size a ∨ a ∈ b := by
          intro b hb
          left
          obtain ⟨j, hj, hgt⟩ := hacc b hb
          have hj_le : inst.size j ≤ (b.map inst.size).sum := by
            simpa using sum_sublist_le inst.size_pos (List.singleton_sublist.mpr hj)
          linarith
        have hins := @ffdqInsert_of_opens (Fin inst.numItems) ℝ _ _ _
          (Classical.decRel (· ≤ ·)) inst.cap inst.size a acc hblk
        simp only [ffdqPackFrom_cons, hins, List.map_cons]
        rw [ih (acc ++ [[a]]) (fun b hb ↦ by
          rcases List.mem_append.mp hb with hb | hb
          · exact hacc b hb
          · rw [List.mem_singleton.mp hb]; exact ⟨a, List.mem_cons_self, ha⟩)
          (fun i hi ↦ hl i (List.mem_cons_of_mem _ hi))]
        simp [List.append_assoc]
    simpa [ffdqPackStream_eq] using haux [] large (by simp) hlarge_gt
  have hffd_eq : ffd = @ffdqPackFrom (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
      inst.cap inst.size (large.map fun i ↦ [i]) small := by
    dsimp only [ffd]
    rw [ffdqPackSub_eq_realStream, ffdqPackRealStream_eq_stream]
    change @ffdqPackStream (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
      inst.cap inst.size stream = _
    rw [hsplit, ffdqPackStream_eq, ffdqPackFrom_append]
    rw [ffdqPackStream_eq] at hpack_large
    rw [hpack_large]
  have hL_le : large.length ≤ ffd.length := by
    rw [hffd_eq]
    simpa using @length_le_ffdqPackFrom (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
      inst.cap inst.size (large.map fun i ↦ [i]) small
  have hsmall_le : ∀ i ∈ small, inst.size i ≤ inst.cap / 2 := fun i hi ↦ by
    have h := (List.mem_filter.mp hi).2
    simp only [isLarge, Bool.not_eq_true',
      @decide_eq_false_iff_not _ (Classical.propDecidable _)] at h
    exact not_lt.mp h
  have hbins_spec :
      ∀ (acc : List (List (Fin inst.numItems))) (t : List (Fin inst.numItems)),
        (∀ i ∈ t, inst.size i ≤ inst.cap / 2) →
        ∀ j (hj : j < (@ffdqPackFrom (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
          inst.cap inst.size acc t).length),
          (∃ hj0 : j < acc.length, ∃ ext, (∀ x ∈ ext, inst.size x ≤ inst.cap / 2) ∧
            (@ffdqPackFrom (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
              inst.cap inst.size acc t)[j]'hj = acc[j]'hj0 ++ ext) ∨
          (acc.length ≤ j ∧
            ∀ x ∈ (@ffdqPackFrom (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
              inst.cap inst.size acc t)[j]'hj, inst.size x ≤ inst.cap / 2) := by
    intro acc t
    induction t generalizing acc with
    | nil =>
      intro _ j hj
      simp only [ffdqPackFrom_nil] at hj ⊢
      exact Or.inl ⟨hj, [], by simp, by simp⟩
    | cons a t ih =>
      intro ht j hj
      simp only [ffdqPackFrom_cons] at hj ⊢
      have ha : inst.size a ≤ inst.cap / 2 := ht a List.mem_cons_self
      let acc' := @ffdqInsert (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
        inst.cap inst.size a acc
      rcases ih acc' (fun x hx ↦ ht x (List.mem_cons_of_mem _ hx)) j hj with
        ⟨hj1, ext, hext, hget⟩ | ⟨hj_ge, hall⟩
      · by_cases hj0 : j < acc.length
        · left
          rcases @ffdqInsert_getElem_eq_or_append (Fin inst.numItems) ℝ _ _ _
              (Classical.decRel (· ≤ ·)) inst.cap inst.size a acc j hj0 with heq | heq
          · refine ⟨hj0, ext, hext, ?_⟩
            rw [hget]; exact congrArg (· ++ ext) heq
          · refine ⟨hj0, a :: ext, fun x hx ↦ ?_, ?_⟩
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact ha
              · exact hext x hx'
            · rw [hget, show acc'[j]'hj1 = acc[j]'hj0 ++ [a] from heq, List.append_assoc]
              rfl
        · right
          have hlen_le := @length_ffdqInsert_le_succ (Fin inst.numItems) ℝ _ _ _
            (Classical.decRel (· ≤ ·)) inst.cap inst.size a acc
          have hlen_succ : acc'.length = acc.length + 1 := by
            dsimp only [acc'] at hj1 ⊢; omega
          have hblk := (@ffdqInsert_length_eq_succ_iff (Fin inst.numItems) ℝ _ _ _
            (Classical.decRel (· ≤ ·)) inst.cap inst.size a acc).mp hlen_succ
          have heq := @ffdqInsert_of_opens (Fin inst.numItems) ℝ _ _ _
            (Classical.decRel (· ≤ ·)) inst.cap inst.size a acc hblk
          have hj_eq : j = acc.length := by omega
          have hacc'j : acc'[j]'hj1 = [a] := by simp [acc', heq, hj_eq]
          refine ⟨by omega, fun x hx ↦ ?_⟩
          rw [hget, hacc'j] at hx
          rcases List.mem_append.mp hx with h1 | h2
          · rw [List.mem_singleton.mp h1]; exact ha
          · exact hext x h2
      · right
        have hle := @length_ffdqInsert_le (Fin inst.numItems) ℝ _ _ _
          (Classical.decRel (· ≤ ·)) inst.cap inst.size a acc
        exact ⟨le_trans hle hj_ge, hall⟩
  have hhead_large : ∀ r (hr : r < large.length),
      ∃ ext, (∀ x ∈ ext, inst.size x ≤ inst.cap / 2) ∧
        ffd[r]'(lt_of_lt_of_le hr hL_le) = large[r]'hr :: ext := by
    intro r hr
    have hr_from : r < (@ffdqPackFrom (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
        inst.cap inst.size (large.map fun i ↦ [i]) small).length := by
      rw [← hffd_eq]; exact lt_of_lt_of_le hr hL_le
    rcases hbins_spec (large.map fun i ↦ [i]) small hsmall_le r hr_from with
      ⟨hr0, ext, hext, hget⟩ | ⟨hge, _⟩
    · refine ⟨ext, hext, ?_⟩
      have h1 : ffd[r]'(lt_of_lt_of_le hr hL_le) =
          (@ffdqPackFrom (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
            inst.cap inst.size (large.map fun i ↦ [i]) small)[r]'hr_from := by
        simp [hffd_eq]
      rw [h1, hget]
      simp
    · simp at hge; omega
  have hnonL_after : ∀ r (hr : r < ffd.length), large.length ≤ r →
      ¬ IsLBin inst.cap inst.size (ffd[r]'hr) := by
    intro r hr hge hL
    have hr_from : r < (@ffdqPackFrom (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
        inst.cap inst.size (large.map fun i ↦ [i]) small).length := by
      rwa [← hffd_eq]
    rcases hbins_spec (large.map fun i ↦ [i]) small hsmall_le r hr_from with
      ⟨hr0, _⟩ | ⟨_, hall⟩
    · simp at hr0; omega
    · rw [isLBin_iff] at hL
      obtain ⟨x, hx, hgt⟩ := hL
      have h1 : ffd[r]'hr = (@ffdqPackFrom (Fin inst.numItems) ℝ _ _ _ (Classical.decRel (· ≤ ·))
          inst.cap inst.size (large.map fun i ↦ [i]) small)[r]'hr_from := by simp [hffd_eq]
      rw [h1] at hx
      have hle := hall x hx
      linarith
  have hlBins_eq : lBins inst.cap inst.size ffd = ffd.take large.length := by
    have hsplit_ffd : ffd = ffd.take large.length ++ ffd.drop large.length :=
      (List.take_append_drop large.length ffd).symm
    have hpart_lBins : ∀ (l₁ l₂ : List (List (Fin inst.numItems))),
        (∀ b ∈ l₁, IsLBin inst.cap inst.size b) →
        (∀ b ∈ l₂, ¬ IsLBin inst.cap inst.size b) →
        lBins inst.cap inst.size (l₁ ++ l₂) = l₁ := by
      intro l₁ l₂ h1 h2
      induction l₁ with
      | nil =>
        induction l₂ with
        | nil => simp
        | cons b bs ih =>
          rw [List.nil_append, lBins_cons_of_not_isLBin (h2 b List.mem_cons_self)]
          exact ih fun c hc ↦ h2 c (List.mem_cons_of_mem _ hc)
      | cons b bs ih =>
        rw [List.cons_append, lBins_cons_of_isLBin (h1 b List.mem_cons_self)]
        congr 1
        exact ih fun c hc ↦ h1 c (List.mem_cons_of_mem _ hc)
    conv_lhs => rw [hsplit_ffd]
    apply hpart_lBins
    · intro b hb
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hb
      rw [List.length_take, min_eq_left hL_le] at hr
      rw [List.getElem_take]
      obtain ⟨ext, _, heq⟩ := hhead_large r hr
      rw [heq, isLBin_iff]
      refine ⟨large[r]'hr, List.mem_cons_self, ?_⟩
      exact of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hr)).2
    · intro b hb
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hb
      rw [List.length_drop] at hr
      rw [List.getElem_drop]
      exact hnonL_after (large.length + r) (by omega) (by omega)
  refine ⟨hL_le, hlBins_eq, ?_, ?_⟩
  · intro r hr
    obtain ⟨ext, hext, heq⟩ := hhead_large r hr
    have hne : ffd[r]'(lt_of_lt_of_le hr hL_le) ≠ [] := by rw [heq]; exact List.cons_ne_nil _ _
    refine ⟨hne, ?_, ?_⟩
    · rw [list_head_of_eq_cons hne heq]
      exact of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hr)).2
    · change ∀ z ∈ (ffd[r]'(lt_of_lt_of_le hr hL_le)).tail, inst.size z ≤ inst.cap / 2
      rw [heq, List.tail_cons]
      exact hext
  · intro r₁ r₂ h₁ h₂ hle hne₁ hne₂
    obtain ⟨_, _, heq₁⟩ := hhead_large r₁ h₁
    obtain ⟨_, _, heq₂⟩ := hhead_large r₂ h₂
    change inst.size ((ffd[r₂]'(lt_of_lt_of_le h₂ hL_le)).head hne₂) ≤
      inst.size ((ffd[r₁]'(lt_of_lt_of_le h₁ hL_le)).head hne₁)
    rw [list_head_of_eq_cons hne₁ heq₁, list_head_of_eq_cons hne₂ heq₂]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_refl _
    · have hpw_large : large.Pairwise (fun i j ↦ inst.size j ≤ inst.size i) :=
        hs_pw.filter isLarge
      exact (List.pairwise_iff_getElem.mp hpw_large) r₁ r₂ h₁ h₂ hlt

/-- **Lemma 3.1.1 at $q = 1$ (Baker 1985, Lemma 1)** (`main.tex:363-366`):
when $q = 1$ and $x > S / 6$ (in particular $x > \frac{2}{11} S$), for EVERY valid packing `opt`
of $D'_1$ and EVERY weighting function `W`, the total weight of 2nd items in $L$-bins of `opt` is
at most the total weight of 2nd and 3rd items in $L$-bins of $\mathsf{FFDq}(D'_1)$ (with zero
exceptions). -/
theorem lemma_3_1_1_q_eq_one (inst : QBPInstance) (hD : 0 < inst.numItems)
    (hx : inst.cap / 6 < lastBinFirstSize inst 1 hD (le_refl 1))
    (opt : List (List (Fin inst.numItems)))
    (hopt : IsQBPPacking inst.cap inst.size (subinstanceStream inst 1 hD (le_refl 1)) opt)
    (W : WeightingFunction) :
    totalIthWeight W inst.size (lBins inst.cap inst.size opt) 2 ≤
      totalIthWeight W inst.size (lBins inst.cap inst.size (ffdqPackSub inst 1 hD (le_refl 1))) 2 +
      totalIthWeight W inst.size (lBins inst.cap inst.size
        (ffdqPackSub inst 1 hD (le_refl 1))) 3 := by
  let stream := subinstanceStream inst 1 hD (le_refl 1)
  let ffd := ffdqPackSub inst 1 hD (le_refl 1)
  let L := (stream.filter (fun i ↦ @decide (inst.cap / 2 < inst.size i)
    (Classical.propDecidable _))).length
  obtain ⟨hL_le0, hlBins_ffd0, hffd_L_spec0, hffd_L_mono0⟩ := lBins_prefix_of_q1 inst hD
  have hL_le : L ≤ ffd.length := hL_le0
  have hlBins_ffd : lBins inst.cap inst.size ffd = ffd.take L := hlBins_ffd0
  have hffd_L_spec : ∀ r (hr : r < L), ∃ hne : ffd[r]'(lt_of_lt_of_le hr hL_le) ≠ [],
      inst.cap / 2 < inst.size ((ffd[r]'(lt_of_lt_of_le hr hL_le)).head hne) ∧
      (∀ z ∈ (ffd[r]'(lt_of_lt_of_le hr hL_le)).tail, inst.size z ≤ inst.cap / 2) := hffd_L_spec0
  have hffd_L_mono : ∀ r₁ r₂ (h₁ : r₁ < L) (h₂ : r₂ < L), r₁ ≤ r₂ →
      ∀ (hne₁ : ffd[r₁]'(lt_of_lt_of_le h₁ hL_le) ≠ [])
        (hne₂ : ffd[r₂]'(lt_of_lt_of_le h₂ hL_le) ≠ []),
        inst.size ((ffd[r₂]'(lt_of_lt_of_le h₂ hL_le)).head hne₂) ≤
          inst.size ((ffd[r₁]'(lt_of_lt_of_le h₁ hL_le)).head hne₁) := hffd_L_mono0
  have hffd_valid : IsQBPPacking inst.cap inst.size stream ffd := by
    dsimp only [ffd, stream]
    rw [ffdqPackSub_eq_realStream]
    exact isQBPPacking_ffdqPackRealStream fun i _ ↦ inst.size_le i
  have hffd_nd : ffd.flatten.Nodup :=
    hffd_valid.perm.nodup_iff.mpr (subinstanceStream_one_nodup inst hD)
  have hopt_nd : opt.flatten.Nodup :=
    hopt.perm.nodup_iff.mpr (subinstanceStream_one_nodup inst hD)
  have htail_len : ∀ r (hr : r < L), (ffd[r]'(lt_of_lt_of_le hr hL_le)).tail.length ≤ 2 := by
    intro r hr
    obtain ⟨hne, hhead_gt, _⟩ := hffd_L_spec r hr
    obtain ⟨a, rest, hb⟩ := List.exists_cons_of_ne_nil hne
    rw [hb, List.tail_cons]
    by_contra hgt
    match rest with
    | [] => simp at hgt
    | [_] => simp at hgt
    | [_, _] => simp at hgt
    | i₁ :: i₂ :: i₃ :: more =>
      have hbin_mem : a :: i₁ :: i₂ :: i₃ :: more ∈ ffd := hb ▸ List.getElem_mem _
      have hmem_s : ∀ i ∈ a :: i₁ :: i₂ :: i₃ :: more, i ∈ stream := fun i hi ↦
        hffd_valid.perm.subset (List.mem_flatten.mpr ⟨_, hbin_mem, hi⟩)
      have ha_gt : inst.cap / 2 < inst.size a := by
        rwa [list_head_of_eq_cons hne hb] at hhead_gt
      have h1 := size_ge_x_of_mem_subOne inst hD (hmem_s i₁ (by simp))
      have h2 := size_ge_x_of_mem_subOne inst hD (hmem_s i₂ (by simp))
      have h3 := size_ge_x_of_mem_subOne inst hD (hmem_s i₃ (by simp))
      have hcap := hffd_valid.sum_le _ hbin_mem
      have hrem := sum_nonneg_of_pos inst.size_pos more
      simp only [List.map_cons, List.sum_cons] at hcap
      linarith
  have hffd_sorted : ∀ b ∈ ffd, sortedBinSizes inst.size b = b.map inst.size := by
    intro b hb
    have hpw := bin_pairwise_of_ffdqPackRealStream (subinstanceStream_one_sorted inst hD) b
      (by simpa [ffd, ffdqPackSub_eq_realStream] using hb)
    have hpw_map : (b.map inst.size).Pairwise (fun x y ↦ y ≤ x) := List.pairwise_map.mpr hpw
    exact (sortedBinSizes_perm inst.size b).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) (sortedBinSizes_pairwise inst.size b) hpw_map
  let zsItems : List (Fin inst.numItems) := ((ffd.take L).map List.tail).flatten
  have hrhs_eq :
      totalIthWeight W inst.size (lBins inst.cap inst.size ffd) 2 +
        totalIthWeight W inst.size (lBins inst.cap inst.size ffd) 3 =
      ((zsItems.map inst.size).map W.weight).sum := by
    rw [hlBins_ffd]
    have haux : ∀ (bs : List (List (Fin inst.numItems))),
        (∀ b ∈ bs, sortedBinSizes inst.size b = b.map inst.size) →
        (∀ b ∈ bs, b.tail.length ≤ 2) →
        totalIthWeight W inst.size bs 2 + totalIthWeight W inst.size bs 3 =
          (((bs.map List.tail).flatten.map inst.size).map W.weight).sum := by
      intro bs hbs_sort hbs_len
      induction bs with
      | nil => simp
      | cons b bs ih =>
        simp only [totalIthWeight_cons, List.map_cons, List.flatten_cons, List.map_append,
          List.sum_append]
        have hb_sort := hbs_sort b List.mem_cons_self
        have hb_len := hbs_len b List.mem_cons_self
        have htail_ih := ih (fun c hc ↦ hbs_sort c (List.mem_cons_of_mem _ hc))
          (fun c hc ↦ hbs_len c (List.mem_cons_of_mem _ hc))
        have hbin_eq : ithItemWeight W inst.size b 2 + ithItemWeight W inst.size b 3 =
            ((b.tail.map inst.size).map W.weight).sum := by
          rw [ithItemWeight_succ_eq, ithItemWeight_succ_eq, hb_sort]
          cases b with
          | nil => simp
          | cons a rest =>
            simp only [List.tail_cons] at hb_len ⊢
            match rest with
            | [] => simp
            | [i₁] => simp
            | [i₁, i₂] => simp
            | _ :: _ :: _ :: _ => simp at hb_len
        linarith
    exact haux (ffd.take L)
      (fun b hb ↦ hffd_sorted b (List.mem_of_mem_take hb))
      (fun b hb ↦ by
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hb
        rw [List.length_take, min_eq_left hL_le] at hr
        rw [List.getElem_take]
        exact htail_len r hr)
  let optL := lBins inst.cap inst.size opt
  have hopt_bin_second : ∀ b ∈ optL,
      ithItemWeight W inst.size b 2 = 0 ∨
      ∃ (iL y : Fin inst.numItems), iL ∈ b ∧ y ∈ b ∧ iL ≠ y ∧
        inst.cap / 2 < inst.size iL ∧
        inst.size iL + inst.size y ≤ inst.cap ∧
        ithItemWeight W inst.size b 2 = W.weight (inst.size y) := by
    intro b hb
    obtain ⟨hb_opt, hL⟩ := mem_lBins_iff.mp hb
    rw [ithItemWeight_succ_eq]
    obtain ⟨z₁, rest, hsort, hz₁⟩ := lBin_sortedBinSizes_head_gt_half hL
    rw [hsort]
    cases rest with
    | nil => left; rfl
    | cons z₂ rest₂ =>
      right
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hperm : b.map inst.size ~ z₁ :: z₂ :: rest₂ := by
        rw [← hsort]; exact (sortedBinSizes_perm inst.size b).symm
      have hmem₁ : z₁ ∈ b.map inst.size := hperm.mem_iff.mpr List.mem_cons_self
      obtain ⟨iL, hiL, hszL⟩ := List.mem_map.mp hmem₁
      have hperm_erase : (b.erase iL).map inst.size ~ z₂ :: rest₂ := by
        have hb_perm : b ~ iL :: b.erase iL := List.perm_cons_erase hiL
        have hm := (hb_perm.symm.map inst.size).trans hperm
        rw [List.map_cons, hszL] at hm
        exact List.Perm.cons_inv hm
      have hmem₂ : z₂ ∈ (b.erase iL).map inst.size := hperm_erase.mem_iff.mpr List.mem_cons_self
      obtain ⟨y, hy_er, hszy⟩ := List.mem_map.mp hmem₂
      have hy : y ∈ b := List.mem_of_mem_erase hy_er
      have hne : iL ≠ y := by
        intro heq
        subst heq
        exact (List.Nodup.mem_erase_iff (hopt.nodup b hb_opt)).mp hy_er |>.1 rfl
      have hsub_sum : inst.size iL + inst.size y ≤ (b.map inst.size).sum := by
        have hp : b ~ iL :: y :: (b.erase iL).erase y :=
          (List.perm_cons_erase hiL).trans ((List.perm_cons_erase hy_er).cons iL)
        have hsum_eq := (hp.map inst.size).sum_eq
        rw [hsum_eq]
        simp only [List.map_cons, List.sum_cons]
        linarith [sum_nonneg_of_pos inst.size_pos ((b.erase iL).erase y)]
      refine ⟨iL, y, hiL, hy, hne, hszL ▸ hz₁, le_trans hsub_sum (hopt.sum_le b hb_opt), ?_⟩
      rw [hszy]
  have hex_pairs : ∃ pairs : List (Fin inst.numItems × Fin inst.numItems),
      (pairs.map Prod.fst).Nodup ∧
      (pairs.map Prod.snd).Nodup ∧
      (∀ p ∈ pairs, p.1 ∈ stream ∧ p.2 ∈ stream ∧
        inst.cap / 2 < inst.size p.1 ∧ inst.size p.2 ≤ inst.cap / 2 ∧
        inst.size p.1 + inst.size p.2 ≤ inst.cap) ∧
      totalIthWeight W inst.size optL 2 =
        ((pairs.map (fun p ↦ inst.size p.2)).map W.weight).sum := by
    have hoptL_nd : optL.flatten.Nodup := by
      have hsub : optL <+ opt := by
        have : ∀ bs : List (List (Fin inst.numItems)), lBins inst.cap inst.size bs <+ bs := by
          intro bs
          induction bs with
          | nil => simp
          | cons b bs ih =>
            by_cases hL : IsLBin inst.cap inst.size b
            · rw [lBins_cons_of_isLBin hL]; exact ih.cons_cons b
            · rw [lBins_cons_of_not_isLBin hL]; exact ih.cons b
        exact this opt
      have hflat_sub : ∀ {l₁ l₂ : List (List (Fin inst.numItems))},
          l₁ <+ l₂ → l₁.flatten <+ l₂.flatten := by
        intro l₁ l₂ h
        induction h with
        | slnil => simp
        | cons _ _ ih =>
          simp only [List.flatten_cons]
          exact ih.trans (List.sublist_append_right _ _)
        | cons_cons a _ ih =>
          simp only [List.flatten_cons]
          exact List.Sublist.append (List.Sublist.refl a) ih
      exact hopt_nd.sublist (hflat_sub hsub)
    have hoptL_sub : ∀ b ∈ optL, b ∈ opt ∧ IsLBin inst.cap inst.size b :=
      fun b hb ↦ mem_lBins_iff.mp hb
    have haux : ∀ (bs : List (List (Fin inst.numItems))),
        bs.flatten.Nodup →
        (∀ b ∈ bs, b ∈ optL) →
        ∃ pairs : List (Fin inst.numItems × Fin inst.numItems),
          (∀ p ∈ pairs, p.1 ∈ bs.flatten ∧ p.2 ∈ bs.flatten) ∧
          (pairs.map Prod.fst).Nodup ∧
          (pairs.map Prod.snd).Nodup ∧
          (∀ p ∈ pairs, p.1 ∈ stream ∧ p.2 ∈ stream ∧
            inst.cap / 2 < inst.size p.1 ∧ inst.size p.2 ≤ inst.cap / 2 ∧
            inst.size p.1 + inst.size p.2 ≤ inst.cap) ∧
          totalIthWeight W inst.size bs 2 =
            ((pairs.map (fun p ↦ inst.size p.2)).map W.weight).sum := by
      intro bs
      induction bs with
      | nil =>
        intro _ _
        exact ⟨[], by simp, by simp, by simp, by simp, by simp⟩
      | cons b bs ih =>
        intro hnd hbs
        rw [List.flatten_cons, List.nodup_append] at hnd
        obtain ⟨pairs, hmem_p, hnd1, hnd2, hspec_p, hsum_p⟩ :=
          ih hnd.2.1 (fun c hc ↦ hbs c (List.mem_cons_of_mem _ hc))
        rcases hopt_bin_second b (hbs b List.mem_cons_self) with
          h0 | ⟨iL, y, hiL, hy, _, hLgt, hsum, hw2⟩
        · refine ⟨pairs, fun p hp ↦ ?_, hnd1, hnd2, hspec_p, ?_⟩
          · exact ⟨List.mem_append_right _ (hmem_p p hp).1,
              List.mem_append_right _ (hmem_p p hp).2⟩
          · simp [totalIthWeight_cons, h0, hsum_p]
        · have hb_opt := (hoptL_sub b (hbs b List.mem_cons_self)).1
          have hiL_s : iL ∈ stream := hopt.perm.subset (List.mem_flatten.mpr ⟨b, hb_opt, hiL⟩)
          have hy_s : y ∈ stream := hopt.perm.subset (List.mem_flatten.mpr ⟨b, hb_opt, hy⟩)
          refine ⟨(iL, y) :: pairs, fun p hp ↦ ?_, ?_, ?_, fun p hp ↦ ?_, ?_⟩
          · rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨List.mem_append_left _ hiL, List.mem_append_left _ hy⟩
            · exact ⟨List.mem_append_right _ (hmem_p p hp').1,
                List.mem_append_right _ (hmem_p p hp').2⟩
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hmem ↦ ?_, hnd1⟩
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
            exact hnd.2.2 p.1 hiL p.1 (hmem_p p hp).1 rfl
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hmem ↦ ?_, hnd2⟩
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
            exact hnd.2.2 p.2 hy p.2 (hmem_p p hp).2 rfl
          · rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨hiL_s, hy_s, hLgt, by linarith, hsum⟩
            · exact hspec_p p hp'
          · simp [totalIthWeight_cons, hw2, hsum_p]
    obtain ⟨pairs, _, h1, h2, h3, h4⟩ := haux optL hoptL_nd fun _ h ↦ h
    exact ⟨pairs, h1, h2, h3, h4⟩
  obtain ⟨pairs, hp_nd1, hp_nd2, hp_spec, hopt_eq⟩ := hex_pairs
  rw [hopt_eq, hrhs_eq]
  apply sorted_dominance_sum_le W (pairs.map (fun p ↦ inst.size p.2)) (zsItems.map inst.size)
  intro t
  let m : ℕ → ℕ := fun r ↦
    if hr : r < L then
      ((ffd[r]'(lt_of_lt_of_le hr hL_le)).tail.filter
        (fun z ↦ @decide (t ≤ inst.size z) (Classical.propDecidable _))).length
    else 0
  have hC_eq :
      ((zsItems.map inst.size).filter
        (fun z ↦ @decide (t ≤ z) (Classical.propDecidable _))).length =
      ((List.range L).map m).sum := by
    have hfilt_map : ∀ (l : List (Fin inst.numItems)),
        ((l.map inst.size).filter
          (fun z ↦ @decide (t ≤ z) (Classical.propDecidable _))).length =
        (l.filter (fun i ↦ @decide (t ≤ inst.size i) (Classical.propDecidable _))).length := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        by_cases h : t ≤ inst.size a <;> simp [h, ih]
    rw [hfilt_map]
    have hflat_len : ∀ (ls : List (List (Fin inst.numItems))),
        (ls.flatten.filter
          (fun i ↦ @decide (t ≤ inst.size i) (Classical.propDecidable _))).length =
        (ls.map (fun l ↦ (l.filter (fun i ↦ @decide (t ≤ inst.size i)
          (Classical.propDecidable _))).length)).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons l ls ih =>
        rw [List.flatten_cons, List.filter_append, List.length_append, ih, List.map_cons,
          List.sum_cons]
    dsimp only [zsItems]
    rw [hflat_len, List.map_map]
    have hrange : (ffd.take L).map ((fun l : List (Fin inst.numItems) ↦
        (l.filter (fun i ↦ @decide (t ≤ inst.size i) (Classical.propDecidable _))).length) ∘
        List.tail) = (List.range L).map m := by
      apply List.ext_getElem
      · simp [min_eq_left hL_le]
      · intro r h1 h2
        rw [List.length_map, List.length_range] at h2
        simp [m, h2]
    exact congrArg List.sum hrange
  have hpartner : ∀ p ∈ pairs, ∃ r : ℕ, ∃ hr : r < L,
      ∃ hne : ffd[r]'(lt_of_lt_of_le hr hL_le) ≠ [],
        (ffd[r]'(lt_of_lt_of_le hr hL_le)).head hne = p.1 := by
    intro p hp
    have hp1_s : p.1 ∈ stream := (hp_spec p hp).1
    have hp1_gt : inst.cap / 2 < inst.size p.1 := (hp_spec p hp).2.2.1
    have hp1_in : p.1 ∈ ffd.flatten := hffd_valid.perm.symm.subset hp1_s
    obtain ⟨b, hb, hp1_b⟩ := List.mem_flatten.mp hp1_in
    have hb_L : b ∈ lBins inst.cap inst.size ffd :=
      mem_lBins_iff.mpr ⟨hb, isLBin_iff.mpr ⟨p.1, hp1_b, hp1_gt⟩⟩
    rw [hlBins_ffd] at hb_L
    obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hb_L
    rw [List.length_take, min_eq_left hL_le] at hr
    rw [List.getElem_take] at hget
    obtain ⟨hne, _, htail_le⟩ := hffd_L_spec r hr
    refine ⟨r, hr, hne, ?_⟩
    rw [← hget] at hp1_b
    obtain ⟨h, tail, hb_eq⟩ := List.exists_cons_of_ne_nil hne
    rw [list_head_of_eq_cons hne hb_eq]
    rw [hb_eq] at hp1_b
    rcases List.mem_cons.mp hp1_b with rfl | hmem_t
    · rfl
    · exfalso
      have hle := htail_le p.1 (by rw [hb_eq, List.tail_cons]; exact hmem_t)
      linarith
  let pairs_t := pairs.filter (fun p ↦ @decide (t ≤ inst.size p.2) (Classical.propDecidable _))
  have hA_eq :
      ((pairs.map (fun p ↦ inst.size p.2)).filter
        (fun y ↦ @decide (t ≤ y) (Classical.propDecidable _))).length = pairs_t.length := by
    dsimp only [pairs_t]
    clear hC_eq hpartner hp_nd1 hp_nd2 hp_spec hopt_eq
    induction pairs with
    | nil => simp
    | cons p ps ih =>
      by_cases h : t ≤ inst.size p.2 <;> simp [h, ih]
  rw [hA_eq, hC_eq]
  let zeros := (List.range L).filter (fun r ↦ decide (m r = 0))
  by_cases hzero_nil : zeros = []
  · have hm_ge1 : ∀ r ∈ List.range L, 1 ≤ m r := by
      intro r hr
      by_contra hlt
      have hm0 : m r = 0 := by omega
      have hmem : r ∈ zeros := List.mem_filter.mpr ⟨hr, decide_eq_true hm0⟩
      rw [hzero_nil] at hmem
      simp at hmem
    have hsum_ge_L : L ≤ ((List.range L).map m).sum := by
      have haux : ∀ l : List ℕ, (∀ r ∈ l, 1 ≤ m r) → l.length ≤ (l.map m).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have ha := hl a List.mem_cons_self
          have ht := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
          omega
      simpa using haux (List.range L) hm_ge1
    have hpairs_le_L : pairs_t.length ≤ L := by
      have hsub : pairs_t.length ≤ pairs.length := List.length_filter_le _ _
      have hheads_sub : (pairs.map Prod.fst) ⊆ (ffd.take L).map (fun b ↦
          if h : b ≠ [] then b.head h else ⟨0, hD⟩) := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        obtain ⟨r, hr, hne, hhead⟩ := hpartner p hp
        refine List.mem_map.mpr ⟨ffd[r]'(lt_of_lt_of_le hr hL_le), ?_, ?_⟩
        · exact List.mem_iff_getElem.mpr ⟨r, by rw [List.length_take, min_eq_left hL_le]; exact hr,
            by rw [List.getElem_take]⟩
        · simp [hne, hhead]
      have hle := List.Nodup.length_le_of_subset hp_nd1 hheads_sub
      rw [List.length_map, List.length_map, List.length_take, min_eq_left hL_le] at hle
      omega
    omega
  · let k0 := zeros.getLast hzero_nil
    have hk0_mem : k0 ∈ zeros := List.getLast_mem hzero_nil
    have hk0_lt : k0 < L := List.mem_range.mp (List.mem_filter.mp hk0_mem).1
    have hk0_m0 : m k0 = 0 := of_decide_eq_true (List.mem_filter.mp hk0_mem).2
    have hk0_le_ffd : k0 + 1 ≤ ffd.length := by omega
    have hzeros_sorted : zeros.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
    have hk0_max : ∀ r < L, k0 < r → 1 ≤ m r := by
      intro r hr hgt
      by_contra hlt
      have hm0 : m r = 0 := by omega
      have hr_in : r ∈ zeros := List.mem_filter.mpr ⟨List.mem_range.mpr hr, decide_eq_true hm0⟩
      have hle_last : ∀ x ∈ zeros, x ≤ k0 := by
        have hsplit_z : zeros = zeros.dropLast ++ [k0] :=
          (List.dropLast_append_getLast hzero_nil).symm
        intro x hx
        rw [hsplit_z] at hx hzeros_sorted
        rcases List.mem_append.mp hx with hx' | hx'
        · rw [List.pairwise_append] at hzeros_sorted
          exact le_of_lt (hzeros_sorted.2.2 x hx' k0 List.mem_cons_self)
        · rw [List.mem_singleton.mp hx']
      have := hle_last r hr_in
      omega
    have hrange_split : List.range L =
        List.range (k0 + 1) ++ (List.range L).drop (k0 + 1) := by
      have htake : (List.range L).take (k0 + 1) = List.range (k0 + 1) := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2; simp
      rw [← htake, List.take_append_drop]
    rw [hrange_split, List.map_append, List.sum_append]
    let inPrefix : Fin inst.numItems × Fin inst.numItems → Bool :=
      fun p ↦ decide (p.1 ∈ (ffd.take (k0 + 1)).flatten)
    let pairs_le := pairs_t.filter inPrefix
    let pairs_gt := pairs_t.filter (fun p ↦ !inPrefix p)
    have hpairs_split : pairs_t.length = pairs_le.length + pairs_gt.length := by
      have hpart : ∀ (q : Fin inst.numItems × Fin inst.numItems → Bool)
          (l : List (Fin inst.numItems × Fin inst.numItems)),
          (l.filter q).length + (l.filter (fun x ↦ !q x)).length = l.length := by
        intro q l
        induction l with
        | nil => simp
        | cons a t ih => cases hq : q a <;> simp [hq] <;> omega
      exact (hpart inPrefix pairs_t).symm
    have hgt_bound : pairs_gt.length ≤ (((List.range L).drop (k0 + 1)).map m).sum := by
      have hsum_drop : L - (k0 + 1) ≤ (((List.range L).drop (k0 + 1)).map m).sum := by
        have haux : ∀ l : List ℕ, (∀ r ∈ l, 1 ≤ m r) → l.length ≤ (l.map m).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons a t ih =>
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            have ha := hl a List.mem_cons_self
            have ht := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
            omega
        have hlen_drop : ((List.range L).drop (k0 + 1)).length = L - (k0 + 1) := by simp
        rw [← hlen_drop]
        apply haux
        intro r hr
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hr
        rw [List.length_drop, List.length_range] at hidx
        rw [List.getElem_drop, List.getElem_range]
        exact hk0_max _ (by omega) (by omega)
      have hsub_gt : (pairs_gt.map Prod.fst) ⊆ ((ffd.take L).drop (k0 + 1)).map (fun b ↦
          if h : b ≠ [] then b.head h else ⟨0, hD⟩) := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        have hp_t : p ∈ pairs_t := (List.mem_filter.mp hp).1
        have hp_pairs : p ∈ pairs := (List.mem_filter.mp hp_t).1
        have hp_not : p.1 ∉ (ffd.take (k0 + 1)).flatten := by
          have h := (List.mem_filter.mp hp).2
          simp only [inPrefix, Bool.not_eq_true', decide_eq_false_iff_not] at h
          exact h
        obtain ⟨r, hr, hne, hhead⟩ := hpartner p hp_pairs
        have hr_gt : k0 + 1 ≤ r := by
          by_contra hlt
          apply hp_not
          refine List.mem_flatten.mpr ⟨ffd[r]'(lt_of_lt_of_le hr hL_le), ?_, ?_⟩
          · exact List.mem_iff_getElem.mpr ⟨r, by
              rw [List.length_take, min_eq_left hk0_le_ffd]; omega, by rw [List.getElem_take]⟩
          · rw [← hhead]; exact List.head_mem hne
        refine List.mem_map.mpr ⟨ffd[r]'(lt_of_lt_of_le hr hL_le), ?_, ?_⟩
        · refine List.mem_iff_getElem.mpr ⟨r - (k0 + 1), ?_, ?_⟩
          · rw [List.length_drop, List.length_take, min_eq_left hL_le]; omega
          · rw [List.getElem_drop, List.getElem_take]
            congr 1; omega
        · simp [hne, hhead]
      have hnd_gt : (pairs_gt.map Prod.fst).Nodup :=
        hp_nd1.sublist ((List.filter_sublist.trans List.filter_sublist).map Prod.fst)
      have hle := List.Nodup.length_le_of_subset hnd_gt hsub_gt
      rw [List.length_map, List.length_map, List.length_drop, List.length_take,
        min_eq_left hL_le] at hle
      omega
    have hle_bound : pairs_le.length ≤ ((List.range (k0 + 1)).map m).sum := by
      let prefTail := (((ffd.take (k0 + 1)).map List.tail).flatten).filter
        (fun z ↦ @decide (t ≤ inst.size z) (Classical.propDecidable _))
      have hpref_len : prefTail.length = ((List.range (k0 + 1)).map m).sum := by
        have hflat_len : ∀ (ls : List (List (Fin inst.numItems))),
            (ls.flatten.filter
              (fun i ↦ @decide (t ≤ inst.size i) (Classical.propDecidable _))).length =
            (ls.map (fun l ↦ (l.filter (fun i ↦ @decide (t ≤ inst.size i)
              (Classical.propDecidable _))).length)).sum := by
          intro ls
          induction ls with
          | nil => simp
          | cons l ls ih =>
            rw [List.flatten_cons, List.filter_append, List.length_append, ih, List.map_cons,
              List.sum_cons]
        dsimp only [prefTail]
        rw [hflat_len, List.map_map]
        have hrange : (ffd.take (k0 + 1)).map ((fun l : List (Fin inst.numItems) ↦
            (l.filter (fun i ↦ @decide (t ≤ inst.size i) (Classical.propDecidable _))).length) ∘
            List.tail) = (List.range (k0 + 1)).map m := by
          apply List.ext_getElem
          · simp [min_eq_left hk0_le_ffd]
          · intro r h1 h2
            rw [List.length_map, List.length_range] at h2
            simp [m, show r < L by omega]
        exact congrArg List.sum hrange
      have hsub_le : (pairs_le.map Prod.snd) ⊆ prefTail := by
        intro y hy
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        have hp_t : p ∈ pairs_t := (List.mem_filter.mp hp).1
        have hp_pairs : p ∈ pairs := (List.mem_filter.mp hp_t).1
        have hp_ge_t : t ≤ inst.size p.2 := of_decide_eq_true (List.mem_filter.mp hp_t).2
        have hp_pref : p.1 ∈ (ffd.take (k0 + 1)).flatten :=
          of_decide_eq_true (List.mem_filter.mp hp).2
        obtain ⟨r, hr, hne_r, hhead_r⟩ := hpartner p hp_pairs
        have hr_le : r ≤ k0 := by
          by_contra hgt
          obtain ⟨b, hb_take, hp1_b⟩ := List.mem_flatten.mp hp_pref
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hb_take
          rw [List.length_take, min_eq_left hk0_le_ffd] at hidx
          rw [List.getElem_take] at hp1_b
          have hneq : idx ≠ r := by omega
          have hmem_r : p.1 ∈ ffd[r]'(lt_of_lt_of_le hr hL_le) := by
            rw [← hhead_r]; exact List.head_mem hne_r
          have hdisj_bins : ∀ (bs : List (List (Fin inst.numItems))), bs.flatten.Nodup →
              ∀ {i j : ℕ} (hi : i < bs.length) (hj : j < bs.length), i ≠ j →
              ∀ x, x ∈ bs[i]'hi → x ∉ bs[j]'hj := by
            intro bs
            induction bs with
            | nil => intro _ i _ hi; simp at hi
            | cons b bs ihb =>
              intro hnd i j hi hj hij x hxi hxj
              rw [List.flatten_cons, List.nodup_append] at hnd
              cases i with
              | zero =>
                cases j with
                | zero => exact hij rfl
                | succ j' =>
                  exact hnd.2.2 x hxi x (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hxj⟩) rfl
              | succ i' =>
                cases j with
                | zero =>
                  exact hnd.2.2 x hxj x (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hxi⟩) rfl
                | succ j' =>
                  exact ihb hnd.2.1 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                    (by omega) x hxi hxj
          exact hdisj_bins ffd hffd_nd (by omega) (lt_of_lt_of_le hr hL_le) hneq p.1 hp1_b hmem_r
        have hp2_in : p.2 ∈ ffd.flatten := hffd_valid.perm.symm.subset (hp_spec p hp_pairs).2.1
        obtain ⟨bs, hbs, hp2_bs⟩ := List.mem_flatten.mp hp2_in
        obtain ⟨s, hs, hget_s⟩ := List.mem_iff_getElem.mp hbs
        rw [← hget_s] at hp2_bs
        have hs_le : s ≤ k0 := by
          by_contra hgt_s
          have hk0_lt_s : k0 < s := by omega
          have hblk := ffdqPackRealStream_earlier_blocks_item inst.size_pos
            (subinstanceStream_one_nodup inst hD) (subinstanceStream_one_sorted inst hD)
            hk0_lt_s (by simpa [ffd, ffdqPackSub_eq_realStream] using hs) p.2
            (by simpa [ffd, ffdqPackSub_eq_realStream] using hp2_bs)
          obtain ⟨hne_k0, _, _⟩ := hffd_L_spec k0 hk0_lt
          obtain ⟨h0, t0, hk0_bin⟩ := List.exists_cons_of_ne_nil hne_k0
          have ht0_filt : t0.filter
              (fun z ↦ @decide (inst.size p.2 ≤ inst.size z)
                (Classical.propDecidable _)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro z hz
            have hnot_t : ¬ t ≤ inst.size z := by
              intro htz
              have hpos_m : 0 < m k0 := by
                simp only [m, hk0_lt, ↓reduceDIte, hk0_bin, List.tail_cons]
                exact List.length_pos_iff.mpr (List.ne_nil_of_mem
                  (List.mem_filter.mpr ⟨hz, decide_eq_true htz⟩))
              omega
            simp only [@decide_eq_true_eq _ (Classical.propDecidable _)]
            exact fun hle ↦ hnot_t (le_trans hp_ge_t hle)
          have hsum_le_h0 : (((ffd[k0]'(lt_of_lt_of_le hk0_lt hL_le)).filter
              (fun z ↦ @decide (inst.size p.2 ≤ inst.size z)
                (Classical.propDecidable _))).map inst.size).sum ≤ inst.size h0 := by
            rw [hk0_bin, List.filter_cons, ht0_filt]
            split_ifs
            · simp
            · simp [le_of_lt (inst.size_pos h0)]
          have hh0_le : inst.size h0 ≤ inst.size p.1 := by
            have hmono := hffd_L_mono r k0 hr hk0_lt hr_le hne_r hne_k0
            rw [hhead_r, list_head_of_eq_cons hne_k0 hk0_bin] at hmono
            exact hmono
          have hsum_opt := (hp_spec p hp_pairs).2.2.2.2
          have hblk' : inst.cap < (((ffd[k0]'(lt_of_lt_of_le hk0_lt hL_le)).filter
              (fun z ↦ @decide (inst.size p.2 ≤ inst.size z)
                (Classical.propDecidable _))).map inst.size).sum + inst.size p.2 := by
            simpa [ffd, ffdqPackSub_eq_realStream] using hblk
          linarith
        refine List.mem_filter.mpr ⟨?_, decide_eq_true hp_ge_t⟩
        refine List.mem_flatten.mpr ⟨(ffd[s]'hs).tail, ?_, ?_⟩
        · refine List.mem_map.mpr ⟨ffd[s]'hs, ?_, rfl⟩
          exact List.mem_iff_getElem.mpr ⟨s, by
            rw [List.length_take, min_eq_left hk0_le_ffd]; omega, by rw [List.getElem_take]⟩
        · obtain ⟨hne_s, hgt_s, _⟩ := hffd_L_spec s (by omega)
          obtain ⟨hs0, ts0, hs_bin⟩ := List.exists_cons_of_ne_nil hne_s
          rw [hs_bin] at hp2_bs ⊢
          rw [List.tail_cons]
          rcases List.mem_cons.mp hp2_bs with rfl | hmem_ts
          · exfalso
            have hle := (hp_spec p hp_pairs).2.2.2.1
            have hgt : inst.cap / 2 < inst.size p.2 := by
              rwa [list_head_of_eq_cons hne_s hs_bin] at hgt_s
            linarith
          · exact hmem_ts
      have hnd_le : (pairs_le.map Prod.snd).Nodup :=
        hp_nd2.sublist ((List.filter_sublist.trans List.filter_sublist).map Prod.snd)
      have hcard := List.Nodup.length_le_of_subset hnd_le hsub_le
      rw [List.length_map, hpref_len] at hcard
      omega
    omega

end Papers.arxiv_2607_10731
