module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Mukherjee, "Parity of parts and
   excludant statistics in partitions", arXiv:2603.13915v1, https://arxiv.org/abs/2603.13915.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13915.Defs

/-!
# Monotonicity Theorems for Restricted Excludant Statistics

Combinatorial monotonicity proofs for $p_{od}(n)$, $a^o_{od}(n)$, $a^e_{od}(n)$, and
$\sigma_{od}\mathrm{moex}(n)$ via `incL`, plus small-value counterexamples establishing the
sharp strictness thresholds for Theorems `\label{increasing2}` and `\label{increasing}`
of `arXiv:2603.13915v1`.
-/

public section
open Multiset
namespace Papers.arxiv_2603_13915

/-! ### 1. Partition Surgery, `incL`, and `pOd` Monotonicity -/

private lemma coe_od {l : List ℕ} (hl : ∀ x ∈ l, Odd x → l.count x ≤ 1) {x} (hx : Odd x) :
    (l : Multiset ℕ).count x ≤ 1 := by
  rw [coe_count]; exact if h : x ∈ l then hl x h hx else by rw [List.count_eq_zero.mpr h]; omega
private def mkP (n : ℕ) (l : List ℕ) (k c : ℕ) (hl : ∀ x ∈ l, 0 < x) (hc : 0 < c)
    (hs : l.sum + k * c = n) : n.Partition :=
  ⟨(l : Multiset ℕ) + replicate k c, fun hx ↦ (mem_add.mp hx).elim (fun h ↦ hl _ (mem_coe.mp h))
    fun h ↦ (mem_replicate.mp h).2 ▸ hc, by simpa [sum_add, sum_coe, sum_replicate] using hs⟩
private lemma mkP_od {n l k c hl hc hs} (hevc : Even c) (hlod : ∀ x ∈ l, Odd x → l.count x ≤ 1) :
    mkP n l k c hl hc hs ∈ oddDistinct n :=
  mem_oddDistinct_iff_forall.mpr fun x hx ↦ by
    change ((l : Multiset ℕ) + replicate k c).count x ≤ 1
    rw [count_add, count_eq_zero_of_notMem (s := replicate k c) fun h ↦ by
      rcases mem_replicate.mp h with ⟨_, rfl⟩; exact Nat.not_odd_iff_even.mpr hevc hx, add_zero]
    exact coe_od hlod hx
private lemma L_eq {n k : ℕ} {p : n.Partition} (hk : k ∈ p.parts) (hle : ∀ x ∈ p.parts, x ≤ k) :
    largestPart p = k := le_antisymm (largestPart_le_iff.mpr hle) (le_largestPart hk)
private lemma mkP_L {n l k c hl hc hs} {L : ℕ} (hm : L ∈ l ∨ (0 < k ∧ c = L))
    (hle : (∀ x ∈ l, x ≤ L) ∧ (0 < k → c ≤ L)) : largestPart (mkP n l k c hl hc hs) = L :=
  L_eq (mem_add.mpr <| hm.imp mem_coe.mpr fun ⟨_, hce⟩ ↦ mem_replicate.mpr ⟨by omega, hce.symm⟩)
    fun _ hx ↦ (mem_add.mp hx).elim (fun h ↦ hle.1 _ (mem_coe.mp h)) fun h ↦ by
      rcases mem_replicate.mp h with ⟨hk0, rfl⟩; exact hle.2 (Nat.pos_of_ne_zero hk0)
private lemma mkP_cnt_L {n l k c hl hc hs} (hk : 2 ≤ k) (hle : ∀ x ∈ l, x ≤ c) :
    2 ≤ (mkP n l k c hl hc hs).parts.count (largestPart (mkP n l k c hl hc hs)) := by
  rw [mkP_L (Or.inr ⟨by omega, rfl⟩) ⟨hle, fun _ ↦ le_rfl⟩]
  change 2 ≤ ((l : Multiset ℕ) + replicate k c).count c; rw [count_add, count_replicate_self]; omega
private def repP {n : ℕ} (m : ℕ) (p : n.Partition) (rem add : Multiset ℕ) (hsub : rem ≤ p.parts)
    (hpos : ∀ x ∈ add, 0 < x) (hs : n + add.sum = m + rem.sum) : m.Partition :=
  ⟨add + (p.parts - rem), fun hx ↦ (mem_add.mp hx).elim (hpos _) fun h2 ↦
      p.parts_pos (mem_of_le (Multiset.sub_le_self _ _) h2),
    by have h := congrArg Multiset.sum (Multiset.sub_add_cancel hsub)
       rw [sum_add, p.parts_sum] at h; rw [sum_add]; omega⟩
private lemma repP_inj {n : ℕ} {p q : n.Partition} {rem add : Multiset ℕ} (hp : rem ≤ p.parts)
    (hq : rem ≤ q.parts) (he : add + (p.parts - rem) = add + (q.parts - rem)) : p = q :=
  Nat.Partition.ext (by
    rw [← Multiset.sub_add_cancel hp, ← Multiset.sub_add_cancel hq, add_left_cancel he])
private lemma repP_od {n m : ℕ} {p : n.Partition} (hp : p ∈ oddDistinct n) {rem add hsub hpos hs}
    (hadd : ∀ x ∈ add, Even x) : repP m p rem add hsub hpos hs ∈ oddDistinct m :=
  mem_oddDistinct_iff_forall.mpr fun i hi ↦ by
    change (add + (p.parts - rem)).count i ≤ 1
    rw [count_add, count_eq_zero_of_notMem fun h ↦
      (Nat.not_odd_iff_even.mpr (hadd i h)) hi, zero_add, count_sub]
    exact le_trans (Nat.sub_le _ _) ((mem_oddDistinct_iff_forall.mp hp) i hi)
private lemma coe_le_of_nodup {l : List ℕ} {s : Multiset ℕ} (hnd : l.Nodup)
    (hm : ∀ x ∈ l, x ∈ s) : (l : Multiset ℕ) ≤ s :=
  le_iff_count.mpr fun a ↦ by
    rw [coe_count]; exact if ha : a ∈ l then
      le_trans (List.nodup_iff_count_le_one.mp hnd a) (count_pos.mpr (hm a ha))
    else by rw [List.count_eq_zero.mpr ha]; omega
private lemma ne_zero_of_pos {n : ℕ} (hn : 1 ≤ n) (p : n.Partition) : p.parts ≠ 0 := fun h0 ↦ by
  have h := p.parts_sum; rw [h0, sum_zero] at h; omega
private lemma L_pos {n : ℕ} (hn : 1 ≤ n) (p : n.Partition) : 0 < largestPart p :=
  p.parts_pos (largestPart_mem (ne_zero_of_pos hn p))
private lemma repP_L_succ {n m : ℕ} {p : n.Partition} {rem add : Multiset ℕ} {hsub hpos hs}
    (hm : largestPart p + 1 ∈ add) (hle : ∀ x ∈ add, x ≤ largestPart p + 1) :
    largestPart (repP m p rem add hsub hpos hs) = largestPart p + 1 :=
  L_eq (mem_add.mpr (Or.inl hm)) fun x hx ↦
    (mem_add.mp hx).elim (hle x) fun h ↦
      Nat.le_succ_of_le (le_largestPart (mem_of_le (Multiset.sub_le_self _ _) h))
private lemma repP_L_inj {n m : ℕ} {p q : n.Partition} {r1 r2 a1 a2 : Multiset ℕ}
    {hp hq hp1 hq1 hs1 hs2} (hL : largestPart p = largestPart q → r1 = r2 ∧ a1 = a2)
    (hm1 : largestPart p + 1 ∈ a1) (hl1 : ∀ x ∈ a1, x ≤ largestPart p + 1)
    (hm2 : largestPart q + 1 ∈ a2) (hl2 : ∀ x ∈ a2, x ≤ largestPart q + 1)
    (he : repP m p r1 a1 hp hp1 hs1 = repP m q r2 a2 hq hq1 hs2) : p = q := by
  have hLe : largestPart p = largestPart q := by
    have := congrArg largestPart he; rw [repP_L_succ hm1 hl1, repP_L_succ hm2 hl2] at this; omega
  rcases hL hLe with ⟨rfl, rfl⟩; exact repP_inj hp hq (congrArg Nat.Partition.parts he)
private lemma notMem_erase_of_odd {n a : ℕ} {p : n.Partition} (hp : p ∈ oddDistinct n)
    (ho : Odd a) : a ∉ p.parts.erase a := by
  rw [← count_pos, count_erase_self]; have := (mem_oddDistinct_iff_forall.mp hp) a ho; omega
private lemma two_le_L {n : ℕ} (hn : 2 ≤ n) {p : n.Partition} (hp : p ∈ oddDistinct n) :
    2 ≤ largestPart p := by
  by_contra hlt; have := L_pos (by omega) p
  have hsub : p.parts ≤ ([1] : Multiset ℕ) := le_iff_count.mpr fun a ↦ by
    by_cases ha1 : a = 1
    · subst ha1; simpa using (mem_oddDistinct_iff_forall.mp hp) 1 ⟨0, rfl⟩
    · rw [count_eq_zero_of_notMem fun h ↦ by
        have := p.parts_pos h; have := le_largestPart h; omega]; omega
  rcases Multiset.le_iff_exists_add.mp hsub with ⟨u, hu⟩
  have hs := congrArg Multiset.sum hu; simp [p.parts_sum] at hs; omega
private lemma card_lt_of_inj_witness {α β : Type*} {S : Finset α} {T : Finset β} {f : α → β}
    (hm : Set.MapsTo f ↑S ↑T) (hi : Set.InjOn f ↑S) {w : β} (hwT : w ∈ T)
    (hwN : ∀ a ∈ S, f a ≠ w) : S.card < T.card := by
  classical
  rw [← Finset.card_image_of_injOn hi]
  exact Finset.card_lt_card ⟨Finset.image_subset_iff.mpr fun _ ha ↦ hm ha, fun h ↦ by
    rcases Finset.mem_image.mp (h hwT) with ⟨a, ha, rfl⟩; exact hwN a ha rfl⟩
private def incL {n : ℕ} (hn : 1 ≤ n) (p : n.Partition) : (n + 1).Partition :=
  repP (n + 1) p [largestPart p] [largestPart p + 1]
    (coe_le_of_nodup (by simp) (by simp [largestPart_mem (ne_zero_of_pos hn p)]))
    (by simp) (by simp; omega)
private lemma incL_parts {n : ℕ} (hn : 1 ≤ n) (p : n.Partition) :
    (incL hn p).parts = (largestPart p + 1) ::ₘ p.parts.erase (largestPart p) := by
  simp [incL, repP]
private lemma L_incL {n : ℕ} (hn : 1 ≤ n) (p : n.Partition) :
    largestPart (incL hn p) = largestPart p + 1 := repP_L_succ (by simp) (by simp)
private lemma cnt_incL {n : ℕ} (hn : 1 ≤ n) (p : n.Partition) :
    (incL hn p).parts.count (largestPart p + 1) = 1 := by
  rw [incL_parts, count_cons_self, count_eq_zero_of_notMem fun h ↦ by
    have := le_largestPart (mem_of_mem_erase h); omega]
private lemma incL_od {n : ℕ} (hn : 1 ≤ n) {p : n.Partition} (hp : p ∈ oddDistinct n) :
    incL hn p ∈ oddDistinct (n + 1) :=
  mem_oddDistinct_iff_forall.mpr fun i hi ↦ by
    by_cases h : i = largestPart p + 1; · subst h; rw [cnt_incL]
    rw [incL_parts, count_cons_of_ne h]
    exact le_trans (count_le_of_le _ (erase_le _ _)) ((mem_oddDistinct_iff_forall.mp hp) i hi)
private lemma incL_inj {n : ℕ} (hn : 1 ≤ n) : Function.Injective (incL hn) := fun _ _ h ↦
  repP_L_inj (fun hL ↦ by simp [hL]) (by simp) (by simp) (by simp) (by simp) h
private lemma not_incL_cnt {n : ℕ} (hn : 1 ≤ n) {w : (n + 1).Partition}
    (hw : 2 ≤ w.parts.count (largestPart w)) {p : n.Partition} : incL hn p ≠ w := by
  rintro rfl; rw [L_incL, cnt_incL] at hw; omega
private lemma not_incL_pred {n : ℕ} (hn : 1 ≤ n) {w : (n + 1).Partition}
    (hev : Even (largestPart w)) (hpr : largestPart w - 1 ∈ w.parts)
    {p : n.Partition} (hp : p ∈ oddDistinct n) : incL hn p ≠ w := by
  rintro rfl; rw [L_incL] at hev hpr
  have hm : largestPart p ∈ (incL hn p).parts := by simpa using hpr
  rw [incL_parts, mem_cons] at hm
  exact notMem_erase_of_odd hp (by rcases hev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩)
    (hm.resolve_left (by omega))
private lemma mem_incL_lt {n : ℕ} (hn : 1 ≤ n) {p : n.Partition} {t : ℕ} (ht : t < largestPart p) :
    t ∈ (incL hn p).parts ↔ t ∈ p.parts := by
  rw [incL_parts, mem_cons]
  simp [show t ≠ largestPart p + 1 by omega, mem_erase_of_ne (show t ≠ largestPart p by omega)]

/-- Monotonicity of $p_{od}(n)$: $p_{od}(n) \le p_{od}(n + 1)$ for all $n \ge 1$. -/
theorem pOd_le_succ {n : ℕ} (hn : 1 ≤ n) : pOd n ≤ pOd (n + 1) := by
  rw [pOd_def, pOd_def]; exact Finset.card_le_card_of_injOn (incL hn)
    (fun _ hp ↦ Finset.mem_coe.mpr (incL_od hn (Finset.mem_coe.mp hp)))
    fun _ _ _ _ h ↦ incL_inj hn h

/-! ### 2. Minimal Excludant under `incL` and `aOddOd` Monotonicity -/

private lemma mex_le_L_succ {n : ℕ} (p : n.Partition) : p.mex ≤ largestPart p + 1 := by
  have h := mex_eq_iff_mem.mp (rfl : p.mex = p.mex); by_contra hgt
  have := le_largestPart (h.2.2 (largestPart p + 1) (by omega) (by omega)); omega
private lemma mex_eq_L_succ_iff {n : ℕ} {p : n.Partition} :
    p.mex = largestPart p + 1 ↔ ∀ t, 1 ≤ t → t ≤ largestPart p → t ∈ p.parts := by
  rw [mex_eq_iff_mem]; exact ⟨fun ⟨_, _, h⟩ t _ _ ↦ h t (by omega) (by omega),
    fun h ↦ ⟨by omega, fun hm ↦ by have := le_largestPart hm; omega,
      fun t _ _ ↦ h t (by omega) (by omega)⟩⟩
private lemma mex_one_of_notMem {n : ℕ} {p : n.Partition} (h : 1 ∉ p.parts) : p.mex = 1 :=
  mex_eq_iff_mem.mpr ⟨by omega, h, fun _ _ _ ↦ by omega⟩
private def fullEv {n : ℕ} (p : n.Partition) : Prop :=
  Even (largestPart p) ∧ ∀ t, 1 ≤ t → t ≤ largestPart p → t ∈ p.parts
private def fullOd {n : ℕ} (p : n.Partition) : Prop :=
  Odd (largestPart p) ∧ ∀ t, 1 ≤ t → t ≤ largestPart p → t ∈ p.parts
private lemma mkP_fullEv {n l k c hl hc hs} {L : ℕ} (hL : largestPart (mkP n l k c hl hc hs) = L)
    (hev : Even L) (hall : ∀ t, 1 ≤ t → t ≤ L → t ∈ l ∨ (0 < k ∧ t = c)) :
    fullEv (mkP n l k c hl hc hs) :=
  ⟨hL ▸ hev, fun t h1 hle ↦ mem_add.mpr <|
    (hall t h1 (hL ▸ hle)).imp mem_coe.mpr fun ⟨_, htc⟩ ↦ mem_replicate.mpr ⟨by omega, htc⟩⟩
private lemma fullEv_mex {n : ℕ} (hn : 1 ≤ n) {p : n.Partition} (h : fullEv p) :
    Odd p.mex ∧ Even (incL hn p).mex := by
  have hLp := L_pos hn p; have hc := count_pos.mpr (largestPart_mem (ne_zero_of_pos hn p))
  refine ⟨by rw [mex_eq_L_succ_iff.mpr h.2]; rcases h.1 with ⟨k, hk⟩; exact ⟨k, by omega⟩, ?_⟩
  by_cases h1 : p.parts.count (largestPart p) = 1
  · exact (mex_eq_iff_mem.mpr ⟨hLp, fun hm ↦ by
      rw [incL_parts, mem_cons] at hm
      have := count_pos.mpr (hm.resolve_left (by omega)); rw [count_erase_self, h1] at this; omega,
      fun t _ htl ↦ (mem_incL_lt hn htl).mpr (h.2 t (by omega) (by omega))⟩).symm ▸ h.1
  · have hm : (incL hn p).mex = largestPart p + 2 := mex_eq_iff_mem.mpr ⟨by omega,
      fun hm ↦ by have := le_largestPart hm; rw [L_incL] at this; omega, fun t _ _ ↦ by
        rcases lt_trichotomy t (largestPart p) with htL | rfl | _
        · exact (mem_incL_lt hn htL).mpr (h.2 t (by omega) (by omega))
        · rw [incL_parts]; apply mem_cons_of_mem; rw [← count_pos, count_erase_self]; omega
        · rw [show t = largestPart p + 1 by omega, incL_parts]; exact mem_cons_self _ _⟩
    rw [hm]; rcases h.1 with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
private lemma mex_incL_eq {n : ℕ} (hn : 1 ≤ n) {p : n.Partition}
    (h1 : Odd p.mex → ¬ fullEv p) (h2 : Even p.mex → ¬ fullOd p) : (incL hn p).mex = p.mex := by
  by_cases hlt : p.mex < largestPart p
  · have hs := mex_eq_iff_mem.mp (rfl : p.mex = p.mex)
    exact mex_eq_iff_mem.mpr ⟨hs.1, (mem_incL_lt hn hlt).not.mpr hs.2.1,
      fun t ht0 htm ↦ (mem_incL_lt hn (lt_trans htm hlt)).mpr (hs.2.2 t ht0 htm)⟩
  · exfalso
    have hne : p.mex ≠ largestPart p := fun he ↦
      (mex_eq_iff_mem.mp rfl).2.1 (he ▸ largestPart_mem (ne_zero_of_pos hn p))
    have hmL : p.mex = largestPart p + 1 := by have := mex_le_L_succ p; omega
    have hall := mex_eq_L_succ_iff.mp hmL
    rcases Nat.even_or_odd (largestPart p) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact h1 ⟨k, by omega⟩ ⟨⟨k, hk⟩, hall⟩
    · exact h2 ⟨k + 1, by omega⟩ ⟨⟨k, hk⟩, hall⟩
private def sh12 {n : ℕ} (p : n.Partition) (h1 : 1 ∈ p.parts) : (n + 1).Partition :=
  repP (n + 1) p [1] [2] (coe_le_of_nodup (by simp) (by simpa)) (by simp) (by simp)
private lemma sh12_parts {n : ℕ} (p : n.Partition) (h1 : 1 ∈ p.parts) :
    (sh12 p h1).parts = 2 ::ₘ p.parts.erase 1 := by simp [sh12, repP]
private lemma one_not_sh12 {n : ℕ} {p : n.Partition} (h1 : 1 ∈ p.parts) (hp : p ∈ oddDistinct n) :
    1 ∉ (sh12 p h1).parts := fun h ↦ by
  rw [sh12_parts, mem_cons] at h; exact notMem_erase_of_odd hp ⟨0, rfl⟩ (h.resolve_left (by omega))
private lemma sh12_L {n : ℕ} {p : n.Partition} (h1 : 1 ∈ p.parts) (hL : 2 ≤ largestPart p) :
    largestPart (sh12 p h1) = largestPart p :=
  L_eq (by rw [sh12_parts, mem_cons]; right; rw [mem_erase_of_ne (by omega)]
           exact largestPart_mem fun h0 ↦ by simp [h0] at h1) fun x hx ↦ by
    rw [sh12_parts] at hx; exact (mem_cons.mp hx).elim (fun h ↦ h ▸ hL) fun h ↦
      le_largestPart (mem_of_mem_erase h)
private lemma sh12_ne_incL {n : ℕ} (hn : 1 ≤ n) {p : n.Partition} (hf : fullEv p)
    (h1 : 1 ∈ p.parts) {q : n.Partition} (hq : q ∈ oddDistinct n) : incL hn q ≠ sh12 p h1 := by
  have hLp := L_pos hn p; have hL := sh12_L h1 (by rcases hf.1 with ⟨k, hk⟩; omega)
  by_cases hL2 : largestPart p = 2
  · refine not_incL_cnt hn ?_
    rw [hL, hL2, sh12_parts, count_cons_self, count_erase_of_ne (by omega)]
    have := count_pos.mpr (hf.2 2 (by omega) (by omega)); omega
  · refine not_incL_pred hn (hL ▸ hf.1) ?_ hq
    have : 4 ≤ largestPart p := by rcases hf.1 with ⟨k, hk⟩; omega
    rw [hL, sh12_parts]; apply mem_cons_of_mem; rw [mem_erase_of_ne (by omega)]
    exact hf.2 (largestPart p - 1) (by omega) (by omega)
private noncomputable def oddStep {n : ℕ} (hn : 1 ≤ n) (p : n.Partition) : (n + 1).Partition := by
  classical exact if h : fullEv p then sh12 p (h.2 1 le_rfl (L_pos hn p)) else incL hn p
private lemma oddStep_maps {n : ℕ} (hn : 1 ≤ n) :
    Set.MapsTo (oddStep hn) ↑((oddDistinct n).filter fun p ↦ Odd p.mex)
      ↑((oddDistinct (n + 1)).filter fun p ↦ Odd p.mex) := fun p hp ↦ by
  simp only [Finset.mem_coe, Finset.mem_filter] at hp ⊢; rw [oddStep]; split_ifs with hf
  · exact ⟨repP_od hp.1 (by simp), (mex_one_of_notMem (one_not_sh12 _ hp.1)).symm ▸ ⟨0, rfl⟩⟩
  · exact ⟨incL_od hn hp.1, (mex_incL_eq hn (fun _ ↦ hf)
      fun he ↦ ((Nat.not_odd_iff_even.mpr he) hp.2).elim).symm ▸ hp.2⟩
private lemma oddStep_inj {n : ℕ} (hn : 1 ≤ n) :
    Set.InjOn (oddStep hn) ↑((oddDistinct n).filter fun p ↦ Odd p.mex) := fun p hp q hq hpq ↦ by
  simp only [Finset.mem_coe, Finset.mem_filter] at hp hq; rw [oddStep, oddStep] at hpq
  split_ifs at hpq with hfp
  · exact repP_inj (coe_le_of_nodup (by simp) (by simpa using hfp.2 1 le_rfl (L_pos hn p)))
      (coe_le_of_nodup (by simp) (by simpa using ‹fullEv q›.2 1 le_rfl (L_pos hn q)))
      (congrArg Nat.Partition.parts hpq)
  · exact (sh12_ne_incL hn hfp _ hq.1 hpq.symm).elim
  · exact (sh12_ne_incL hn ‹fullEv q› _ hp.1 hpq).elim
  · exact incL_inj hn hpq

/-- Weak monotonicity of $a^o_{od}(n)$: $a^o_{od}(n) \le a^o_{od}(n + 1)$ for all $n \ge 1$. -/
theorem aOddOd_le_succ {n : ℕ} (hn : 1 ≤ n) : aOddOd n ≤ aOddOd (n + 1) := by
  rw [aOddOd_def, aOddOd_def]
  exact Finset.card_le_card_of_injOn _ (oddStep_maps hn) (oddStep_inj hn)

/-- Strict monotonicity of $a^o_{od}(n)$: $a^o_{od}(n) < a^o_{od}(n + 1)$ for all $n \ge 6$
(sharp threshold for `\label{aood}`). -/
theorem aOddOd_lt_succ {n : ℕ} (hn : 6 ≤ n) : aOddOd n < aOddOd (n + 1) := by
  have hn1 : 1 ≤ n := by omega
  have hchk : ∀ (w : (n + 1).Partition), w ∈ oddDistinct (n + 1) → Odd w.mex →
      2 ≤ w.parts.count (largestPart w) →
      (∀ p ∈ oddDistinct n, ∀ hfp : fullEv p, sh12 p (hfp.2 1 le_rfl (L_pos hn1 p)) ≠ w) →
      aOddOd n < aOddOd (n + 1) := fun w hwo hwm hwc hng ↦ by
    rw [aOddOd_def, aOddOd_def]
    refine card_lt_of_inj_witness (oddStep_maps hn1) (oddStep_inj hn1)
      (Finset.mem_filter.mpr ⟨hwo, hwm⟩) fun p hp hpw ↦ ?_
    rw [oddStep] at hpw; split_ifs at hpw with hf
    · exact hng p (Finset.mem_filter.mp hp).1 hf hpw
    · exact not_incL_cnt hn1 hwc hpw
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · let w := mkP (n + 1) [1] k 2 (by simp) (by omega) (by simp [hk]; omega)
    have hm : w.mex = 3 := mex_eq_iff_mem.mpr ⟨by omega, by simp [w, mkP, mem_replicate],
      fun t _ _ ↦ by rcases show t = 1 ∨ t = 2 by omega with rfl | rfl <;>
        simp [w, mkP, mem_replicate]; omega⟩
    exact hchk w (mkP_od ⟨1, rfl⟩ (by simp)) (hm.symm ▸ ⟨1, rfl⟩) (mkP_cnt_L (by omega) (by simp))
      fun p hp _ hpw ↦ one_not_sh12 _ hp (by rw [hpw]; simp [w, mkP])
  · by_cases h4 : 4 ∣ n + 1
    · rcases h4 with ⟨m, hm⟩
      let w := mkP (n + 1) [] 2 (2 * m) (by simp) (by omega) (by simp; omega)
      have hm1 : w.mex = 1 := mex_one_of_notMem (by simp [w, mkP]; omega)
      exact hchk w (mkP_od ⟨m, by omega⟩ (by simp)) (hm1.symm ▸ ⟨0, rfl⟩)
        (mkP_cnt_L le_rfl (by simp)) fun p _ _ hpw ↦ by
          have h2 : 2 ∈ w.parts := by rw [← hpw, sh12_parts]; exact mem_cons_self _ _
          simp only [w, mkP, mem_add, mem_coe, List.not_mem_nil, false_or, mem_replicate] at h2
          omega
    · set m := (n - 1) / 4
      let w := mkP (n + 1) [2] 2 (2 * m) (by simp) (by omega) (by simp; omega)
      have hwL : largestPart w = 2 * m := mkP_L (Or.inr ⟨by omega, rfl⟩) ⟨by simp; omega, by omega⟩
      have hm1 : w.mex = 1 := mex_one_of_notMem (by simp [w, mkP]; omega)
      exact hchk w (mkP_od ⟨m, by omega⟩ (by simp)) (hm1.symm ▸ ⟨0, rfl⟩)
        (mkP_cnt_L le_rfl (by simp; omega)) fun p _ hfp hpw ↦ by
          have hLp : largestPart p = 2 * m := by
            have := sh12_L (hfp.2 1 le_rfl (L_pos hn1 p))
              (by have := L_pos hn1 p; rcases hfp.1 with ⟨r, hr⟩; omega)
            rw [hpw, hwL] at this; omega
          have h3 : 3 ∈ w.parts := by
            rw [← hpw, sh12_parts]; apply mem_cons_of_mem; rw [mem_erase_of_ne (by omega)]
            exact hfp.2 3 (by omega) (by omega)
          simp only [w, mkP, mem_add, mem_coe, List.mem_singleton, mem_replicate] at h3; omega

/-! ### 3. `aEvenOd` Monotonicity -/

private lemma L3_parts {n : ℕ} (hn : 7 ≤ n) {p : n.Partition} (hp : p ∈ oddDistinct n)
    (hf : fullOd p) (hL5 : ¬ 5 ≤ largestPart p) :
    p.parts = 3 ::ₘ 1 ::ₘ replicate (p.parts.count 2) 2 ∧
      n = 2 * p.parts.count 2 + 4 ∧ 2 ≤ p.parts.count 2 := by
  have hL3 : largestPart p = 3 := by
    have := two_le_L (by omega) hp; rcases hf.1 with ⟨m, hm⟩; omega
  have heq : p.parts = 3 ::ₘ 1 ::ₘ replicate (p.parts.count 2) 2 := Multiset.ext.mpr fun a ↦ by
    have := (mem_oddDistinct_iff_forall.mp hp) 1 ⟨0, rfl⟩
    have := (mem_oddDistinct_iff_forall.mp hp) 3 ⟨1, rfl⟩
    have := count_pos.mpr (hf.2 1 (by omega) (by omega))
    have := count_pos.mpr (hf.2 3 (by omega) (by omega))
    by_cases h3 : a = 3; · subst h3; simp [count_replicate]; omega
    by_cases h1 : a = 1; · subst h1; simp [count_replicate]; omega
    by_cases h2 : a = 2; · subst h2; simp
    rw [count_eq_zero_of_notMem fun h ↦ by have := p.parts_pos h; have := le_largestPart h; omega,
      count_cons_of_ne h3, count_cons_of_ne h1, count_replicate,
      ite_eq_right_iff.mpr fun h ↦ (h2 h.symm).elim]
  have hs := congrArg Multiset.sum heq
  simp only [p.parts_sum, Multiset.sum_cons, sum_replicate, smul_eq_mul] at hs
  exact ⟨heq, by omega, by omega⟩
private lemma rem_le_fullOd {n : ℕ} {p : n.Partition} (hf : fullOd p) {l : List ℕ}
    (hnd : l.Nodup) (hbd : ∀ x ∈ l, 1 ≤ x ∧ x ≤ largestPart p) : (l : Multiset ℕ) ≤ p.parts :=
  coe_le_of_nodup hnd fun x hx ↦ hf.2 x (hbd x hx).1 (hbd x hx).2
private def evC1 {n : ℕ} (p : n.Partition) (hf : fullOd p) (hL5 : 5 ≤ largestPart p) :
    n.Partition := repP n p [largestPart p - 1, 2] [largestPart p + 1]
  (rem_le_fullOd hf (by simp; omega) (by simp; omega)) (by simp) (by simp; omega)
private lemma evC1_props {n : ℕ} {p : n.Partition} (hp : p ∈ oddDistinct n) (hf : fullOd p)
    (hL5 : 5 ≤ largestPart p) (hcp : 2 ≤ p.parts.count (largestPart p - 1))
    (hc2 : 2 ≤ p.parts.count 2) :
    let η := evC1 p hf hL5; η ∈ oddDistinct n ∧ fullEv η ∧ largestPart η = largestPart p + 1 := by
  intro η; have hη : η.parts = [largestPart p + 1] + (p.parts - [largestPart p - 1, 2]) := rfl
  have hev : Even (largestPart p + 1) := by rcases hf.1 with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
  have hLη : largestPart η = largestPart p + 1 := repP_L_succ (by simp) (by simp)
  refine ⟨repP_od hp (by simp [hev]), ⟨hLη ▸ hev, fun t ht1 htle ↦ ?_⟩, hLη⟩
  rw [hLη] at htle; rw [hη, mem_add]; by_cases htL : t = largestPart p + 1; · left; simp [htL]
  right; rw [mem_sub, coe_count]
  by_cases hmem : t = 2 ∨ t = largestPart p - 1
  · have := List.nodup_iff_count_le_one.mp
      (show ([largestPart p - 1, 2] : List ℕ).Nodup by simp; omega) t
    rcases hmem with rfl | rfl <;> omega
  · rw [List.count_eq_zero.mpr (by simp [not_or.mp hmem])]
    exact count_pos.mpr (hf.2 t ht1 (by omega))
private def evC2 {n : ℕ} (p : n.Partition) (hf : fullOd p) (hL5 : 5 ≤ largestPart p) :
    (n + 1).Partition :=
  repP (n + 1) p [largestPart p, largestPart p - 1, 2] [largestPart p + 1, largestPart p + 1]
    (rem_le_fullOd hf (by simp; omega) (by simp; omega)) (by simp) (by simp; omega)
private lemma evC2_props {n : ℕ} {p : n.Partition} (hp : p ∈ oddDistinct n) (hf : fullOd p)
    (hL5 : 5 ≤ largestPart p) (hcnt : p.parts.count (largestPart p - 1) = 1 ∨ p.parts.count 2 = 1) :
    let w := evC2 p hf hL5; w ∈ oddDistinct (n + 1) ∧ Even w.mex ∧
      largestPart w = largestPart p + 1 ∧ 2 ≤ w.parts.count (largestPart w) := by
  intro w; have hw : w.parts = [largestPart p + 1, largestPart p + 1] +
    (p.parts - [largestPart p, largestPart p - 1, 2]) := rfl
  have hev : Even (largestPart p + 1) := by rcases hf.1 with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
  have hLw : largestPart w = largestPart p + 1 := repP_L_succ (by simp) (by simp)
  have hm_lt : ∀ t, t ≤ largestPart p - 1 →
      (t ∈ w.parts ↔ ([largestPart p, largestPart p - 1, 2].count t < p.parts.count t)) := fun t _ ↦
    by rw [hw, mem_add, mem_sub, coe_count]; simp [show t ≠ largestPart p + 1 by omega]
  set M := if p.parts.count 2 = 1 then 2 else largestPart p - 1
  have hM : w.mex = M := mex_eq_iff_mem.mpr ⟨by dsimp [M]; split_ifs <;> omega, fun hm ↦ by
    rw [hm_lt M (by dsimp [M]; split_ifs <;> omega)] at hm; dsimp [M] at hm; split_ifs at hm with h2
    · have := List.count_pos_iff.mpr (show 2 ∈ [largestPart p, largestPart p - 1, 2] by simp); omega
    · have := hcnt.resolve_right h2
      have := List.count_pos_iff.mpr
        (show largestPart p - 1 ∈ [largestPart p, largestPart p - 1, 2] by simp); omega,
    fun t _ htM ↦ by
      rw [hm_lt t (by dsimp [M] at htM; split_ifs at htM <;> omega)]
      by_cases ht2 : t = 2
      · subst ht2; have h2 : p.parts.count 2 ≠ 1 := fun h ↦ by simp [M, h] at htM
        have := count_pos.mpr (hf.2 2 (by omega) (by omega))
        have := List.nodup_iff_count_le_one.mp
          (show ([largestPart p, largestPart p - 1, 2] : List ℕ).Nodup by simp; omega) 2; omega
      · rw [List.count_eq_zero.mpr (by dsimp [M] at htM; split_ifs at htM <;> simp [ht2] <;> omega)]
        exact count_pos.mpr (hf.2 t (by omega) (by dsimp [M] at htM; split_ifs at htM <;> omega))⟩
  refine ⟨repP_od hp (by simp [hev]), ?_, hLw, by rw [hLw, hw, count_add]; simp⟩
  rw [hM]; dsimp [M]; split_ifs; · exact ⟨1, rfl⟩
  rcases hf.1 with ⟨m, hm⟩; exact ⟨m, by omega⟩
private inductive EvBr | d | c1 | c2 | c3a | c3b deriving DecidableEq
private noncomputable def evenPair {n : ℕ} (hn : 7 ≤ n) (p : n.Partition) :
    EvBr × (n + 1).Partition := by
  classical exact if h : p ∈ oddDistinct n ∧ fullOd p then
      if hL5 : 5 ≤ largestPart p then
        if 2 ≤ p.parts.count (largestPart p - 1) ∧ 2 ≤ p.parts.count 2 then
          (.c1, incL (by omega) (evC1 p h.2 hL5)) else (.c2, evC2 p h.2 hL5)
      else have h3 := L3_parts hn h.1 h.2 hL5
        if he : Even (p.parts.count 2) then
          (.c3a, mkP (n + 1) [1] (p.parts.count 2 / 2 + 1) 4 (by simp) (by omega)
            (by have := Nat.even_iff.mp he; simp; omega))
        else (.c3b, incL (by omega) (mkP n [3, 2, 1] (p.parts.count 2 / 2) 4 (by simp) (by omega)
          (by have := Nat.even_iff.not.mp he; simp; omega)))
    else (.d, incL (by omega) p)
private lemma evenPair_spec {n : ℕ} (hn : 7 ≤ n) {p : n.Partition} (hp : p ∈ oddDistinct n)
    (hev : Even p.mex) : let w := (evenPair hn p).2
    w ∈ oddDistinct (n + 1) ∧ Even w.mex ∧ match (evenPair hn p).1 with
    | .d => ¬ fullOd p ∧ w = incL (by omega) p
    | .c1 => ∃ η ∈ oddDistinct n, fullEv η ∧ 6 ≤ largestPart η ∧ w = incL (by omega) η
    | .c2 => 6 ≤ largestPart w ∧ 2 ≤ w.parts.count (largestPart w)
    | .c3a => largestPart w = 4 ∧ 2 ≤ w.parts.count (largestPart w)
    | .c3b => ∃ η ∈ oddDistinct n, fullEv η ∧ largestPart η = 4 ∧ η.parts.count 2 = 1 ∧
        w = incL (by omega) η := by
  dsimp only [evenPair]; split_ifs with h hL5 hc he <;> dsimp only
  · obtain ⟨ho, hfe, hL⟩ := evC1_props hp h.2 hL5 hc.1 hc.2
    exact ⟨incL_od (by omega) ho, (fullEv_mex (by omega) hfe).2, _, ho, hfe, by omega, rfl⟩
  · obtain ⟨ho, hm, hL, hcw⟩ := evC2_props hp h.2 hL5 (by
      have := count_pos.mpr (h.2.2 (largestPart p - 1) (by omega) (by omega))
      have := count_pos.mpr (h.2.2 2 (by omega) (by omega)); omega)
    exact ⟨ho, hm, by omega, hcw⟩
  · have h3 := L3_parts hn hp h.2 hL5; have := Nat.even_iff.mp he
    have hwm : ∀ {hl hc hs}, (mkP (n + 1) [1] (p.parts.count 2 / 2 + 1) 4 hl hc hs).mex = 2 :=
      fun {hl hc hs} ↦ mex_eq_iff_mem.mpr ⟨by omega, by simp [mkP, mem_replicate],
        fun t _ _ ↦ by rw [show t = 1 by omega]; simp [mkP]⟩
    exact ⟨mkP_od ⟨2, rfl⟩ (by simp), hwm.symm ▸ ⟨1, rfl⟩,
      mkP_L (Or.inr ⟨by omega, rfl⟩) ⟨by simp, by omega⟩, mkP_cnt_L (by omega) (by simp)⟩
  · have h3 := L3_parts hn hp h.2 hL5; have := Nat.even_iff.not.mp he
    let η := mkP n [3, 2, 1] (p.parts.count 2 / 2) 4 (by simp) (by omega) (by simp; omega)
    have hηL : largestPart η = 4 := mkP_L (Or.inr ⟨by omega, rfl⟩) ⟨by simp, by omega⟩
    have hfe : fullEv η := mkP_fullEv hηL ⟨2, rfl⟩ fun t _ _ ↦ by
      rcases show t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega with rfl | rfl | rfl | rfl <;> simp; omega
    have hc2 : η.parts.count 2 = 1 := by
      change (([3, 2, 1] : Multiset ℕ) + replicate _ 4).count 2 = 1
      rw [count_add, count_replicate, ite_eq_right_iff.mpr (by omega), add_zero]; decide
    exact ⟨incL_od (by omega) (mkP_od ⟨2, rfl⟩ (by decide)), (fullEv_mex (by omega) hfe).2,
      η, mkP_od ⟨2, rfl⟩ (by decide), hfe, hηL, hc2, rfl⟩
  · have hnf : ¬ fullOd p := fun hf ↦ h ⟨hp, hf⟩
    exact ⟨incL_od (by omega) hp, (mex_incL_eq (by omega)
      (fun ho ↦ ((Nat.not_odd_iff_even.mpr hev) ho).elim) fun _ ↦ hnf).symm ▸ hev, hnf, rfl⟩
private lemma evenPair_maps {n : ℕ} (hn : 7 ≤ n) :
    Set.MapsTo (fun p ↦ (evenPair hn p).2) ↑((oddDistinct n).filter fun p ↦ Even p.mex)
      ↑((oddDistinct (n + 1)).filter fun p ↦ Even p.mex) := fun _ hp ↦ by
  simp only [Finset.mem_coe, Finset.mem_filter] at hp ⊢
  exact ⟨(evenPair_spec hn hp.1 hp.2).1, (evenPair_spec hn hp.1 hp.2).2.1⟩
private lemma evenPair_inj {n : ℕ} (hn : 7 ≤ n) :
    Set.InjOn (fun p ↦ (evenPair hn p).2) ↑((oddDistinct n).filter fun p ↦ Even p.mex) := by
  classical
  have hn1 : 1 ≤ n := by omega
  intro p hp q hq hpq; simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
  have hbr : (evenPair hn p).1 = (evenPair hn q).1 := by
    set w := (evenPair hn q).2; set P1 := 2 ≤ w.parts.count (largestPart w)
    set P2 := ∃ η : n.Partition, fullEv η ∧ w = incL hn1 η
    have hP1 : ∀ {η}, w = incL hn1 η → ¬ P1 := fun h hc ↦ not_incL_cnt hn1 hc h.symm
    have htag : ∀ r ∈ oddDistinct n, Even r.mex → (evenPair hn r).2 = w → (evenPair hn r).1 =
        if P1 then if largestPart w = 4 then .c3a else .c2
        else if P2 then if largestPart w = 5 then .c3b else .c1 else .d := by
      intro r hr her hrw; have hsr := (evenPair_spec hn hr her).2.2; rw [hrw] at hsr
      cases hbr : (evenPair hn r).1 <;> rw [hbr] at hsr
      · simp [hP1 hsr.2, show ¬ P2 from fun ⟨η, hfe, h⟩ ↦ (Nat.not_odd_iff_even.mpr her)
          (incL_inj hn1 (h.symm.trans hsr.2) ▸ (fullEv_mex hn1 hfe).1)]
      · rcases hsr with ⟨η, _, hfe, _, h⟩
        simp [hP1 h, show P2 from ⟨η, hfe, h⟩, show largestPart w ≠ 5 by rw [h, L_incL]; omega]
      · simp [show P1 from hsr.2, show largestPart w ≠ 4 by omega]
      · simp [show P1 from hsr.2, hsr.1]
      · rcases hsr with ⟨η, _, hfe, _, _, h⟩
        simp [hP1 h, show P2 from ⟨η, hfe, h⟩, show largestPart w = 5 by rw [h, L_incL]; omega]
    exact (htag p hp.1 hp.2 hpq).trans (htag q hq.1 hq.2 rfl).symm
  have hu3 : ∀ {a b : n.Partition}, a ∈ oddDistinct n → b ∈ oddDistinct n → fullOd a → fullOd b →
      ¬ 5 ≤ largestPart a → ¬ 5 ≤ largestPart b → a = b := fun {a b} ha hb hfa hfb hLa hLb ↦ by
    obtain ⟨hpa, hsa, _⟩ := L3_parts hn ha hfa hLa; obtain ⟨hpb, hsb, _⟩ := L3_parts hn hb hfb hLb
    exact Nat.Partition.ext (by rw [hpa, hpb, show a.parts.count 2 = b.parts.count 2 by omega])
  dsimp only [evenPair] at hpq hbr; split_ifs at hpq hbr <;> dsimp only at hpq
  · exact repP_L_inj (fun hL ↦ by simp [hL]) (by simp) (by simp) (by simp) (by simp)
      (incL_inj hn1 hpq)
  · exact repP_L_inj (fun hL ↦ by simp [hL]) (by simp) (by simp) (by simp) (by simp) hpq
  · exact hu3 hp.1 hq.1 ‹p ∈ _ ∧ _›.2 ‹q ∈ _ ∧ _›.2 ‹_› ‹_›
  · exact hu3 hp.1 hq.1 ‹p ∈ _ ∧ _›.2 ‹q ∈ _ ∧ _›.2 ‹_› ‹_›
  · exact incL_inj hn1 hpq

/-- Weak monotonicity of $a^e_{od}(n)$: $a^e_{od}(n) \le a^e_{od}(n + 1)$ for all $n \ge 7$. -/
theorem aEvenOd_le_succ {n : ℕ} (hn : 7 ≤ n) : aEvenOd n ≤ aEvenOd (n + 1) := by
  rw [aEvenOd_def, aEvenOd_def]
  exact Finset.card_le_card_of_injOn _ (evenPair_maps hn) (evenPair_inj hn)

/-- Strict monotonicity of $a^e_{od}(n)$: $a^e_{od}(n) < a^e_{od}(n + 1)$ for all $n \ge 11$
(sharp threshold for `\label{aeod}`). -/
theorem aEvenOd_lt_succ {n : ℕ} (hn : 11 ≤ n) : aEvenOd n < aEvenOd (n + 1) := by
  have hn7 : 7 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hchk : ∀ η : n.Partition, η ∈ oddDistinct n → fullEv η → largestPart η ≤ 4 →
      (largestPart η = 4 → 2 ≤ η.parts.count 2) → aEvenOd n < aEvenOd (n + 1) :=
    fun η hηo hηf hL4 hc2 ↦ by
      rw [aEvenOd_def, aEvenOd_def]
      refine card_lt_of_inj_witness (evenPair_maps hn7) (evenPair_inj hn7)
        (Finset.mem_filter.mpr ⟨incL_od hn1 hηo, (fullEv_mex hn1 hηf).2⟩) fun p hp hpw ↦ ?_
      have hpf := Finset.mem_filter.mp hp; have hsp := (evenPair_spec hn7 hpf.1 hpf.2).2.2
      rw [hpw] at hsp; cases hbp : (evenPair hn7 p).1 <;> rw [hbp] at hsp
      · exact (Nat.not_odd_iff_even.mpr hpf.2) (incL_inj hn1 hsp.2 ▸ (fullEv_mex hn1 hηf).1)
      · rcases hsp with ⟨_, _, _, hL6, heq⟩; have := incL_inj hn1 heq; subst this; omega
      · exact not_incL_cnt hn1 hsp.2 rfl
      · exact not_incL_cnt hn1 hsp.2 rfl
      · rcases hsp with ⟨_, _, _, hL4', hc2', heq⟩
        have := incL_inj hn1 heq; subst this; have := hc2 hL4'; omega
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · let η := mkP n [4, 3, 1] (k - 4) 2 (by simp) (by omega) (by simp [hk]; omega)
    have hηL : largestPart η = 4 := mkP_L (Or.inl (by simp)) ⟨by simp, by omega⟩
    refine hchk η (mkP_od ⟨1, rfl⟩ (by decide)) (mkP_fullEv hηL ⟨2, rfl⟩ fun t _ _ ↦ by
      rcases show t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega with rfl | rfl | rfl | rfl <;> simp; omega)
      (by omega) fun _ ↦ by
        change 2 ≤ (([4, 3, 1] : Multiset ℕ) + replicate (k - 4) 2).count 2
        rw [count_add, count_replicate_self]; omega
  · let η := mkP n [1] k 2 (by simp) (by omega) (by simp [hk]; omega)
    have hηL : largestPart η = 2 := mkP_L (Or.inr ⟨by omega, rfl⟩) ⟨by simp, by omega⟩
    exact hchk η (mkP_od ⟨1, rfl⟩ (by simp)) (mkP_fullEv hηL ⟨1, rfl⟩ fun t _ _ ↦ by
      rcases show t = 1 ∨ t = 2 by omega with rfl | rfl <;> simp; omega) (by omega) (by omega)

/-! ### 4. Small-Value Counterexamples to Stated Strictness Thresholds -/

private def IsOd (b n : ℕ) (l : List ℕ) : Prop :=
  l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x ∧ x ≤ b) ∧ (∀ x, Odd x → l.count x ≤ 1) ∧ l.sum = n
private def enumOd : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [] | _ + 1, 0, _ => [[]] | _ + 1, _ + 1, 0 => []
  | f + 1, n + 1, b + 1 =>
    (if b ≤ n then (enumOd f (n - b) (if (b + 1) % 2 = 1 then b else b + 1)).map ((b + 1) :: ·)
      else []) ++ enumOd f (n + 1) b
private lemma enumOd_ok : ∀ (f n b : ℕ), n + b < f →
    (enumOd f n b).Nodup ∧ ∀ l, l ∈ enumOd f n b ↔ IsOd b n l
  | 0, _, _, _ => by omega
  | _ + 1, 0, _, _ => ⟨by simp [enumOd], fun l ↦ by
      simp only [enumOd, List.mem_singleton, IsOd]
      exact ⟨fun h ↦ by subst h; simp, fun ⟨_, hle, _, hs⟩ ↦ by
        cases l with | nil => rfl | cons a _ => have := (hle a (by simp)).1; simp at hs; omega⟩⟩
  | _ + 1, _ + 1, 0, _ => ⟨by simp [enumOd], fun l ↦ by
      simp only [enumOd, List.not_mem_nil, false_iff, IsOd]; rintro ⟨_, hle, _, hs⟩
      cases l with | nil => simp at hs | cons a _ => have := hle a (by simp); omega⟩
  | f + 1, n + 1, b + 1, _ => by
    set b' := if (b + 1) % 2 = 1 then b else b + 1
    have ih2 := enumOd_ok f (n + 1) b (by omega)
    have ih1 : b ≤ n → _ := fun h ↦ enumOd_ok f (n - b) b' (by dsimp [b']; split_ifs <;> omega)
    have hL : ∀ l, l ∈ (if b ≤ n then (enumOd f (n - b) b').map ((b + 1) :: ·) else []) ↔
        b ≤ n ∧ ∃ t, t ∈ enumOd f (n - b) b' ∧ l = (b + 1) :: t := fun l ↦ by
      split_ifs with h <;> simp [h, eq_comm]
    refine ⟨List.nodup_append.mpr ⟨(by
        by_cases h : b ≤ n
        · rw [ite_eq_left_iff.mpr fun h' ↦ (h' h).elim]; exact (ih1 h).1.map List.cons_injective
        · rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim]; exact .nil),
      ih2.1, fun l₁ hl₁ _ hl₂ h ↦ by
        subst h; rcases (hL l₁).mp hl₁ with ⟨_, _, _, rfl⟩
        have := ((ih2.2 _).mp hl₂).2.1 (b + 1) (by simp); omega⟩, fun l ↦ ?_⟩
    rw [enumOd, List.mem_append, hL, ih2.2]; refine ⟨?_, ?_⟩
    · rintro (⟨hbn, t, ht, rfl⟩ | hr)
      · have hr := ((ih1 hbn).2 t).mp ht
        have hb1 : ∀ x ∈ t, x ≤ b + 1 := fun x hx ↦ by
          have := (hr.2.1 x hx).2; dsimp [b'] at this; split_ifs at this <;> omega
        refine ⟨List.pairwise_cons.mpr ⟨hb1, hr.1⟩, fun x hx ↦ (List.mem_cons.mp hx).elim
          (by omega) fun h ↦ ⟨(hr.2.1 x h).1, hb1 x h⟩, fun x ho ↦ ?_,
          by simp only [List.sum_cons, hr.2.2.2]; omega⟩
        by_cases hxb : x = b + 1
        · subst hxb; have hm := Nat.odd_iff.mp ho
          rw [List.count_cons_self, List.count_eq_zero.mpr fun h ↦ by
            have := (hr.2.1 _ h).2; simp [b', hm] at this]
        · rw [List.count_cons_of_ne (Ne.symm hxb)]; exact hr.2.2.1 x ho
      · exact ⟨hr.1, fun x hx ↦ ⟨(hr.2.1 x hx).1, Nat.le_succ_of_le (hr.2.1 x hx).2⟩, hr.2.2⟩
    · rintro ⟨hpw, hbd, hod, hs⟩; cases l with
      | nil => simp at hs
      | cons a t =>
        have hh := hbd a (by simp); have hpw' := List.pairwise_cons.mp hpw
        by_cases hab : a = b + 1
        · subst hab; have hbn : b ≤ n := by simp only [List.sum_cons] at hs; omega
          left; refine ⟨hbn, t, ((ih1 hbn).2 t).mpr ⟨hpw'.2, fun x hx ↦
              ⟨(hbd x (by simp [hx])).1, ?_⟩,
            fun x ho ↦ le_trans (by rw [List.count_cons]; omega) (hod x ho),
            by simp only [List.sum_cons] at hs; omega⟩, rfl⟩
          dsimp [b']; split_ifs with hm
          · have hc := hod (b + 1) (Nat.odd_iff.mpr hm); rw [List.count_cons_self] at hc
            have : x ≠ b + 1 := fun h ↦ by have := List.count_pos_iff.mpr (h ▸ hx); omega
            have := hpw'.1 x hx; omega
          · exact hpw'.1 x hx
        · right; refine ⟨hpw, fun x hx ↦ ⟨(hbd x hx).1, ?_⟩, hod, hs⟩
          exact (List.mem_cons.mp hx).elim (by omega) fun hxt ↦ by have := hpw'.1 x hxt; omega
private def mexL (l : List ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => k | f + 1 => if k ∈ l then mexL l (k + 1) f else k
private lemma mexL_eq {n : ℕ} {p : n.Partition} {l : List ℕ} (hl : (l : Multiset ℕ) = p.parts) :
    ∀ (f k : ℕ), 1 ≤ k → (∀ t, 1 ≤ t → t < k → t ∈ p.parts) → p.mex < k + f → mexL l k f = p.mex
  | 0, _, _, hall, _ =>
    ((mex_eq_iff_mem.mp rfl).2.1 (hall p.mex (mex_eq_iff_mem.mp rfl).1 (by omega))).elim
  | f + 1, k, _, hall, _ => by
    rw [mexL]; have hm : k ∈ l ↔ k ∈ p.parts := by rw [← hl, mem_coe]
    split_ifs with hkl
    · exact mexL_eq hl f (k + 1) (by omega)
        (fun t ht1 _ ↦ if h : t = k then h ▸ hm.mp hkl else hall t ht1 (by omega)) (by omega)
    · exact (mex_eq_iff_mem.mpr ⟨by omega, mt hm.mpr hkl, fun t _ ↦ hall t (by omega)⟩).symm
private lemma card_od_eval {n c : ℕ} (P : ℕ → Bool) {Q : ℕ → Prop} [DecidablePred Q]
    (hPQ : ∀ k, Q k ↔ P k = true)
    (hc : ((enumOd (2 * n + 1) n n).filter fun l ↦ P (mexL l 1 (n + 2))).length = c) :
    ((oddDistinct n).filter fun p ↦ Q p.mex).card = c := by
  have hs := enumOd_ok (2 * n + 1) n n (by omega)
  rw [← hc, ← List.toFinset_card_of_nodup (hs.1.filter _)]
  have hbd : ∀ q : n.Partition, q.mex < 1 + (n + 2) := fun q ↦ by
    have := mex_le_L_succ q
    have : largestPart q ≤ n := largestPart_le_iff.mpr fun _ hx ↦ Nat.Partition.le_of_mem_parts hx
    omega
  refine Finset.card_bij (fun p _ ↦ p.parts.sort (· ≥ ·)) (fun p hp ↦ ?_)
    (fun p _ q _ h ↦ Nat.Partition.ext (by rw [← sort_eq p.parts (· ≥ ·),
      ← sort_eq q.parts (· ≥ ·), h])) (fun l hl ↦ ?_)
  · simp only [Finset.mem_filter, mem_oddDistinct_iff_forall] at hp
    rw [List.mem_toFinset, List.mem_filter]
    have hst : ((p.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = p.parts := sort_eq p.parts (· ≥ ·)
    exact ⟨(hs.2 _).mpr ⟨pairwise_sort _ _, fun x hx ↦
        ⟨p.parts_pos (hst ▸ mem_coe.mpr hx), Nat.Partition.le_of_mem_parts (hst ▸ mem_coe.mpr hx)⟩,
        fun x ho ↦ by rw [← coe_count, hst]; exact hp.1 x ho, by rw [← sum_coe, hst, p.parts_sum]⟩,
      mexL_eq hst (n + 2) 1 le_rfl (fun _ _ _ ↦ by omega) (hbd p) ▸ (hPQ _).mp hp.2⟩
  · rw [List.mem_toFinset, List.mem_filter] at hl; have hm := (hs.2 l).mp hl.1
    let p : n.Partition := ⟨l, fun hx ↦ (hm.2.1 _ (mem_coe.mp hx)).1, by rw [sum_coe, hm.2.2.2]⟩
    refine ⟨p, Finset.mem_filter.mpr ⟨mem_oddDistinct_iff_forall.mpr fun x ho ↦ by
        simpa [p, coe_count] using hm.2.2.1 x ho,
        (hPQ _).mpr (mexL_eq (p := p) rfl (n + 2) 1 le_rfl (fun _ _ _ ↦ by omega) (hbd p) ▸ hl.2)⟩,
      (coe_eq_coe.mp (sort_eq p.parts (· ≥ ·))).eq_of_pairwise
        (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) (pairwise_sort _ _) hm.1⟩
private lemma aOddOd_eq_of {n c : ℕ}
    (hc : ((enumOd (2 * n + 1) n n).filter fun l ↦ mexL l 1 (n + 2) % 2 == 1).length = c) :
    aOddOd n = c := by
  rw [aOddOd_def]; exact card_od_eval (· % 2 == 1) (fun _ ↦ by simp [Nat.odd_iff]) hc
private lemma aEvenOd_eq_of {n c : ℕ}
    (hc : ((enumOd (2 * n + 1) n n).filter fun l ↦ mexL l 1 (n + 2) % 2 == 0).length = c) :
    aEvenOd n = c := by
  rw [aEvenOd_def]; exact card_od_eval (· % 2 == 0) (fun _ ↦ by simp [Nat.even_iff]) hc

/-- Counterexample showing strict inequality in `\label{aood}` fails at $n = 3$:
$a^o_{od}(3) = a^o_{od}(4) = 2$. -/
theorem aOddOd_three_eq_four : aOddOd 3 = aOddOd 4 :=
  (aOddOd_eq_of (c := 2) (by decide)).trans (aOddOd_eq_of (c := 2) (by decide)).symm

/-- Counterexample showing strict inequality in `\label{aood}` fails at $n = 5$:
$a^o_{od}(5) = a^o_{od}(6) = 3$. -/
theorem aOddOd_five_eq_six : aOddOd 5 = aOddOd 6 :=
  (aOddOd_eq_of (c := 3) (by decide)).trans (aOddOd_eq_of (c := 3) (by decide)).symm

/-- Counterexample showing strict inequality in `\label{aeod}` fails at $n = 8$:
$a^e_{od}(8) = a^e_{od}(9) = 3$. -/
theorem aEvenOd_eight_eq_nine : aEvenOd 8 = aEvenOd 9 :=
  (aEvenOd_eq_of (c := 3) (by decide)).trans (aEvenOd_eq_of (c := 3) (by decide)).symm

/-- Counterexample showing strict inequality in `\label{aeod}` fails at $n = 10$:
$a^e_{od}(10) = a^e_{od}(11) = 4$. -/
theorem aEvenOd_ten_eq_eleven : aEvenOd 10 = aEvenOd 11 :=
  (aEvenOd_eq_of (c := 4) (by decide)).trans (aEvenOd_eq_of (c := 4) (by decide)).symm

/-! ### 5. Strict Monotonicity of `sigmaOdMoex` (Theorem `\label{increasing}`) -/

private def fullMoex {n : ℕ} (p : n.Partition) : Prop :=
  Odd (largestPart p) ∧ ∀ j, 2 * j + 1 ≤ largestPart p → 2 * j + 1 ∈ p.parts
private lemma fullMoex_k {n : ℕ} (hn : 4 ≤ n) {p : n.Partition} (hp : p ∈ oddDistinct n)
    (hf : fullMoex p) : 2 ≤ (largestPart p + 1) / 2 ∧
      largestPart p = 2 * ((largestPart p + 1) / 2) - 1 := by
  have := two_le_L (by omega) hp; rcases hf.1 with ⟨r, hr⟩; omega
private lemma moex_le_incL {n : ℕ} (hn : 1 ≤ n) {p : n.Partition} (hnf : ¬ fullMoex p) :
    moex p ≤ moex (incL hn p) := by
  rcases odd_moex p with ⟨k, hk⟩; have hs := moex_eq_iff.mp hk
  have := two_mul_lt_moex_iff.mpr fun j hj ↦ by
    have hm := hs.2 j hj; have := le_largestPart hm
    exact if hlt : 2 * j + 1 < largestPart p then (mem_incL_lt hn hlt).mpr hm
      else (hnf ⟨⟨j, by omega⟩, fun j' _ ↦ hs.2 j' (by omega)⟩).elim
  omega
private lemma moex_eq_incL_add_two {n : ℕ} (hn : 1 ≤ n) {p : n.Partition} (hp : p ∈ oddDistinct n)
    (hf : fullMoex p) : moex p = moex (incL hn p) + 2 := by
  rcases hf.1 with ⟨r, hr⟩
  have hmp : moex p = 2 * (r + 1) + 1 := moex_eq_iff.mpr
    ⟨fun h ↦ by have := le_largestPart h; omega, fun j _ ↦ hf.2 j (by omega)⟩
  have hmq : moex (incL hn p) = 2 * r + 1 := moex_eq_iff.mpr ⟨fun hm ↦ by
    rw [← hr, incL_parts, mem_cons] at hm
    exact notMem_erase_of_odd hp hf.1 (hm.resolve_left (by omega)),
    fun j _ ↦ (mem_incL_lt hn (by omega)).mpr (hf.2 j (by omega))⟩
  omega
private def oddR (k : ℕ) : Multiset ℕ := (range k).map fun j ↦ 2 * j + 1
private lemma oddR_sum : ∀ k, (oddR k).sum = k ^ 2
  | 0 => by simp [oddR]
  | k + 1 => by
      have ih := oddR_sum k
      simp only [oddR, range_succ, map_cons, Multiset.sum_cons] at ih ⊢
      linarith [ih]
private lemma filter_od_ev (s : Multiset ℕ) : s.filter Odd + s.filter Even = s := by
  classical have h := Multiset.filter_add_not Odd s
  rwa [Multiset.filter_congr (q := Even) fun _ _ ↦ Nat.not_odd_iff_even] at h
private lemma filter_od_eq {n k : ℕ} {p : n.Partition} (hp : p ∈ oddDistinct n) (hf : fullMoex p)
    (hL : largestPart p = 2 * k - 1) (hk : 1 ≤ k) : p.parts.filter Odd = oddR k := by
  classical
  refine (Multiset.Nodup.ext (nodup_iff_count_le_one.mpr fun x ↦ by
      rw [count_filter]; split_ifs with h; · exact (mem_oddDistinct_iff_forall.mp hp) x h
      omega) ((nodup_range k).map fun _ _ h ↦ by omega)).mpr fun x ↦ ?_
  simp only [Multiset.mem_filter, Multiset.mem_map, mem_range]
  exact ⟨fun ⟨hx, j, hj⟩ ↦ ⟨j, by have := le_largestPart hx; omega, hj.symm⟩,
    fun ⟨j, hj, hx⟩ ↦ ⟨hx ▸ hf.2 j (by omega), ⟨j, hx.symm⟩⟩⟩
private def oddBlk : ℕ → Multiset ℕ
  | 2 => ([2, 2, 1] : Multiset ℕ) | 3 => ([4, 3, 2, 1] : Multiset ℕ)
  | k + 4 => (2 * k + 6) ::ₘ (2 * k + 6) ::ₘ oddBlk (k + 2) | _ => 0
private lemma oddBlk_props : ∀ {k : ℕ}, 2 ≤ k →
    (∀ x ∈ oddBlk k, 0 < x ∧ x ≤ 2 * k - 2) ∧ (oddBlk k).sum = k ^ 2 + 1 ∧
    (∀ x, Odd x → (oddBlk k).count x ≤ 1) ∧ 1 ∈ oddBlk k ∧
    2 * k - 2 ∈ oddBlk k ∧ (2 ≤ (oddBlk k).count (2 * k - 2) ∨ 2 * k - 3 ∈ oddBlk k)
  | 2, _ => ⟨by decide, by decide, fun _ ↦ coe_od (by decide), by decide, by decide,
      Or.inl (by decide)⟩
  | 3, _ => ⟨by decide, by decide, fun _ ↦ coe_od (by decide), by decide, by decide,
      Or.inr (by decide)⟩
  | k + 4, _ => by
    have ih := oddBlk_props (k := k + 2) (by omega)
    have htop : 2 * (k + 4) - 2 = 2 * k + 6 := by omega
    refine ⟨fun x hx ↦ (mem_cons.mp hx).elim (by omega) fun h1 ↦ (mem_cons.mp h1).elim
        (by omega) fun h2 ↦ ⟨(ih.1 x h2).1, by have := (ih.1 x h2).2; omega⟩,
      by simp only [oddBlk, Multiset.sum_cons, ih.2.1]; ring, fun x ho ↦ by
        have hne : x ≠ 2 * k + 6 := fun h ↦ Nat.not_odd_iff_even.mpr ⟨k + 3, by omega⟩ (h ▸ ho)
        rw [oddBlk, count_cons_of_ne hne, count_cons_of_ne hne]; exact ih.2.2.1 x ho,
      mem_cons_of_mem (mem_cons_of_mem ih.2.2.2.1),
      by rw [htop, oddBlk]; exact mem_cons_self _ _,
      Or.inl (by rw [htop, oddBlk, count_cons_self, count_cons_self]; omega)⟩
private def mShift {n : ℕ} (hn : 4 ≤ n) (p : n.Partition) (hp : p ∈ oddDistinct n)
    (hf : fullMoex p) : (n + 1).Partition :=
  let k := (largestPart p + 1) / 2; have hk := fullMoex_k hn hp hf; have hb := oddBlk_props hk.1
  ⟨p.parts.filter Even + oddBlk k, fun hx ↦ (mem_add.mp hx).elim
      (fun h ↦ p.parts_pos (mem_of_mem_filter h)) fun h ↦ (hb.1 _ h).1,
    by have hs := congrArg Multiset.sum (filter_od_ev p.parts)
       rw [sum_add, filter_od_eq hp hf hk.2 (by omega), oddR_sum, p.parts_sum] at hs
       rw [sum_add, hb.2.1]; omega⟩
private lemma mShift_props {n : ℕ} (hn : 4 ≤ n) {p : n.Partition} (hp : p ∈ oddDistinct n)
    (hf : fullMoex p) : let w := mShift hn p hp hf
    w ∈ oddDistinct (n + 1) ∧ largestPart w + 1 = largestPart p ∧ 3 ≤ moex w ∧ 1 ∈ w.parts ∧
      ∀ q ∈ oddDistinct n, incL (by omega : 1 ≤ n) q ≠ w := by
  intro w; have hk := fullMoex_k hn hp hf; have hb := oddBlk_props hk.1
  have hw : w.parts = p.parts.filter Even + oddBlk ((largestPart p + 1) / 2) := rfl
  have hwL : largestPart w = 2 * ((largestPart p + 1) / 2) - 2 := L_eq
    (by rw [hw]; exact mem_add.mpr (Or.inr hb.2.2.2.2.1)) fun x hx ↦ by
      rw [hw] at hx; rcases mem_add.mp hx with h1 | h2
      · have := le_largestPart (mem_of_mem_filter h1)
        rcases (Multiset.mem_filter.mp h1).2 with ⟨m, hm⟩; omega
      · exact (hb.1 x h2).2
  have h1w : 1 ∈ w.parts := by rw [hw]; exact mem_add.mpr (Or.inr hb.2.2.2.1)
  refine ⟨mem_oddDistinct_iff_forall.mpr fun x ho ↦ by
      rw [hw, count_add, count_filter,
        ite_eq_right_iff.mpr fun h ↦ (Nat.not_even_iff_odd.mpr ho h).elim, zero_add]
      exact hb.2.2.1 x ho, by omega, by
    have : moex w ≠ 1 := fun h ↦ moex_notMem w (h.symm ▸ h1w)
    rcases odd_moex w with ⟨m, hm⟩; omega, h1w, fun q hq ↦ hb.2.2.2.2.2.elim
    (fun hcnt ↦ not_incL_cnt (by omega) (by rw [hwL, hw, count_add]; omega))
    fun hpred ↦ not_incL_pred (by omega) (hwL ▸ ⟨(largestPart p + 1) / 2 - 1, by omega⟩)
      (by rw [hwL, hw]; exact mem_add.mpr (Or.inr (by
        rwa [show 2 * ((largestPart p + 1) / 2) - 2 - 1 =
          2 * ((largestPart p + 1) / 2) - 3 by omega]))) hq⟩
private lemma mShift_inj {n : ℕ} (hn : 4 ≤ n) {p q : n.Partition} (hp : p ∈ oddDistinct n)
    (hq : q ∈ oddDistinct n) (hfp : fullMoex p) (hfq : fullMoex q)
    (heq : mShift hn p hp hfp = mShift hn q hq hfq) : p = q := by
  have hL1 := (mShift_props hn hp hfp).2.1; have hL2 := (mShift_props hn hq hfq).2.1
  have hL : largestPart p = largestPart q := by have := congrArg largestPart heq; omega
  have hp' : p.parts.filter Even + oddBlk ((largestPart q + 1) / 2) =
      q.parts.filter Even + oddBlk ((largestPart q + 1) / 2) := by
    have := congrArg Nat.Partition.parts heq; simp only [mShift, hL] at this; exact this
  have hkq := fullMoex_k hn hq hfq
  exact Nat.Partition.ext (by rw [← filter_od_ev p.parts, ← filter_od_ev q.parts,
    filter_od_eq hp hfp (hL.trans hkq.2) (by omega),
    filter_od_eq hq hfq hkq.2 (by omega), add_right_cancel hp'])

/-- Strict monotonicity of $\sigma_{od}\mathrm{moex}(n)$:
$\sigma_{od}\mathrm{moex}(n) < \sigma_{od}\mathrm{moex}(n + 1)$ for all $n \ge 4$
(Theorem `\label{increasing}`). -/
theorem sigmaOdMoex_lt_succ {n : ℕ} (hn : 4 ≤ n) : sigmaOdMoex n < sigmaOdMoex (n + 1) := by
  classical
  have hn1 : 1 ≤ n := by omega
  rw [sigmaOdMoex_def, sigmaOdMoex_def]
  set Q1 := (oddDistinct n).filter fullMoex; set I := (oddDistinct n).image (incL hn1)
  have hbound : ∑ p ∈ oddDistinct n, moex p ≤ (∑ w ∈ I, moex w) + 2 * Q1.card := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ incL_inj hn1 h,
      ← Finset.sum_filter_add_sum_filter_not (oddDistinct n) fullMoex moex,
      ← Finset.sum_filter_add_sum_filter_not (oddDistinct n) fullMoex (fun p ↦ moex (incL hn1 p))]
    have h1 : ∑ p ∈ Q1, moex p = (∑ p ∈ Q1, moex (incL hn1 p)) + 2 * Q1.card := by
      rw [Finset.sum_congr rfl fun p hp ↦ moex_eq_incL_add_two hn1
        (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2, Finset.sum_add_distrib,
        Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 := Finset.sum_le_sum fun p (hp : p ∈ (oddDistinct n).filter (fun p ↦ ¬ fullMoex p)) ↦
      moex_le_incL hn1 (Finset.mem_filter.mp hp).2
    change (∑ p ∈ Q1, moex p) + _ ≤ ((∑ p ∈ Q1, moex (incL hn1 p)) + _) + 2 * Q1.card; omega
  let fY : {p // p ∈ Q1} → (n + 1).Partition := fun x ↦
    mShift hn x.1 (Finset.mem_filter.mp x.2).1 (Finset.mem_filter.mp x.2).2
  have hfP := fun x : {p // p ∈ Q1} ↦
    mShift_props hn (Finset.mem_filter.mp x.2).1 (Finset.mem_filter.mp x.2).2
  set Y := Q1.attach.image fY
  have hIY_sub : I ∪ Y ⊆ oddDistinct (n + 1) := Finset.union_subset
    (Finset.image_subset_iff.mpr fun _ hp ↦ incL_od hn1 hp)
    (Finset.image_subset_iff.mpr fun x _ ↦ (hfP x).1)
  have hIY_sum : ∑ w ∈ I ∪ Y, moex w = (∑ w ∈ I, moex w) + ∑ w ∈ Y, moex w :=
    Finset.sum_union (Finset.disjoint_left.mpr fun _ hwI hwY ↦ by
      rcases Finset.mem_image.mp hwI with ⟨q, hq, rfl⟩
      rcases Finset.mem_image.mp hwY with ⟨x, _, hxw⟩; exact (hfP x).2.2.2.2 q hq hxw.symm)
  have hY_sum : 3 * Q1.card ≤ ∑ w ∈ Y, moex w := by
    have h := Finset.card_nsmul_le_sum Y moex 3 fun _ hw ↦ by
      rcases Finset.mem_image.mp hw with ⟨x, _, rfl⟩; exact (hfP x).2.2.1
    rwa [Finset.card_image_of_injective _ (fun _ _ h' ↦ Subtype.ext (mShift_inj hn _ _ _ _ h')),
      Finset.card_attach, smul_eq_mul, mul_comm] at h
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · let p0 := mkP n [3, 1] (k - 2) 2 (by simp) (by omega) (by simp [hk]; omega)
    have hp0L : largestPart p0 = 3 := mkP_L (Or.inl (by simp)) ⟨by simp, by omega⟩
    have hQ1 : 1 ≤ Q1.card := Finset.card_pos.mpr ⟨p0, Finset.mem_filter.mpr
      ⟨mkP_od ⟨1, rfl⟩ (by decide), hp0L ▸ ⟨1, rfl⟩, fun j hj ↦ by
        rw [hp0L] at hj; rcases show j = 0 ∨ j = 1 by omega with rfl | rfl <;> simp [p0, mkP]⟩⟩
    have htot := Finset.sum_le_sum_of_subset (f := moex) hIY_sub; rw [hIY_sum] at htot; omega
  · let w0 := mkP (n + 1) [] (k + 1) 2 (by simp) (by omega) (by simp [hk]; omega)
    have hw0_not : w0 ∉ I ∪ Y := Finset.notMem_union.mpr ⟨fun hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨_, _, hqw⟩
      exact not_incL_cnt hn1 (mkP_cnt_L (by omega) (by simp)) hqw, fun hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨x, _, hxw⟩
      have h1 : 1 ∈ (fY x).parts := (hfP x).2.2.2.1; rw [hxw] at h1
      simp only [w0, mkP, mem_add, mem_coe, List.not_mem_nil, false_or, mem_replicate] at h1; omega⟩
    have hw0_od : w0 ∈ oddDistinct (n + 1) := mkP_od ⟨1, rfl⟩ (by simp)
    have htot := Finset.sum_le_sum_of_subset (f := moex)
      (Finset.insert_subset_iff.mpr ⟨hw0_od, hIY_sub⟩)
    rw [Finset.sum_insert hw0_not, hIY_sum] at htot; have := moex_pos w0; omega

end Papers.arxiv_2603_13915
