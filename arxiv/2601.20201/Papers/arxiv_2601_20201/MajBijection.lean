module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaimei Huang, Yongzhou Wen, Sherry H. F.
   Yan, "Further refinements of Euler-Mahonian statistics for multipermutations",
   arXiv:2601.20201 (v1), https://arxiv.org/abs/2601.20201. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20201.MajSteps

/-!
# The $\Phi^{\mathrm{maj}}_{g, \ell}$ Partition-Insertion Bijection and Fiberwise Generating Sum

Establishes the diagonal partition bounds, injectivity, bundled equivalence, and fiberwise
generating-sum recurrence for the iterative insertion map
$\Phi^{\mathrm{maj}}_{g, \ell} : \mathfrak{S}_{M'} \times \mathcal{P}(k_n, m') \to \mathfrak{S}_M$
in Lean with standard Lean axioms:

1. **Diagonal partition threshold bounds**:
   `partDiagCond_phiMaj_snoc` proving $\lambda_{t - s} \ge t + \delta_\ell + \gamma_g \ge
   \lambda_{t - s + 1}$ where $s = g\mathrm{des}_\ell(w)$ and
   $t = g\mathrm{des}_\ell(\Phi^{\mathrm{maj}}_{g, \ell}(w, \lambda))$.
2. **Injectivity and bundled equivalences**:
   `phiMaj_injective_aux`, `phiMajSnocEquiv`, and `phiMajEquiv` establishing the bijection
   $\mathfrak{S}_{M'} \times \mathcal{P}(k_n, m') \simeq \mathfrak{S}_M$ together with weight
   additivity `gMaj_phiMajEquiv`, descent monotonicity `gDes_le_gDes_phiMajEquiv`, diagonal
   bounds `partDiagCond_phiMajEquiv`, and diagonal characterization `gDes_phiMajEquiv_eq_iff`.
3. **Fiberwise generating-sum decomposition**:
   `sum_pow_gMaj_filter_gDes_eq` decomposing $\sum_{u \in \mathfrak{S}_M,\, g\mathrm{des}_\ell(u)
   = t} q^{g\mathrm{maj}_\ell(u)}$ over $s \le t$ into products of lower-alphabet fiber sums and
   diagonal-constrained partition sums.

## Main declarations

- `Papers.arxiv_2601_20201.partDiagCond_phiMaj_snoc`: diagonal partition threshold inequalities
  on `Fin.snoc k' a`.
- `Papers.arxiv_2601_20201.phiMajSnocEquiv`, `Papers.arxiv_2601_20201.phiMajEquiv`: bundled
  bijections on `Fin.snoc k' a` and on `k : Fin n → ℕ`.
- `Papers.arxiv_2601_20201.gMaj_phiMajEquiv`,
  `Papers.arxiv_2601_20201.gDes_le_gDes_phiMajEquiv`,
  `Papers.arxiv_2601_20201.partDiagCond_phiMajEquiv`,
  `Papers.arxiv_2601_20201.gDes_phiMajEquiv_eq_iff`: statistic and diagonal threshold
  invariants of `phiMajEquiv`.
- `Papers.arxiv_2601_20201.sum_pow_gMaj_filter_gDes_eq`: fiberwise univariate generating-sum
  identity along `gDes g l`.

## Source correspondence

Source: `den1.31.tex` (`arXiv:2601.20201v1`), Section 2 Theorem 2.2
(lines 594–603), fiberwise proofs (lines 658–663 and 679–690), and Subsection 2.3 (lines
2067–2108):
- Lines 2067–2102 (Lemma 2.15): `partDiagCond_phiMaj_snoc`.
- Lines 594–603 & 2106–2108 (Theorem 2.2): `phiMajSnocEquiv`, `phiMajSnocEquiv_apply_coe`,
  `phiMajEquiv`,
  `phiMajEquiv_apply_coe`, `gMaj_phiMajEquiv`, `gDes_le_gDes_phiMajEquiv`,
  `partDiagCond_phiMajEquiv`, `thresh_le_part_phiMajEquiv`, `part_le_thresh_phiMajEquiv`,
  `gDes_phiMajEquiv_eq_iff`.
- Lines 658–663 & 679–690 (fiberwise generating-sum expansion): `sum_pow_gMaj_filter_gDes_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_20201

/-! ### 1. Diagonal Partition Threshold Bounds -/

section DiagonalBounds

/-- Diagonal partition threshold bounds for $\Phi^{\mathrm{maj}}_{g, \ell}$: if
$s = g\mathrm{des}_\ell(w)$ and $t = g\mathrm{des}_\ell(\Phi^{\mathrm{maj}}_{g, \ell}(w,
\lambda))$, then $\lambda_{t - s} \ge t + \delta_\ell + \gamma_g \ge \lambda_{t - s + 1}$. -/
theorem partDiagCond_phiMaj_snoc {n₀ a g l : ℕ} {k' : Fin n₀ → ℕ} {w : List ℕ}
    (hg : 1 ≤ g) (hgl : g + l ≤ n₀ + 1) (hw : w ∈ multiPerms k') {lam : Fin a → ℕ}
    (hlam : lam ∈ boundedPartitions a (multSum k')) :
    let w' := phiMaj (n₀ + 1) (multSum k') g l w lam
    PartDiagCond lam (gDes g l w' - gDes g l w)
      (gDes g l w' + deltaSum (Fin.snoc k' a) l + gammaSum (Fin.snoc k' a) g) := by
  dsimp only
  rw [Nat.add_assoc]
  set n := n₀ + 1
  set m' := multSum k'
  set t := gDes g l (phiMaj n m' g l w lam)
  set s := gDes g l w
  set κ := deltaSum (Fin.snoc k' a) l + gammaSum (Fin.snoc k' a) g
  have hanti : Antitone lam := (mem_boundedPartitions_iff.mp hlam).1
  let lbl : ℕ → ℕ := fun b ↦ phiMajChosenLabel n m' g l b w lam
  let wbFn : ℕ → List ℕ := fun b ↦ phiMajWord n m' g l b w lam
  let ybFn : ℕ → ℕ := fun b ↦ phiMajY n m' g l b w lam
  have hperm : ((List.finRange a).map fun i : Fin a ↦ lbl i.1).Perm (List.ofFn lam) :=
    perm_map_phiMajChosenLabel_ofFn (g := g) (l := l) hw hlam
  have hS_card (b : ℕ) (hb : b ≤ a) :
      (majSpecialSet n g l (wbFn b)).card = gDes g l (wbFn b) + κ := by
    have := card_majSpecialSet_snoc (g := g) (l := l) a hgl
      (phiMajWord_mem_multiPerms (g := g) (l := l) hw hlam hb)
    change (majSpecialSet n g l (wbFn b)).card = gDes g l (wbFn b) +
      deltaSum (Fin.snoc k' a) l + gammaSum (Fin.snoc k' a) g at this
    omega
  let incSet : Finset (Fin a) := Finset.univ.filter fun b : Fin a ↦
    (majSpecialSet n g l (wbFn b.1)).card < lbl b.1
  have hinc_step (b : Fin a) :
      gDes g l (wbFn (b.1 + 1)) = gDes g l (wbFn b.1) + if b ∈ incSet then 1 else 0 := by
    change gDes g l (phiMajWord n m' g l (b.1 + 1) w lam) =
      gDes g l (wbFn b.1) + if b ∈ incSet then 1 else 0
    rw [gDes_phiMajWord_succ hg hgl hw hlam b.2]
    change (if lbl b.1 ≤ (majSpecialSet n g l (wbFn b.1)).card then
        gDes g l (wbFn b.1) else gDes g l (wbFn b.1) + 1) = _
    simp only [incSet, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> omega
  have hcard_inc : incSet.card = t - s := by
    have hsum : ∀ m, m ≤ a →
        gDes g l (wbFn m) =
          s + (Finset.univ.filter fun b : Fin a ↦ b.1 < m ∧ b ∈ incSet).card := by
      intro m
      induction m with
      | zero => intro _; simp [wbFn, phiMajWord_zero, s]
      | succ m ih =>
        intro hm
        have hm' : m < a := by omega
        rw [hinc_step ⟨m, hm'⟩, ih (by omega), Nat.add_assoc]
        congr 1
        have hflt : (Finset.univ.filter fun b : Fin a ↦ b.1 < m + 1 ∧ b ∈ incSet) =
            (Finset.univ.filter fun b : Fin a ↦ b.1 < m ∧ b ∈ incSet) ∪
              if ⟨m, hm'⟩ ∈ incSet then {⟨m, hm'⟩} else ∅ := by
          ext b; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hmem : ⟨m, hm'⟩ ∈ incSet
          · simp only [hmem, ite_true, Finset.mem_singleton]
            exact ⟨fun ⟨hlt, hb⟩ ↦
                (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim (fun h ↦ Or.inl ⟨h, hb⟩)
                  (fun h ↦ Or.inr (Fin.ext h)),
              fun h ↦ h.elim (fun ⟨hlt, hb⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hb⟩)
                (fun heq ↦ ⟨heq ▸ Nat.lt_succ_self m, heq ▸ hmem⟩)⟩
          · simp only [hmem, ite_false, Finset.notMem_empty, or_false]
            refine ⟨fun ⟨hlt, hb⟩ ↦ ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) ?_, hb⟩,
              fun ⟨hlt, hb⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hb⟩⟩
            intro heq; exact hmem ((Fin.ext heq : b = ⟨m, hm'⟩) ▸ hb)
        rw [hflt, Finset.card_union_of_disjoint]
        · split_ifs <;> simp
        · rw [Finset.disjoint_left]; intro b hb1 hb2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb1
          split_ifs at hb2
          · rw [Finset.mem_singleton] at hb2; subst hb2; dsimp at hb1; omega
          · simp at hb2
    have ha := hsum a le_rfl
    have hflt_a : (Finset.univ.filter fun b : Fin a ↦ b.1 < a ∧ b ∈ incSet) = incSet := by
      ext b; simp
    rw [hflt_a] at ha
    change t = s + incSet.card at ha; omega
  have hge_inc : ∀ b ∈ incSet, t + κ ≤ lbl b.1 := by
    have hanti_inc : ∀ b₁ b₂ : Fin a, b₁ ∈ incSet → b₂ ∈ incSet → b₁.1 < b₂.1 →
        lbl b₂.1 ≤ lbl b₁.1 := by
      intro b₁ b₂ hb1 _ h12
      have hb1_gt : (majSpecialSet n g l (wbFn b₁.1)).card < lbl b₁.1 :=
        (Finset.mem_filter.mp hb1).2
      have hwb1 := phiMajWord_mem_multiPerms (g := g) (l := l) hw hlam b₁.2.le
      have hyb1 := phiMajY_bounds (g := g) (l := l) hw hlam b₁.2
      have hrem_sub : phiMajRem n m' g l b₂.1 w lam ≤ phiMajRem n m' g l b₁.1 w lam := by
        have hstep : ∀ d : ℕ, b₁.1 + d ≤ a →
            phiMajRem n m' g l (b₁.1 + d) w lam ≤ phiMajRem n m' g l b₁.1 w lam := by
          intro d
          induction d with
          | zero => intro _; exact le_rfl
          | succ d ih =>
            intro hd
            rw [← Nat.add_assoc, phiMajRem_succ]
            exact (Multiset.erase_le _ _).trans (ih (by omega))
        simpa [Nat.add_sub_cancel' h12.le] using hstep (b₂.1 - b₁.1) (by omega)
      have hmem_b1 : lbl b₂.1 ∈ phiMajRem n m' g l b₁.1 w lam :=
        Multiset.mem_of_le hrem_sub (phiMajChosenLabel_mem_rem hw hlam b₂.2)
      have hpre : ∃ r ∈ Finset.Icc 1 (m' + 1), gMajLabel n m' g l (wbFn b₁.1) r = lbl b₂.1 := by
        have hsub_rem := phiMajRem_le_of_mem_boundedPartitions hlam n g l b₁.1 w _ hmem_b1
        rw [← image_Icc_gMajLabel
          (length_unstarredLetterPos_of_mem_multiPerms hwb1).le] at hsub_rem
        exact Finset.mem_image.mp hsub_rem
      obtain ⟨r, hrI, hr_eq⟩ := hpre
      obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hrI
      have hry : r ≤ ybFn b₁.1 := phiMajY_ge_of_mem_rem hw hlam b₁.2 hr1 hr2
        (hr_eq.symm ▸ hmem_b1)
      exact hr_eq ▸ gMajLabel_ge_on_Icc_of_card_lt hg hgl hwb1 hyb1.1 hyb1.2 hb1_gt
        (Finset.mem_Icc.mpr ⟨hr1, hry⟩)
    intro b hb
    have hmax : ∃ b_max ∈ incSet, ∀ c ∈ incSet, c.1 ≤ b_max.1 := by
      have hne : incSet.Nonempty := ⟨b, hb⟩
      obtain ⟨b_max, hb_max, hsup⟩ := Finset.exists_mem_eq_sup incSet hne Fin.val
      refine ⟨b_max, hb_max, fun c hc ↦ ?_⟩
      rw [← hsup]; exact Finset.le_sup (f := Fin.val) hc
    obtain ⟨b_max, hb_max, hb_ge⟩ := hmax
    have ht_eq_succ : gDes g l (wbFn (b_max.1 + 1)) = t := by
      have hmono : ∀ m, b_max.1 + 1 ≤ m → m ≤ a →
          gDes g l (wbFn m) = gDes g l (wbFn (b_max.1 + 1)) := by
        intro m
        induction m with
        | zero => intro hle; omega
        | succ m ih =>
          intro hle hm
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact congrArg (gDes g l ∘ wbFn) heq.symm
          · have hm_not : ⟨m, by omega⟩ ∉ incSet := fun hm_in ↦ by
              have := hb_ge ⟨m, by omega⟩ hm_in; dsimp at this; omega
            rw [hinc_step ⟨m, by omega⟩, ite_eq_right hm_not, add_zero]
            exact ih (by omega) (by omega)
      exact (hmono a (by omega) le_rfl).symm
    have hbm_bound : t + κ ≤ lbl b_max.1 := by
      have hb_gt : (majSpecialSet n g l (wbFn b_max.1)).card < lbl b_max.1 :=
        (Finset.mem_filter.mp hb_max).2
      rw [hS_card b_max.1 b_max.2.le] at hb_gt
      have hsucc := hinc_step b_max
      rw [ite_eq_left hb_max, ht_eq_succ] at hsucc
      omega
    rcases eq_or_lt_of_le (hb_ge b hb) with heq | hlt
    · have : b = b_max := Fin.ext heq; subst this; exact hbm_bound
    · exact hbm_bound.trans (hanti_inc b b_max hb hb_max hlt)
  have hlt_not_inc : ∀ b : Fin a, b ∉ incSet → lbl b.1 ≤ t + κ := by
    intro b hb
    have hb_le : lbl b.1 ≤ (majSpecialSet n g l (wbFn b.1)).card :=
      Nat.le_of_not_lt fun h ↦ hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
    rw [hS_card b.1 b.2.le] at hb_le
    have hmono := gDes_phiMajWord_mono hg hgl hw hlam b.2.le le_rfl
    change gDes g l (wbFn b.1) ≤ t at hmono
    omega
  set d := t - s
  have hda : d ≤ a := by
    have : incSet.card ≤ a := (Finset.card_le_univ incSet).trans_eq (Fintype.card_fin a)
    omega
  have hcountP_finRange (f : Fin a → ℕ) (p : ℕ → Bool) :
      ((List.finRange a).map f).countP p = (Finset.univ.filter fun i : Fin a ↦ p (f i)).card := by
    rw [List.countP_map]
    have hto : ((List.finRange a).filter (p ∘ f)).toFinset =
        Finset.univ.filter fun i : Fin a ↦ p (f i) := by
      ext i; simp [Function.comp]
    rw [← hto, List.toFinset_card_of_nodup ((List.nodup_finRange a).filter _)]
    simp [List.countP_eq_length_filter]
  have hcount_ge : d ≤ (Finset.univ.filter fun i : Fin a ↦ t + κ ≤ lam i).card := by
    have hperm_cnt : (List.ofFn lam).countP (fun x ↦ decide (t + κ ≤ x)) =
        ((List.finRange a).map fun i : Fin a ↦ lbl i.1).countP (fun x ↦ decide (t + κ ≤ x)) :=
      hperm.symm.countP_eq _
    rw [List.ofFn_eq_map, hcountP_finRange, hcountP_finRange] at hperm_cnt
    simp only [decide_eq_true_eq] at hperm_cnt
    rw [hperm_cnt, ← hcard_inc]
    exact Finset.card_le_card fun b hb ↦ by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hge_inc b hb
  have hcount_lt : (Finset.univ.filter fun i : Fin a ↦ t + κ < lam i).card ≤ d := by
    have hperm_cnt : (List.ofFn lam).countP (fun x ↦ decide (t + κ < x)) =
        ((List.finRange a).map fun i : Fin a ↦ lbl i.1).countP (fun x ↦ decide (t + κ < x)) :=
      hperm.symm.countP_eq _
    rw [List.ofFn_eq_map, hcountP_finRange, hcountP_finRange] at hperm_cnt
    simp only [decide_eq_true_eq] at hperm_cnt
    rw [hperm_cnt, ← hcard_inc]
    refine Finset.card_le_card fun b hb ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    by_contra hnot
    exact absurd (hlt_not_inc b hnot) (not_le_of_gt hb)
  refine ⟨hda, fun hd1 ↦ ?_, fun hd2 ↦ ?_⟩
  · have hd_lt : d - 1 < a := by omega
    by_contra hlt
    have hlt' : lam ⟨d - 1, hd_lt⟩ < t + κ := Nat.lt_of_not_le hlt
    have hsub : (Finset.univ.filter fun i : Fin a ↦ t + κ ≤ lam i) ⊆
        Finset.univ.filter fun i : Fin a ↦ i.1 < d - 1 := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hge
      have hi_ge : d - 1 ≤ i.1 := Nat.le_of_not_lt hge
      have := hanti (show (⟨d - 1, hd_lt⟩ : Fin a) ≤ i from hi_ge)
      omega
    have hcard_le := (Finset.card_le_card hsub).trans (by
      have hbij : (Finset.univ.filter fun i : Fin a ↦ i.1 < d - 1) =
          (Finset.Iio (d - 1)).attach.image fun x ↦
            ⟨x.1, (Finset.mem_Iio.mp x.2).trans hd_lt⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_Iio]
        exact ⟨fun h ↦ ⟨i.1, h, Fin.ext rfl⟩, fun ⟨v, hv, h⟩ ↦ h ▸ hv⟩
      rw [hbij, Finset.card_image_of_injective _ fun x y h ↦ Subtype.ext (congrArg Fin.val h),
        Finset.card_attach, Nat.card_Iio])
    omega
  · by_contra hgt
    have hgt' : t + κ < lam ⟨d, hd2⟩ := Nat.lt_of_not_le hgt
    have hsub : (Finset.univ.filter fun i : Fin a ↦ i.1 ≤ d) ⊆
        Finset.univ.filter fun i : Fin a ↦ t + κ < lam i := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have := hanti (show i ≤ (⟨d, hd2⟩ : Fin a) from hi)
      omega
    have hcard_ge := Finset.card_le_card hsub
    have hcard_le_d : d + 1 ≤ (Finset.univ.filter fun i : Fin a ↦ i.1 ≤ d).card := by
      have hbij : (Finset.univ.filter fun i : Fin a ↦ i.1 ≤ d) =
          (Finset.Iic d).attach.image fun x ↦
            ⟨x.1, (Nat.lt_succ_of_le (Finset.mem_Iic.mp x.2)).trans_le hd2⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_Iic]
        exact ⟨fun h ↦ ⟨i.1, h, Fin.ext rfl⟩, fun ⟨v, hv, h⟩ ↦ h ▸ hv⟩
      rw [hbij, Finset.card_image_of_injective _ fun x y h ↦ Subtype.ext (congrArg Fin.val h),
        Finset.card_attach, Nat.card_Iic]
    omega

end DiagonalBounds

/-! ### 2. Injectivity, Bundled Bijection, and Fiberwise Generating Sum -/

section MainMajBijection

private lemma eq_of_antitone_perm_ofFn {a : ℕ} {f g : Fin a → ℕ}
    (hf : Antitone f) (hg : Antitone g) (hp : (List.ofFn f).Perm (List.ofFn g)) : f = g := by
  have hpf : (List.ofFn f).Pairwise (· ≥ ·) :=
    List.pairwise_ofFn.mpr fun {x y} hxy ↦ hf hxy.le
  have hpg : (List.ofFn g).Pairwise (· ≥ ·) :=
    List.pairwise_ofFn.mpr fun {x y} hxy ↦ hg hxy.le
  have heq : List.ofFn f = List.ofFn g :=
    hp.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) hpf hpg
  funext i
  have hi : i.1 < (List.ofFn f).length := by simp
  simpa using List.getElem_of_eq heq hi

private lemma insertUnstarred_ne_of_lt {n : ℕ} {w : List ℕ} {y₁ y₂ : ℕ}
    (hy₁ : 1 ≤ y₁) (hy₂ : y₂ ≤ (unstarredLetterPos n w).length + 1) (hlt : y₁ < y₂) :
    insertUnstarred n w y₁ ≠ insertUnstarred n w y₂ := by
  intro heq
  have hidx1 : y₁ - 1 < (unstarredLetterPos n w).length := by omega
  have hp12 : unstarredSpaceIdx n w y₁ < unstarredSpaceIdx n w y₂ := by
    rw [unstarredSpaceIdx_def, dite_eq_left hidx1, unstarredSpaceIdx_def]
    split_ifs with h2
    · exact strictMono_unstarredLetterPos n w (by omega) h2
    · exact getElem_unstarredLetterPos_lt n w (y₁ - 1) hidx1
  have hp1_eq : unstarredSpaceIdx n w y₁ = (unstarredLetterPos n w)[y₁ - 1]'hidx1 := by
    rw [unstarredSpaceIdx_def, dite_eq_left hidx1]
  have hp1_lt_w : unstarredSpaceIdx n w y₁ < w.length := by
    rw [hp1_eq]; exact getElem_unstarredLetterPos_lt n w (y₁ - 1) hidx1
  have hget_ne : w[unstarredSpaceIdx n w y₁]'hp1_lt_w ≠ n := by
    have hval : w[unstarredSpaceIdx n w y₁]'hp1_lt_w =
        w[(unstarredLetterPos n w)[y₁ - 1]'hidx1]'(hp1_eq ▸ hp1_lt_w) := by congr 1
    rw [hval]
    exact getElem_w_unstarredLetterPos_ne n w (y₁ - 1) hidx1
  have helem := congrArg (fun L : List ℕ ↦ L.getD (unstarredSpaceIdx n w y₁) 0) heq
  rw [insertUnstarred_eq_take_append_cons_drop n w hy₁ (by omega),
    insertUnstarred_eq_take_append_cons_drop n w (by omega) hy₂] at helem
  have hl1 : (w.take (unstarredSpaceIdx n w y₁)).length = unstarredSpaceIdx n w y₁ :=
    List.length_take_of_le hp1_lt_w.le
  have hleft : (w.take (unstarredSpaceIdx n w y₁) ++
      n :: w.drop (unstarredSpaceIdx n w y₁)).getD (unstarredSpaceIdx n w y₁) 0 = n := by
    rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_append_right hl1.le]
    simp [hl1]
  have hright : (w.take (unstarredSpaceIdx n w y₂) ++
      n :: w.drop (unstarredSpaceIdx n w y₂)).getD (unstarredSpaceIdx n w y₁) 0 =
      w[unstarredSpaceIdx n w y₁]'hp1_lt_w := by
    have hlt_take : unstarredSpaceIdx n w y₁ < (w.take (unstarredSpaceIdx n w y₂)).length := by
      rw [List.length_take, Nat.min_eq_left (unstarredSpaceIdx_le_length n w y₂)]; exact hp12
    rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_append_left hlt_take,
      List.getElem_take]
  rw [hleft, hright] at helem
  exact hget_ne helem.symm

private lemma phiMaj_injective_aux {n₀ a g l : ℕ} {k' : Fin n₀ → ℕ}
    (hg : 1 ≤ g) (hgl : g + l ≤ n₀ + 1)
    {w₁ w₂ : List ℕ} (hw₁ : w₁ ∈ multiPerms k') (hw₂ : w₂ ∈ multiPerms k')
    {lam₁ lam₂ : Fin a → ℕ}
    (hlam₁ : lam₁ ∈ boundedPartitions a (multSum k'))
    (hlam₂ : lam₂ ∈ boundedPartitions a (multSum k'))
    (heq : phiMaj (n₀ + 1) (multSum k') g l w₁ lam₁ =
      phiMaj (n₀ + 1) (multSum k') g l w₂ lam₂) :
    w₁ = w₂ ∧ lam₁ = lam₂ := by
  let n := n₀ + 1
  let m' := multSum k'
  have hword_eq : ∀ d, d ≤ a →
      phiMajWord n m' g l (a - d) w₁ lam₁ = phiMajWord n m' g l (a - d) w₂ lam₂ := by
    intro d
    induction d with
    | zero => intro _; simpa [phiMaj_def] using heq
    | succ d ih =>
      intro hd
      have h_prev := ih (by omega)
      have hb_lt : a - (d + 1) < a := by omega
      have hsucc_eq : a - (d + 1) + 1 = a - d := by omega
      have h1 := erase_phiMajWord_succ (g := g) (l := l) hg hgl hw₁ hlam₁ hb_lt
      have h2 := erase_phiMajWord_succ (g := g) (l := l) hg hgl hw₂ hlam₂ hb_lt
      rw [hsucc_eq] at h1 h2
      rw [← h1, ← h2, h_prev]
  have hw_eq : w₁ = w₂ := by
    simpa [Nat.sub_self, phiMajWord_zero] using hword_eq a le_rfl
  subst hw_eq
  have hlbl_eq : ∀ b : Fin a,
      phiMajChosenLabel n m' g l b.1 w₁ lam₁ = phiMajChosenLabel n m' g l b.1 w₁ lam₂ := by
    intro b
    have hwb : phiMajWord n m' g l b.1 w₁ lam₁ = phiMajWord n m' g l b.1 w₁ lam₂ := by
      have h := hword_eq (a - b.1) (Nat.sub_le a b.1)
      rwa [Nat.sub_sub_self b.2.le] at h
    have hwb1 : phiMajWord n m' g l (b.1 + 1) w₁ lam₁ =
        phiMajWord n m' g l (b.1 + 1) w₁ lam₂ := by
      have h := hword_eq (a - (b.1 + 1)) (Nat.sub_le a (b.1 + 1))
      rwa [Nat.sub_sub_self b.2] at h
    have hyb₁ := phiMajY_bounds (g := g) (l := l) hw₁ hlam₁ b.2
    have hyb₂ := phiMajY_bounds (g := g) (l := l) hw₁ hlam₂ b.2
    have hm2 := phiMajWord_mem_multiPerms (g := g) (l := l) hw₁ hlam₂ b.2.le
    have hlen := length_unstarredLetterPos_of_mem_multiPerms hm2
    rw [phiMajWord_succ, phiMajWord_succ, hwb] at hwb1
    have hy_eq : phiMajY n m' g l b.1 w₁ lam₁ = phiMajY n m' g l b.1 w₁ lam₂ := by
      rcases lt_trichotomy (phiMajY n m' g l b.1 w₁ lam₁)
          (phiMajY n m' g l b.1 w₁ lam₂) with hlt | hsame | hgt
      · exact absurd hwb1 (insertUnstarred_ne_of_lt hyb₁.1 (by rw [hlen]; exact hyb₂.2) hlt)
      · exact hsame
      · exact absurd hwb1.symm (insertUnstarred_ne_of_lt hyb₂.1 (by rw [hlen]; exact hyb₁.2) hgt)
    rw [phiMajChosenLabel_def, phiMajChosenLabel_def, hwb, hy_eq]
  have hL_eq : ((List.finRange a).map fun i : Fin a ↦ phiMajChosenLabel n m' g l i.1 w₁ lam₁) =
      ((List.finRange a).map fun i : Fin a ↦ phiMajChosenLabel n m' g l i.1 w₁ lam₂) :=
    List.map_congr_left fun i _ ↦ hlbl_eq i
  have hperm₁₂ : (List.ofFn lam₁).Perm (List.ofFn lam₂) := by
    have hp1 := perm_map_phiMajChosenLabel_ofFn (g := g) (l := l) hw₁ hlam₁
    have hp2 := perm_map_phiMajChosenLabel_ofFn (g := g) (l := l) hw₁ hlam₂
    rw [hL_eq] at hp1
    exact hp1.symm.trans hp2
  exact ⟨rfl, eq_of_antitone_perm_ofFn (mem_boundedPartitions_iff.mp hlam₁).1
    (mem_boundedPartitions_iff.mp hlam₂).1 hperm₁₂⟩

/-- Bundled partition-insertion equivalence $\Phi^{\mathrm{maj}}_{g, \ell}$ on `Fin.snoc k' a`:
$\mathfrak{S}_{M'} \times \mathcal{P}(a, m') \simeq \mathfrak{S}_{M' \cup \{n^a\}}$ when
`1 ≤ g` and `g + l ≤ n₀ + 1`. -/
noncomputable def phiMajSnocEquiv {n₀ a g l : ℕ} (k' : Fin n₀ → ℕ) (hg : 1 ≤ g)
    (hgl : g + l ≤ n₀ + 1) :
    {w : List ℕ // w ∈ multiPerms k'} ×
      {lam : Fin a → ℕ // lam ∈ boundedPartitions a (multSum k')} ≃
    {u : List ℕ // u ∈ multiPerms (Fin.snoc k' a)} :=
  Equiv.ofBijective
    (fun p ↦ ⟨phiMaj (n₀ + 1) (multSum k') g l p.1.1 p.2.1,
      phiMaj_mem_multiPerms p.1.2 p.2.2⟩)
    (Fintype.bijective_iff_injective_and_card _ |>.mpr
      ⟨fun p₁ p₂ h ↦ by
        obtain ⟨hw, hlam⟩ := phiMaj_injective_aux hg hgl p₁.1.2 p₂.1.2 p₁.2.2 p₂.2.2
          (Subtype.ext_iff.mp h)
        exact Prod.ext (Subtype.ext hw) (Subtype.ext hlam),
       by
        rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
          card_boundedPartitions, card_multiPerms_snoc]⟩)

/-- Coercion evaluation of `phiMajSnocEquiv`. -/
@[simp, grind =]
theorem phiMajSnocEquiv_apply_coe {n₀ a g l : ℕ} (k' : Fin n₀ → ℕ) (hg : 1 ≤ g)
    (hgl : g + l ≤ n₀ + 1)
    (p : {w : List ℕ // w ∈ multiPerms k'} ×
      {lam : Fin a → ℕ // lam ∈ boundedPartitions a (multSum k')}) :
    ((phiMajSnocEquiv k' hg hgl p :
        {u : List ℕ // u ∈ multiPerms (Fin.snoc k' a)}) : List ℕ) =
      phiMaj (n₀ + 1) (multSum k') g l p.1.1 p.2.1 := rfl

private lemma deltaSum_snoc_initMults {n : ℕ} (k : Fin n → ℕ) (hn : 1 ≤ n) (l : ℕ) :
    deltaSum (Fin.snoc (initMults k) (lastMult k)) l = deltaSum k l := by
  obtain ⟨n₀, rfl⟩ : ∃ n₀, n = n₀ + 1 := ⟨n - 1, by omega⟩
  have hsnoc : Fin.snoc (initMults k) (lastMult k) = k := by
    rw [← Fin.snoc_init_self k, initMults_snoc, lastMult_snoc]
  rw [hsnoc]

private lemma gammaSum_snoc_initMults {n : ℕ} (k : Fin n → ℕ) (hn : 1 ≤ n) (g : ℕ) :
    gammaSum (Fin.snoc (initMults k) (lastMult k)) g = gammaSum k g := by
  obtain ⟨n₀, rfl⟩ : ∃ n₀, n = n₀ + 1 := ⟨n - 1, by omega⟩
  have hsnoc : Fin.snoc (initMults k) (lastMult k) = k := by
    rw [← Fin.snoc_init_self k, initMults_snoc, lastMult_snoc]
  rw [hsnoc]

/-- Bundled partition-insertion equivalence
$\Phi^{\mathrm{maj}}_{g, \ell} : \mathfrak{S}_{M'} \times \mathcal{P}(k_n, m') \simeq
\mathfrak{S}_M$ for any multiset `k : Fin n → ℕ` with `1 ≤ n`, `1 ≤ g`, and `g + l ≤ n`. -/
noncomputable def phiMajEquiv {n g l : ℕ} (k : Fin n → ℕ) (hn : 1 ≤ n) (hg : 1 ≤ g)
    (hgl : g + l ≤ n) :
    {w : List ℕ // w ∈ multiPerms (initMults k)} ×
      {lam : Fin (lastMult k) → ℕ //
        lam ∈ boundedPartitions (lastMult k) (multSum (initMults k))} ≃
    {u : List ℕ // u ∈ multiPerms k} :=
  (phiMajSnocEquiv (a := lastMult k) (l := l) (initMults k) hg (by omega)).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [multiPerms_snoc_initMults k hn])

/-- Coercion evaluation of `phiMajEquiv`. -/
@[simp, grind =]
theorem phiMajEquiv_apply_coe {n g l : ℕ} (k : Fin n → ℕ) (hn : 1 ≤ n) (hg : 1 ≤ g)
    (hgl : g + l ≤ n)
    (p : {w : List ℕ // w ∈ multiPerms (initMults k)} ×
      {lam : Fin (lastMult k) → ℕ //
        lam ∈ boundedPartitions (lastMult k) (multSum (initMults k))}) :
    ((phiMajEquiv k hn hg hgl p : {u : List ℕ // u ∈ multiPerms k}) : List ℕ) =
      phiMaj n (multSum (initMults k)) g l p.1.1 p.2.1 := by
  simp [phiMajEquiv, Nat.sub_add_cancel hn]

/-- Weight additivity $g\mathrm{maj}_\ell(\Phi^{\mathrm{maj}}_{g, \ell}(w, \lambda)) =
g\mathrm{maj}_\ell(w) + |\lambda|$ for `phiMajEquiv`. -/
theorem gMaj_phiMajEquiv {n g l : ℕ} (k : Fin n → ℕ) (hn : 1 ≤ n) (hg : 1 ≤ g) (hgl : g + l ≤ n)
    (p : {w : List ℕ // w ∈ multiPerms (initMults k)} ×
      {lam : Fin (lastMult k) → ℕ //
        lam ∈ boundedPartitions (lastMult k) (multSum (initMults k))}) :
    gMaj g l (phiMajEquiv k hn hg hgl p).1 = gMaj g l p.1.1 + partWeight p.2.1 := by
  have h := gMaj_phiMaj_snoc (g := g) (l := l) hg (by omega) p.1.2 p.2.2
  rw [Nat.sub_add_cancel hn] at h
  rw [phiMajEquiv_apply_coe]
  exact h

/-- Descent monotonicity $g\mathrm{des}_\ell(w) \le
g\mathrm{des}_\ell(\Phi^{\mathrm{maj}}_{g, \ell}(w, \lambda))$ for `phiMajEquiv`. -/
theorem gDes_le_gDes_phiMajEquiv {n g l : ℕ} (k : Fin n → ℕ) (hn : 1 ≤ n) (hg : 1 ≤ g)
    (hgl : g + l ≤ n)
    (p : {w : List ℕ // w ∈ multiPerms (initMults k)} ×
      {lam : Fin (lastMult k) → ℕ //
        lam ∈ boundedPartitions (lastMult k) (multSum (initMults k))}) :
    gDes g l p.1.1 ≤ gDes g l (phiMajEquiv k hn hg hgl p).1 := by
  have h := gDes_le_gDes_phiMaj_snoc (g := g) (l := l) hg (by omega) p.1.2 p.2.2
  rw [Nat.sub_add_cancel hn] at h
  rw [phiMajEquiv_apply_coe]
  exact h

/-- Diagonal partition threshold condition
$\lambda_{t - s} \ge t + \delta_\ell + \gamma_g \ge \lambda_{t - s + 1}$ for `phiMajEquiv`. -/
theorem partDiagCond_phiMajEquiv {n g l : ℕ} (k : Fin n → ℕ) (hn : 1 ≤ n) (hg : 1 ≤ g)
    (hgl : g + l ≤ n)
    (p : {w : List ℕ // w ∈ multiPerms (initMults k)} ×
      {lam : Fin (lastMult k) → ℕ //
        lam ∈ boundedPartitions (lastMult k) (multSum (initMults k))}) :
    PartDiagCond p.2.1
      (gDes g l (phiMajEquiv k hn hg hgl p).1 - gDes g l p.1.1)
      (gDes g l (phiMajEquiv k hn hg hgl p).1 + deltaSum k l + gammaSum k g) := by
  have h := partDiagCond_phiMaj_snoc (g := g) (l := l) hg (by omega) p.1.2 p.2.2
  dsimp only at h
  rw [deltaSum_snoc_initMults k hn l, gammaSum_snoc_initMults k hn g,
    Nat.sub_add_cancel hn] at h
  rw [phiMajEquiv_apply_coe]
  exact h

/-- Explicit lower part inequality $\lambda_{t - s} \ge t + \delta_\ell + \gamma_g$ when `1 ≤ t - s`
for `phiMajEquiv`. -/
theorem thresh_le_part_phiMajEquiv {n g l : ℕ} (k : Fin n → ℕ) (hn : 1 ≤ n) (hg : 1 ≤ g)
    (hgl : g + l ≤ n)
    (p : {w : List ℕ // w ∈ multiPerms (initMults k)} ×
      {lam : Fin (lastMult k) → ℕ //
        lam ∈ boundedPartitions (lastMult k) (multSum (initMults k))})
    (h1 : 1 ≤ gDes g l (phiMajEquiv k hn hg hgl p).1 - gDes g l p.1.1) :
    gDes g l (phiMajEquiv k hn hg hgl p).1 + deltaSum k l + gammaSum k g ≤
      p.2.1 ⟨gDes g l (phiMajEquiv k hn hg hgl p).1 - gDes g l p.1.1 - 1,
        by have := (partDiagCond_phiMajEquiv k hn hg hgl p).le; omega⟩ :=
  (partDiagCond_phiMajEquiv k hn hg hgl p).thresh_le h1

/-- Explicit upper part inequality $t + \delta_\ell + \gamma_g \ge \lambda_{t - s + 1}$ when
`t - s < lastMult k` for `phiMajEquiv`. -/
theorem part_le_thresh_phiMajEquiv {n g l : ℕ} (k : Fin n → ℕ) (hn : 1 ≤ n) (hg : 1 ≤ g)
    (hgl : g + l ≤ n)
    (p : {w : List ℕ // w ∈ multiPerms (initMults k)} ×
      {lam : Fin (lastMult k) → ℕ //
        lam ∈ boundedPartitions (lastMult k) (multSum (initMults k))})
    (h2 : gDes g l (phiMajEquiv k hn hg hgl p).1 - gDes g l p.1.1 < lastMult k) :
    p.2.1 ⟨gDes g l (phiMajEquiv k hn hg hgl p).1 - gDes g l p.1.1, h2⟩ ≤
      gDes g l (phiMajEquiv k hn hg hgl p).1 + deltaSum k l + gammaSum k g :=
  (partDiagCond_phiMajEquiv k hn hg hgl p).le_thresh h2

/-- Unique characterization of $g\mathrm{des}_\ell(\Phi^{\mathrm{maj}}_{g, \ell}(w, \lambda)) = t$
by the diagonal threshold condition `PartDiagCond`. -/
theorem gDes_phiMajEquiv_eq_iff {n g l : ℕ} (k : Fin n → ℕ) (hn : 1 ≤ n) (hg : 1 ≤ g)
    (hgl : g + l ≤ n)
    (p : {w : List ℕ // w ∈ multiPerms (initMults k)} ×
      {lam : Fin (lastMult k) → ℕ //
        lam ∈ boundedPartitions (lastMult k) (multSum (initMults k))})
    (t : ℕ) :
    gDes g l (phiMajEquiv k hn hg hgl p).1 = t ↔
      gDes g l p.1.1 ≤ t ∧
        PartDiagCond p.2.1 (t - gDes g l p.1.1) (t + (deltaSum k l + gammaSum k g)) := by
  have hd := partDiagCond_phiMajEquiv k hn hg hgl p
  rw [Nat.add_assoc] at hd
  exact eq_iff_partDiagCond (mem_boundedPartitions_iff.mp p.2.2).1
    (gDes_le_gDes_phiMajEquiv k hn hg hgl p) hd t

/-- Fiberwise univariate generating-sum identity induced by $\Phi^{\mathrm{maj}}_{g, \ell}$ over
any commutative semiring `R`: for `1 ≤ g`, `g + l ≤ n`, and `t : ℕ`, the fiber sum of
$q^{g\mathrm{maj}_\ell(u)}$ over $g\mathrm{des}_\ell(u) = t$ decomposes over $s \le t$ into lower
alphabet fibers times diagonal-constrained bounded-partition sums. -/
theorem sum_pow_gMaj_filter_gDes_eq {R : Type*} [CommSemiring R] (q : R) {n g l : ℕ}
    (k : Fin n → ℕ) (hg : 1 ≤ g) (hgl : g + l ≤ n) (t : ℕ) :
    (∑ u ∈ (multiPerms k).filter (fun u ↦ gDes g l u = t), q ^ gMaj g l u) =
      ∑ s ∈ Finset.Iic t,
        (∑ w' ∈ (multiPerms (initMults k)).filter (fun w' ↦ gDes g l w' = s),
          q ^ gMaj g l w') *
        (∑ lam ∈ (boundedPartitions (lastMult k) (multSum (initMults k))).filter
            (fun lam ↦ PartDiagCond lam (t - s) (t + (deltaSum k l + gammaSum k g))),
          q ^ partWeight lam) := by
  have hn : 1 ≤ n := by omega
  let κ := deltaSum k l + gammaSum k g
  let e := phiMajEquiv k hn hg hgl
  have hlhs :
      (∑ u ∈ (multiPerms k).filter (fun u ↦ gDes g l u = t), q ^ gMaj g l u) =
        ∑ u : {u : List ℕ // u ∈ multiPerms k},
          if gDes g l u.1 = t then q ^ gMaj g l u.1 else 0 := by
    rw [Finset.sum_filter, ← Finset.sum_coe_sort (multiPerms k)]
  rw [hlhs, ← Equiv.sum_comp e]
  have hpull :
      (∑ p : {w : List ℕ // w ∈ multiPerms (initMults k)} ×
          {lam : Fin (lastMult k) → ℕ //
            lam ∈ boundedPartitions (lastMult k) (multSum (initMults k))},
        if gDes g l (e p).1 = t then q ^ gMaj g l (e p).1 else 0) =
        ∑ w' ∈ multiPerms (initMults k),
          if gDes g l w' ≤ t then
            q ^ gMaj g l w' *
              ∑ lam ∈ (boundedPartitions (lastMult k) (multSum (initMults k))).filter
                  (fun lam ↦ PartDiagCond lam (t - gDes g l w') (t + κ)),
                q ^ partWeight lam
          else 0 := by
    rw [Fintype.sum_prod_type]
    dsimp only [e, κ]
    simp_rw [gDes_phiMajEquiv_eq_iff k hn hg hgl _ t, gMaj_phiMajEquiv k hn hg hgl, pow_add]
    rw [← Finset.sum_coe_sort (multiPerms (initMults k))]
    refine Finset.sum_congr rfl fun w' _ ↦ ?_
    by_cases hle : gDes g l w'.1 ≤ t
    · simp only [hle, true_and, ite_true, Finset.mul_sum, Finset.sum_filter,
        ← Finset.sum_coe_sort (boundedPartitions (lastMult k) (multSum (initMults k)))]
      exact Finset.sum_congr rfl fun lam _ ↦ by split_ifs <;> simp
    · simp [hle]
  rw [hpull, ← Finset.sum_filter]
  let W := (multiPerms (initMults k)).filter (fun w' ↦ gDes g l w' ≤ t)
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := W) (t := Finset.Iic t) (g := gDes g l)
    (fun w' hw' ↦ Finset.mem_Iic.mpr (Finset.mem_filter.mp hw').2)]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s ≤ t := Finset.mem_Iic.mp hs
  have hfib : W.filter (fun w' ↦ gDes g l w' = s) =
      (multiPerms (initMults k)).filter (fun w' ↦ gDes g l w' = s) := by
    ext w'
    simp only [W, Finset.mem_filter]
    exact ⟨fun ⟨⟨hm, _⟩, heq⟩ ↦ ⟨hm, heq⟩, fun ⟨hm, heq⟩ ↦ ⟨⟨hm, heq ▸ hs_le⟩, heq⟩⟩
  rw [hfib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w' hw' ↦ by
    rw [(Finset.mem_filter.mp hw').2]

end MainMajBijection

end Papers.arxiv_2601_20201
