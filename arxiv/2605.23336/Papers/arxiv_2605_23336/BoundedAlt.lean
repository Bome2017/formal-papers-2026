module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samruddhi Pednekar, Supartha Podder, "On
   the Approximate Non-Deterministic Degree of Total Boolean Functions", arXiv:2605.23336,
   https://arxiv.org/abs/2605.23336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23336.Alternation
import CslibFrontier.Computability.QueryComplexity.Relations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General functions with bounded alternating number (Section 3.4.2 & Appendix A)

This module proves the general bounded-alternation theorems (without the zebra assumption):

- **Theorem `alternating_number_proof_2`**: for every Boolean function `f`,
  `bs(f) ≤ 16 * alt(f) * M(f)²`.
- **Corollary `cor:bounded-alt-D`**: for every Boolean function `f`,
  `D(f) ≤ 4096 * alt(f)³ * M(f)⁶` (and the general `0 < ε < 1` form).
-/

public section

namespace Papers.arxiv_2605_23336

open Cslib Cslib.BitString Cslib.QueryComplexity Cslib.DecisionTree Finset

/-! ### Multi-step peeling lemmas -/

/-- **Lower multi-step peeling**: if `r ≤ altBetween f 0ⁿ x`, peeling `r` min terms along a path
yields a restriction `h` at an input `x'` with `alt h + r ≤ alt f`, `M(h) ≤ M(f)`, and
`bs(f, x) ≤ bs(h, x') + 8 * r * M(f)²`. -/
private theorem exists_peel_lower :
    ∀ r : ℕ, ∀ {n : ℕ} (f : BooleanFunction n) (x : BitString n),
      r ≤ altBetween f (botBit n) x →
      ∃ (m : ℕ) (h : BooleanFunction m) (x' : BitString m),
        alt h + r ≤ alt f ∧
        maxApproxNdegThird h ≤ maxApproxNdegThird f ∧
        blockSensitivityAt f x ≤ blockSensitivityAt h x' + 8 * r * maxApproxNdegThird f ^ 2 := by
  intro r
  induction r with
  | zero =>
    intro n f x _
    exact ⟨n, f, x, by simp, le_rfl, by simp⟩
  | succ r ih =>
    intro n f x hr
    obtain ⟨p, hp, hpa⟩ := exists_isMonotonePathFrom_pathAlt_eq f (botBit_le x)
    have hpos : 1 ≤ pathAlt f p := by omega
    obtain ⟨z, q, _, hzx, hfz, hq, hsplit⟩ := exists_suffix_of_pathAlt_pos f hp hpos
    obtain ⟨d, hdz, hd⟩ := exists_isMinTerm_le_of_ne hfz
    have hdx : d ≤ x := hdz.trans hzx
    let h₁ : BooleanFunction #(zerosSet d) := subcubeRestrict f (topBit n) (zerosSet d)
    set x₁ := subcubeProj (zerosSet d) x
    have hagree : ∀ i, i ∉ zerosSet d → x i = topBit n i := fun i hi => by
      have hdi : d i = true := Bool.eq_true_of_not_eq_false (mt mem_zerosSet.2 hi)
      have := hdx i; rw [hdi] at this; exact le_antisymm (Bool.le_true _) this
    have hx₁_emb : subcubeEmbed (topBit n) (zerosSet d) x₁ = x :=
      subcubeEmbed_subcubeProj hagree
    have hcompl : (zerosSet d)ᶜ = onesSet d := by
      ext i; simp only [mem_compl, mem_zerosSet, mem_onesSet, Bool.not_eq_false]
    have hbs_step := blockSensitivityAt_le_subcubeRestrict_add f (x := topBit n) (z := x)
      (zerosSet d) hagree
    rw [hcompl] at hbs_step
    have hones := card_onesSet_le_of_isMinTerm hd
    have hM₁ : maxApproxNdegThird h₁ ≤ maxApproxNdegThird f :=
      maxApproxNdegThird_subcubeRestrict_le f (topBit n) (zerosSet d)
    have halt_d1 : altBetween f (botBit n) d = 1 := altBetween_eq_one_of_isMinTerm hd
    have halt_h₁ : alt h₁ + 1 ≤ alt f := by
      rw [alt_upperRestrict, ← halt_d1, add_comm]
      exact altBetween_add_le f (botBit_le d) (le_topBit d)
    have hr₁ : r ≤ altBetween h₁ (botBit #(zerosSet d)) x₁ := by
      rw [altBetween_subcubeRestrict f (topBit n) (zerosSet d) (botBit_le x₁),
        subcubeEmbed_upper_bot, hx₁_emb]
      have h1 : pathAlt f q ≤ altBetween f z x := pathAlt_le_altBetween hq
      have h2 : altBetween f d z + altBetween f z x ≤ altBetween f d x :=
        altBetween_add_le f hdz hzx
      omega
    obtain ⟨m, h, x', halt_h, hM_h, hbs_h⟩ := ih h₁ x₁ hr₁
    refine ⟨m, h, x', by omega, hM_h.trans hM₁, ?_⟩
    have hbs_h' : blockSensitivityAt h₁ x₁ ≤
        blockSensitivityAt h x' + 8 * r * maxApproxNdegThird f ^ 2 :=
      hbs_h.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_left (8 * r) (Nat.pow_le_pow_left hM₁ 2)) _)
    calc blockSensitivityAt f x
        ≤ blockSensitivityAt h₁ x₁ + #(onesSet d) := hbs_step
      _ ≤ (blockSensitivityAt h x' + 8 * r * maxApproxNdegThird f ^ 2) +
            8 * maxApproxNdegThird f ^ 2 := Nat.add_le_add hbs_h' hones
      _ = blockSensitivityAt h x' + 8 * (r + 1) * maxApproxNdegThird f ^ 2 := by ring

/-- **Upper multi-step peeling**: dual to `exists_peel_lower` for `r ≤ altBetween f x 1ⁿ`. -/
private theorem exists_peel_upper {r n : ℕ} (f : BooleanFunction n) (x : BitString n)
    (hr : r ≤ altBetween f x (topBit n)) :
    ∃ (m : ℕ) (h : BooleanFunction m) (x' : BitString m),
      alt h + r ≤ alt f ∧
      maxApproxNdegThird h ≤ maxApproxNdegThird f ∧
      blockSensitivityAt f x ≤ blockSensitivityAt h x' + 8 * r * maxApproxNdegThird f ^ 2 := by
  have hr' : r ≤ altBetween (flipInputs f) (botBit n) (notBit x) := by
    rwa [← notBit_topBit n, altBetween_flipInputs f (le_topBit x)]
  obtain ⟨m, h, x', halt_h, hM_h, hbs_h⟩ := exists_peel_lower r (flipInputs f) (notBit x) hr'
  rw [alt_flipInputs] at halt_h
  rw [maxApproxNdegThird_flipInputs] at hM_h hbs_h
  rw [blockSensitivityAt_flipInputs] at hbs_h
  exact ⟨m, h, x', halt_h, hM_h, hbs_h⟩

/-! ### Double-counting matrix helper lemmas -/

private theorem flipBlock_disjoint_union {m : ℕ} (x : BitString m) {A C : Block m}
    (hAC : Disjoint A C) :
    flipBlock C (flipBlock A x) = flipBlock (A ∪ C) x := by
  funext c
  by_cases hcC : c ∈ C
  · have hcA : c ∉ A := Finset.disjoint_right.1 hAC hcC
    simp [flipBlock_apply_of_mem hcC, flipBlock_apply_of_notMem hcA,
      flipBlock_apply_of_mem (mem_union_right A hcC)]
  · by_cases hcA : c ∈ A
    · simp [flipBlock_apply_of_notMem hcC, flipBlock_apply_of_mem hcA,
        flipBlock_apply_of_mem (mem_union_left C hcA)]
    · have hcAC : c ∉ A ∪ C := by simp [hcA, hcC]
      rw [flipBlock_apply_of_notMem hcC, flipBlock_apply_of_notMem hcA,
        flipBlock_apply_of_notMem hcAC]

/-- Row bound: every `j ∈ good` gives a sensitive block `B j` at `x^{A i}`, plus the partner block
`A' i ⊆ B i` gives one additional disjoint sensitive block. -/
private theorem bs_lb_of_good_blocks {m ℓ : ℕ} (g : BooleanFunction m) (x : BitString m)
    (B A A' : Fin ℓ → Block m) (i : Fin ℓ)
    (hBmin : ∀ j, IsMinimalSensitiveBlock g x (B j))
    (hBdisj : ∀ a b, a ≠ b → Disjoint (B a) (B b))
    (hAsub : A i ⊆ B i) (hA'sub : A' i ⊆ B i)
    (hA'ne : (A' i).Nonempty) (hAA'disj : Disjoint (A i) (A' i))
    (hAA'union : A i ∪ A' i = B i)
    (hgA : g (flipBlock (A i) x) = g x) :
    let good : Finset (Fin ℓ) :=
      univ.filter fun j => j ≠ i ∧ g (flipBlock (A i ∪ B j) x) = g (flipBlock (B j) x)
    #good + 1 ≤ blockSensitivityAt g (flipBlock (A i) x) := by
  intro good
  have hB_inj : Function.Injective B := fun a b hab => by
    by_contra hne
    obtain ⟨c, hc⟩ := (hBmin a).1.nonempty
    exact Finset.disjoint_left.1 (hBdisj a b hne) hc (hab ▸ hc)
  let fam : Finset (Block m) := insert (A' i) (good.image B)
  have hA'_notmem : A' i ∉ good.image B := by
    intro hmem
    obtain ⟨j, hj, hBA'⟩ := mem_image.1 hmem
    have hji : j ≠ i := (mem_filter.1 hj).2.1
    obtain ⟨c, hcA'⟩ := hA'ne
    exact Finset.disjoint_left.1 (hBdisj i j hji.symm) (hA'sub hcA') (hBA'.symm ▸ hcA')
  have hfam_sens : IsSensitiveFamily g (flipBlock (A i) x) fam := by
    constructor
    · intro C hC
      rcases mem_insert.1 hC with rfl | hmem
      · have hflip : flipBlock (A' i) (flipBlock (A i) x) = flipBlock (B i) x := by
          rw [flipBlock_disjoint_union x hAA'disj, hAA'union]
        change g (flipBlock (A' i) (flipBlock (A i) x)) ≠ g (flipBlock (A i) x)
        rw [hflip, hgA]
        exact (hBmin i).1
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hmem
        obtain ⟨hji, hgeq⟩ := (mem_filter.1 hj).2
        have hdisj : Disjoint (A i) (B j) := Disjoint.mono_left hAsub (hBdisj i j hji.symm)
        change g (flipBlock (B j) (flipBlock (A i) x)) ≠ g (flipBlock (A i) x)
        rw [flipBlock_disjoint_union x hdisj, hgeq, hgA]
        exact (hBmin j).1
    · intro P hP Q hQ hPQ
      rcases mem_insert.1 hP with rfl | hPm <;> rcases mem_insert.1 hQ with rfl | hQm
      · exact absurd rfl hPQ
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hQm
        exact Disjoint.mono_left hA'sub (hBdisj i j (mem_filter.1 hj).2.1.symm)
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hPm
        exact Disjoint.mono_right hA'sub (hBdisj j i (mem_filter.1 hj).2.1)
      · obtain ⟨j₁, _, rfl⟩ := mem_image.1 hPm
        obtain ⟨j₂, _, rfl⟩ := mem_image.1 hQm
        exact hBdisj j₁ j₂ fun heq => hPQ (congrArg B heq)
  calc #good + 1 = #(good.image B) + 1 := by rw [card_image_of_injective _ hB_inj]
    _ = #fam := (card_insert_of_notMem hA'_notmem).symm
    _ ≤ blockSensitivityAt g (flipBlock (A i) x) := card_le_blockSensitivityAt hfam_sens

/-- Column bound for the `D`-rows via the universal bottom-certificate bound on `g_{≥ x^{B_j}}`. -/
private theorem col_bound_D {m ℓ : ℕ} (g : BooleanFunction m) (x : BitString m)
    (B : Fin ℓ → Block m) (j : Fin ℓ)
    (hBdisj : ∀ a b, a ≠ b → Disjoint (B a) (B b)) :
    let D : Fin ℓ → Block m := fun i => (B i).filter fun c => x c = false
    let goodCol : Finset (Fin ℓ) :=
      univ.filter fun i => i ≠ j ∧ g (flipBlock (D i ∪ B j) x) = g (flipBlock (B j) x)
    ℓ ≤ 1 + #goodCol + 8 * altBetween g (flipBlock (B j) x) (topBit m) *
      maxApproxNdegThird g ^ 2 := by
  classical
  intro D goodCol
  let zj := flipBlock (B j) x
  let f_up : BooleanFunction #(zerosSet zj) := subcubeRestrict g (topBit m) (zerosSet zj)
  obtain ⟨T, hTcert, hTcard⟩ := exists_isCertificate_card_eq f_up (botBit #(zerosSet zj))
  let S : Finset (Fin m) := T.image fun t => (finEquivSet (zerosSet zj) t).1
  have hScard : #S ≤ 8 * altBetween g zj (topBit m) * maxApproxNdegThird g ^ 2 := by
    have hbot := certificateComplexityAt_botBit_le f_up
    have halt_up : alt f_up = altBetween g zj (topBit m) := alt_upperRestrict g zj
    have hM_up : maxApproxNdegThird f_up ≤ maxApproxNdegThird g :=
      maxApproxNdegThird_subcubeRestrict_le g (topBit m) (zerosSet zj)
    calc #S ≤ #T := card_image_le
      _ = certificateComplexityAt f_up (botBit #(zerosSet zj)) := hTcard
      _ ≤ 8 * alt f_up * maxApproxNdegThird f_up ^ 2 := hbot
      _ ≤ 8 * altBetween g zj (topBit m) * maxApproxNdegThird g ^ 2 := by
          rw [halt_up]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM_up 2)
  let bad : Finset (Fin ℓ) := univ.filter fun i => i ≠ j ∧ ¬ Disjoint (D i) S
  have hbad_le : #bad ≤ #S := by
    calc #bad ≤ #(bad.biUnion fun i => D i ∩ S) :=
          Finset.card_le_card_biUnion
            (fun i₁ _ i₂ _ hne => Disjoint.mono inter_subset_left inter_subset_left
              (Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hBdisj i₁ i₂ hne)))
            (fun i hi => Finset.not_disjoint_iff_nonempty_inter.1 (mem_filter.1 hi).2.2)
      _ ≤ #S := card_le_card (biUnion_subset.2 fun _ _ => inter_subset_right)
  have hcover : (univ : Finset (Fin ℓ)) ⊆ insert j (goodCol ∪ bad) := by
    intro i _
    by_cases hij : i = j
    · exact mem_insert.2 (Or.inl hij)
    · refine mem_insert_of_mem ?_
      by_cases hdisj : Disjoint (D i) S
      · refine mem_union_left _ (mem_filter.2 ⟨mem_univ i, hij, ?_⟩)
        have hw_out : ∀ c, c ∉ zerosSet zj → flipBlock (D i ∪ B j) x c = topBit m c := by
          intro c hc
          have hzc : zj c = true := Bool.eq_true_of_not_eq_false (mt mem_zerosSet.2 hc)
          have hcDi : c ∉ D i := by
            intro hmem
            have hcBj : c ∉ B j :=
              Finset.disjoint_left.1 (Disjoint.mono_left (filter_subset _ _) (hBdisj i j hij))
                hmem
            have hxf : x c = false := (mem_filter.1 hmem).2
            simp only [zj, flipBlock_apply_of_notMem hcBj, hxf] at hzc
            exact Bool.noConfusion hzc
          by_cases hcBj : c ∈ B j
          · have h1 : flipBlock (D i ∪ B j) x c = !x c :=
              flipBlock_apply_of_mem (mem_union_right _ hcBj)
            have h2 : zj c = !x c := flipBlock_apply_of_mem hcBj
            rw [h1, ← h2, hzc]; rfl
          · have h1 : flipBlock (D i ∪ B j) x c = x c :=
              flipBlock_apply_of_notMem (by simp [hcDi, hcBj])
            have h2 : zj c = x c := flipBlock_apply_of_notMem hcBj
            rw [h1, ← h2, hzc]; rfl
        have hw_emb : subcubeEmbed (topBit m) (zerosSet zj)
            (subcubeProj (zerosSet zj) (flipBlock (D i ∪ B j) x)) =
            flipBlock (D i ∪ B j) x := subcubeEmbed_subcubeProj hw_out
        have hproj_bot : ∀ t ∈ T,
            subcubeProj (zerosSet zj) (flipBlock (D i ∪ B j) x) t =
              botBit #(zerosSet zj) t := by
          intro t ht
          set c := (finEquivSet (zerosSet zj) t).1
          have hc_mem : c ∈ zerosSet zj := (finEquivSet (zerosSet zj) t).2
          have hzc : zj c = false := (mem_filter.1 hc_mem).2
          have hcS : c ∈ S := mem_image.2 ⟨t, ht, rfl⟩
          have hcDi : c ∉ D i := Finset.disjoint_right.1 hdisj hcS
          rw [subcubeProj_apply, botBit_apply]
          by_cases hcBj : c ∈ B j
          · change flipBlock (D i ∪ B j) x c = false
            rw [flipBlock_apply_of_mem (mem_union_right _ hcBj)]
            simpa [zj, flipBlock_apply_of_mem hcBj] using hzc
          · change flipBlock (D i ∪ B j) x c = false
            rw [flipBlock_apply_of_notMem (by simp [hcDi, hcBj])]
            simpa [zj, flipBlock_apply_of_notMem hcBj] using hzc
        have hval := hTcert _ hproj_bot
        simpa [f_up, subcubeRestrict_apply, hw_emb, subcubeEmbed_upper_bot, zj] using hval
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ i, hij, hdisj⟩)
  calc ℓ = #(univ : Finset (Fin ℓ)) := (card_fin ℓ).symm
    _ ≤ #(insert j (goodCol ∪ bad)) := card_le_card hcover
    _ ≤ 1 + #(goodCol ∪ bad) := by have := card_insert_le j (goodCol ∪ bad); omega
    _ ≤ 1 + (#goodCol + #bad) := Nat.add_le_add_left (card_union_le _ _) 1
    _ ≤ 1 + #goodCol + 8 * altBetween g zj (topBit m) * maxApproxNdegThird g ^ 2 := by
        have := hbad_le.trans hScard; omega

/-- Column bound for the `U`-rows using the universal top-certificate bound on `g_{≤ x^{B_j}}`. -/
private theorem col_bound_U {m ℓ : ℕ} (g : BooleanFunction m) (x : BitString m)
    (B : Fin ℓ → Block m) (j : Fin ℓ)
    (hBdisj : ∀ a b, a ≠ b → Disjoint (B a) (B b)) :
    let U : Fin ℓ → Block m := fun i => (B i).filter fun c => x c = true
    let goodCol : Finset (Fin ℓ) :=
      univ.filter fun i => i ≠ j ∧ g (flipBlock (U i ∪ B j) x) = g (flipBlock (B j) x)
    ℓ ≤ 1 + #goodCol + 8 * altBetween g (botBit m) (flipBlock (B j) x) *
      maxApproxNdegThird g ^ 2 := by
  classical
  intro U goodCol
  let zj := flipBlock (B j) x
  let f_lo : BooleanFunction #(onesSet zj) := subcubeRestrict g (botBit m) (onesSet zj)
  obtain ⟨T, hTcert, hTcard⟩ := exists_isCertificate_card_eq f_lo (topBit #(onesSet zj))
  let S : Finset (Fin m) := T.image fun t => (finEquivSet (onesSet zj) t).1
  have hScard : #S ≤ 8 * altBetween g (botBit m) zj * maxApproxNdegThird g ^ 2 := by
    have htop := certificateComplexityAt_topBit_le f_lo
    have halt_lo : alt f_lo = altBetween g (botBit m) zj := alt_lowerRestrict g zj
    have hM_lo : maxApproxNdegThird f_lo ≤ maxApproxNdegThird g :=
      maxApproxNdegThird_subcubeRestrict_le g (botBit m) (onesSet zj)
    calc #S ≤ #T := card_image_le
      _ = certificateComplexityAt f_lo (topBit #(onesSet zj)) := hTcard
      _ ≤ 8 * alt f_lo * maxApproxNdegThird f_lo ^ 2 := htop
      _ ≤ 8 * altBetween g (botBit m) zj * maxApproxNdegThird g ^ 2 := by
          rw [halt_lo]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM_lo 2)
  let bad : Finset (Fin ℓ) := univ.filter fun i => i ≠ j ∧ ¬ Disjoint (U i) S
  have hbad_le : #bad ≤ #S := by
    calc #bad ≤ #(bad.biUnion fun i => U i ∩ S) :=
          Finset.card_le_card_biUnion
            (fun i₁ _ i₂ _ hne => Disjoint.mono inter_subset_left inter_subset_left
              (Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hBdisj i₁ i₂ hne)))
            (fun i hi => Finset.not_disjoint_iff_nonempty_inter.1 (mem_filter.1 hi).2.2)
      _ ≤ #S := card_le_card (biUnion_subset.2 fun _ _ => inter_subset_right)
  have hcover : (univ : Finset (Fin ℓ)) ⊆ insert j (goodCol ∪ bad) := by
    intro i _
    by_cases hij : i = j
    · exact mem_insert.2 (Or.inl hij)
    · refine mem_insert_of_mem ?_
      by_cases hdisj : Disjoint (U i) S
      · refine mem_union_left _ (mem_filter.2 ⟨mem_univ i, hij, ?_⟩)
        have hw_out : ∀ c, c ∉ onesSet zj → flipBlock (U i ∪ B j) x c = botBit m c := by
          intro c hc
          have hzc : zj c = false := Bool.eq_false_iff.2 (mt mem_onesSet.2 hc)
          have hcUi : c ∉ U i := by
            intro hmem
            have hcBj : c ∉ B j :=
              Finset.disjoint_left.1 (Disjoint.mono_left (filter_subset _ _) (hBdisj i j hij))
                hmem
            have hxt : x c = true := (mem_filter.1 hmem).2
            simp only [zj, flipBlock_apply_of_notMem hcBj, hxt] at hzc
            exact Bool.noConfusion hzc
          by_cases hcBj : c ∈ B j
          · have h1 : flipBlock (U i ∪ B j) x c = !x c :=
              flipBlock_apply_of_mem (mem_union_right _ hcBj)
            have h2 : zj c = !x c := flipBlock_apply_of_mem hcBj
            rw [h1, ← h2, hzc]; rfl
          · have h1 : flipBlock (U i ∪ B j) x c = x c :=
              flipBlock_apply_of_notMem (by simp [hcUi, hcBj])
            have h2 : zj c = x c := flipBlock_apply_of_notMem hcBj
            rw [h1, ← h2, hzc]; rfl
        have hw_emb : subcubeEmbed (botBit m) (onesSet zj)
            (subcubeProj (onesSet zj) (flipBlock (U i ∪ B j) x)) =
            flipBlock (U i ∪ B j) x := subcubeEmbed_subcubeProj hw_out
        have hproj_top : ∀ t ∈ T,
            subcubeProj (onesSet zj) (flipBlock (U i ∪ B j) x) t =
              topBit #(onesSet zj) t := by
          intro t ht
          set c := (finEquivSet (onesSet zj) t).1
          have hc_mem : c ∈ onesSet zj := (finEquivSet (onesSet zj) t).2
          have hzc : zj c = true := (mem_filter.1 hc_mem).2
          have hcS : c ∈ S := mem_image.2 ⟨t, ht, rfl⟩
          have hcUi : c ∉ U i := Finset.disjoint_right.1 hdisj hcS
          rw [subcubeProj_apply, topBit_apply]
          by_cases hcBj : c ∈ B j
          · change flipBlock (U i ∪ B j) x c = true
            rw [flipBlock_apply_of_mem (mem_union_right _ hcBj)]
            simpa [zj, flipBlock_apply_of_mem hcBj] using hzc
          · change flipBlock (U i ∪ B j) x c = true
            rw [flipBlock_apply_of_notMem (by simp [hcUi, hcBj])]
            simpa [zj, flipBlock_apply_of_notMem hcBj] using hzc
        have hval := hTcert _ hproj_top
        simpa [f_lo, subcubeRestrict_apply, hw_emb, subcubeEmbed_lower_top, zj] using hval
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ i, hij, hdisj⟩)
  calc ℓ = #(univ : Finset (Fin ℓ)) := (card_fin ℓ).symm
    _ ≤ #(insert j (goodCol ∪ bad)) := card_le_card hcover
    _ ≤ 1 + #(goodCol ∪ bad) := by have := card_insert_le j (goodCol ∪ bad); omega
    _ ≤ 1 + (#goodCol + #bad) := Nat.add_le_add_left (card_union_le _ _) 1
    _ ≤ 1 + #goodCol +
          8 * altBetween g (botBit m) zj * maxApproxNdegThird g ^ 2 := by
        have := hbad_le.trans hScard; omega

/-! ### Main bounded-alternation theorem and corollary (Theorem 2 & Corollary) -/

/-- **Theorem 2** (`alternating_number_proof_2`, Appendix A): for every Boolean function `f`
(not necessarily zebra), `bs(f) ≤ 16 * alt(f) * M(f)²`. -/
theorem blockSensitivity_le_sixteen_mul_alt_mul_maxApproxNdegThird_sq {n : ℕ}
    (f : BooleanFunction n) :
    blockSensitivity f ≤ 16 * alt f * maxApproxNdegThird f ^ 2 := by
  have hstrong : ∀ k : ℕ, ∀ {m : ℕ} (g : BooleanFunction m), alt g ≤ k →
      blockSensitivity g ≤ 16 * alt g * maxApproxNdegThird g ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro m g hg
      have hconst : Function.IsConst g := (alt_eq_zero_iff g).1 (Nat.le_zero.1 hg)
      have hcert : ∀ x, IsCertificate g x ∅ := fun x y _ => hconst y x
      have hC0 : certificateComplexity g = 0 :=
        Nat.le_zero.1 (Finset.sup_le fun x _ => certificateComplexityAt_le (hcert x))
      have hbs0 : blockSensitivity g = 0 :=
        Nat.le_zero.1 ((blockSensitivity_le_certificateComplexity g).trans_eq hC0)
      omega
    | succ k ih =>
      intro m g hg
      classical
      refine Finset.sup_le fun x _ => ?_
      -- Case 1: `alt(0ᵐ, x) ≥ 1`
      by_cases hlo : 1 ≤ altBetween g (botBit m) x
      · obtain ⟨m', h, x', halt_h, hM_h, hbs_h⟩ := exists_peel_lower 1 g x hlo
        have hih := (blockSensitivityAt_le_blockSensitivity h x').trans (ih h (by omega))
        have hih' : blockSensitivityAt h x' ≤ 16 * alt h * maxApproxNdegThird g ^ 2 :=
          hih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM_h 2))
        have hbound : 16 * alt h + 8 ≤ 16 * alt g := by omega
        calc blockSensitivityAt g x
            ≤ blockSensitivityAt h x' + 8 * 1 * maxApproxNdegThird g ^ 2 := hbs_h
          _ ≤ 16 * alt h * maxApproxNdegThird g ^ 2 + 8 * maxApproxNdegThird g ^ 2 := by
              have : 8 * 1 * maxApproxNdegThird g ^ 2 = 8 * maxApproxNdegThird g ^ 2 := by ring
              rw [this]; exact Nat.add_le_add_right hih' _
          _ = (16 * alt h + 8) * maxApproxNdegThird g ^ 2 := by ring
          _ ≤ 16 * alt g * maxApproxNdegThird g ^ 2 := Nat.mul_le_mul_right _ hbound
      -- Case 2: `alt(x, 1ᵐ) ≥ 1`
      by_cases hup : 1 ≤ altBetween g x (topBit m)
      · obtain ⟨m', h, x', halt_h, hM_h, hbs_h⟩ := exists_peel_upper g x hup
        have hih := (blockSensitivityAt_le_blockSensitivity h x').trans (ih h (by omega))
        have hih' : blockSensitivityAt h x' ≤ 16 * alt h * maxApproxNdegThird g ^ 2 :=
          hih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM_h 2))
        have hbound : 16 * alt h + 8 ≤ 16 * alt g := by omega
        calc blockSensitivityAt g x
            ≤ blockSensitivityAt h x' + 8 * 1 * maxApproxNdegThird g ^ 2 := hbs_h
          _ ≤ 16 * alt h * maxApproxNdegThird g ^ 2 + 8 * maxApproxNdegThird g ^ 2 := by
              have : 8 * 1 * maxApproxNdegThird g ^ 2 = 8 * maxApproxNdegThird g ^ 2 := by ring
              rw [this]; exact Nat.add_le_add_right hih' _
          _ = (16 * alt h + 8) * maxApproxNdegThird g ^ 2 := by ring
          _ ≤ 16 * alt g * maxApproxNdegThird g ^ 2 := Nat.mul_le_mul_right _ hbound
      -- Case 3: `alt(0ᵐ, x) = 0` and `alt(x, 1ᵐ) = 0`
      push Not at hlo hup
      have hlo0 : ∀ z, z ≤ x → g z = g x := fun z hzx => by
        have h0 := (altBetween_eq_zero_iff g (botBit_le x)).1 (Nat.lt_one_iff.1 hlo)
        rw [h0 z (botBit_le z) hzx, h0 x (botBit_le x) le_rfl]
      have hup0 : ∀ z, x ≤ z → g z = g x := fun z hxz =>
        (altBetween_eq_zero_iff g (le_topBit x)).1 (Nat.lt_one_iff.1 hup) z hxz (le_topBit z)
      set ℓ := blockSensitivityAt g x
      rcases Nat.eq_zero_or_pos ℓ with hℓ0 | hℓpos
      · omega
      have hne_fam : (sensitiveFamilies g x).Nonempty :=
        ⟨∅, mem_sensitiveFamilies.2 ⟨by simp, by simp⟩⟩
      obtain ⟨F₀, hF₀mem, hF₀card⟩ := Finset.exists_mem_eq_sup (sensitiveFamilies g x) hne_fam card
      have hF₀s : IsSensitiveFamily g x F₀ := mem_sensitiveFamilies.1 hF₀mem
      have hcardF₀ : #F₀ = ℓ := hF₀card.symm
      let eF : Fin ℓ ≃ F₀ := (Fintype.equivOfCardEq (by simp [hcardF₀])).symm
      have hex_min : ∀ i : Fin ℓ, ∃ B ⊆ (eF i).1, IsMinimalSensitiveBlock g x B := fun i =>
        (hF₀s.1 (eF i).1 (eF i).2).exists_isMinimalSensitiveBlock_subset
      choose B hBsub hBmin using hex_min
      have hBdisj : ∀ i j : Fin ℓ, i ≠ j → Disjoint (B i) (B j) := fun i j hij => by
        have hne_eF : (eF i).1 ≠ (eF j).1 := fun h => hij (eF.injective (Subtype.ext h))
        exact Disjoint.mono (hBsub i) (hBsub j) (hF₀s.2 (eF i).2 (eF j).2 hne_eF)
      let D : Fin ℓ → Block m := fun i => (B i).filter fun c => x c = false
      let U : Fin ℓ → Block m := fun i => (B i).filter fun c => x c = true
      have hDU_union (i : Fin ℓ) : D i ∪ U i = B i := by
        ext c; simp only [D, U, mem_union, mem_filter]; cases x c <;> simp
      have hDU_disj (i : Fin ℓ) : Disjoint (D i) (U i) := by
        rw [Finset.disjoint_left]
        intro c hcD hcU
        have h1 := (mem_filter.1 hcD).2; have h2 := (mem_filter.1 hcU).2
        rw [h1] at h2; exact Bool.noConfusion h2
      have hD_ne (i : Fin ℓ) : (D i).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hle : flipBlock (B i) x ≤ x := fun c => by
          by_cases hc : c ∈ B i
          · have hxt : x c = true := by
              cases hxc : x c with
              | true => rfl
              | false =>
                have : c ∈ D i := mem_filter.2 ⟨hc, hxc⟩
                rw [hemp] at this; exact absurd this (notMem_empty c)
            simp [flipBlock_apply_of_mem hc, hxt]
          · simp [flipBlock_apply_of_notMem hc]
        exact (hBmin i).1 (hlo0 _ hle)
      have hU_ne (i : Fin ℓ) : (U i).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hle : x ≤ flipBlock (B i) x := fun c => by
          by_cases hc : c ∈ B i
          · have hxf : x c = false := by
              cases hxc : x c with
              | false => rfl
              | true =>
                have : c ∈ U i := mem_filter.2 ⟨hc, hxc⟩
                rw [hemp] at this; exact absurd this (notMem_empty c)
            simp [flipBlock_apply_of_mem hc, hxf]
          · simp [flipBlock_apply_of_notMem hc]
        exact (hBmin i).1 (hup0 _ hle)
      have hD_ssub (i : Fin ℓ) : D i ⊂ B i := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨filter_subset _ _, fun heq => ?_⟩
        obtain ⟨c, hcU⟩ := hU_ne i
        have hcB : c ∈ B i := (mem_filter.1 hcU).1
        rw [← heq] at hcB
        exact Finset.disjoint_left.1 (hDU_disj i) hcB hcU
      have hU_ssub (i : Fin ℓ) : U i ⊂ B i := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨filter_subset _ _, fun heq => ?_⟩
        obtain ⟨c, hcD⟩ := hD_ne i
        have hcB : c ∈ B i := (mem_filter.1 hcD).1
        rw [← heq] at hcB
        exact Finset.disjoint_left.1 (hDU_disj i) hcD hcB
      have hgD (i : Fin ℓ) : g (flipBlock (D i) x) = g x :=
        not_not.1 ((hBmin i).2 (D i) (hD_ssub i))
      have hgU (i : Fin ℓ) : g (flipBlock (U i) x) = g x :=
        not_not.1 ((hBmin i).2 (U i) (hU_ssub i))
      have hB_le_D (i : Fin ℓ) : flipBlock (B i) x ≤ flipBlock (D i) x := fun c => by
        by_cases hcD : c ∈ D i
        · have hcB : c ∈ B i := (mem_filter.1 hcD).1
          simp [flipBlock_apply_of_mem hcB, flipBlock_apply_of_mem hcD]
        · by_cases hcB : c ∈ B i
          · have hxt : x c = true := by
              cases hxc : x c with
              | true => rfl
              | false => exact absurd (mem_filter.2 ⟨hcB, hxc⟩) hcD
            simp [flipBlock_apply_of_mem hcB, flipBlock_apply_of_notMem hcD, hxt]
          · simp [flipBlock_apply_of_notMem hcB, flipBlock_apply_of_notMem hcD]
      have hU_le_B (i : Fin ℓ) : flipBlock (U i) x ≤ flipBlock (B i) x := fun c => by
        by_cases hcU : c ∈ U i
        · have hcB : c ∈ B i := (mem_filter.1 hcU).1
          simp [flipBlock_apply_of_mem hcB, flipBlock_apply_of_mem hcU]
        · by_cases hcB : c ∈ B i
          · have hxf : x c = false := by
              cases hxc : x c with
              | false => rfl
              | true => exact absurd (mem_filter.2 ⟨hcB, hxc⟩) hcU
            simp [flipBlock_apply_of_mem hcB, flipBlock_apply_of_notMem hcU, hxf]
          · simp [flipBlock_apply_of_notMem hcB, flipBlock_apply_of_notMem hcU]
      let L : Fin ℓ → ℕ := fun i => altBetween g (botBit m) (flipBlock (B i) x)
      let R : Fin ℓ → ℕ := fun i => altBetween g (flipBlock (B i) x) (topBit m)
      set Msq := maxApproxNdegThird g ^ 2
      have hD_upper (i : Fin ℓ) :
          blockSensitivityAt g (flipBlock (D i) x) + 8 * (L i + 1) * Msq ≤
            16 * alt g * Msq := by
        have hstep1 : 1 ≤ altBetween g (flipBlock (B i) x) (flipBlock (D i) x) :=
          altBetween_ge_one_of_ne g (hB_le_D i) (by rw [hgD i]; exact (hBmin i).1)
        have hadd := altBetween_add_le g (botBit_le (flipBlock (B i) x)) (hB_le_D i)
        have haltD : L i + 1 ≤ altBetween g (botBit m) (flipBlock (D i) x) := by
          dsimp only [L]; omega
        obtain ⟨m', h, x', halt_h, hM_h, hbs_h⟩ :=
          exists_peel_lower (L i + 1) g (flipBlock (D i) x) haltD
        have hih := (blockSensitivityAt_le_blockSensitivity h x').trans (ih h (by omega))
        have hih' : blockSensitivityAt h x' ≤ 16 * alt h * Msq :=
          hih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM_h 2))
        have hsum_le : 16 * alt h + 16 * (L i + 1) ≤ 16 * alt g := by omega
        calc blockSensitivityAt g (flipBlock (D i) x) + 8 * (L i + 1) * Msq
            ≤ (blockSensitivityAt h x' + 8 * (L i + 1) * Msq) + 8 * (L i + 1) * Msq :=
              Nat.add_le_add_right hbs_h _
          _ ≤ (16 * alt h * Msq + 8 * (L i + 1) * Msq) + 8 * (L i + 1) * Msq :=
              Nat.add_le_add_right (Nat.add_le_add_right hih' _) _
          _ = (16 * alt h + 16 * (L i + 1)) * Msq := by ring
          _ ≤ 16 * alt g * Msq := Nat.mul_le_mul_right _ hsum_le
      have hU_upper (i : Fin ℓ) :
          blockSensitivityAt g (flipBlock (U i) x) + 8 * (R i + 1) * Msq ≤
            16 * alt g * Msq := by
        have hstep1 : 1 ≤ altBetween g (flipBlock (U i) x) (flipBlock (B i) x) :=
          altBetween_ge_one_of_ne g (hU_le_B i) (by rw [hgU i]; exact (hBmin i).1.symm)
        have hadd := altBetween_add_le g (hU_le_B i) (le_topBit (flipBlock (B i) x))
        have haltU : R i + 1 ≤ altBetween g (flipBlock (U i) x) (topBit m) := by
          dsimp only [R]; omega
        obtain ⟨m', h, x', halt_h, hM_h, hbs_h⟩ :=
          exists_peel_upper g (flipBlock (U i) x) haltU
        have hih := (blockSensitivityAt_le_blockSensitivity h x').trans (ih h (by omega))
        have hih' : blockSensitivityAt h x' ≤ 16 * alt h * Msq :=
          hih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM_h 2))
        have hsum_le : 16 * alt h + 16 * (R i + 1) ≤ 16 * alt g := by omega
        calc blockSensitivityAt g (flipBlock (U i) x) + 8 * (R i + 1) * Msq
            ≤ (blockSensitivityAt h x' + 8 * (R i + 1) * Msq) + 8 * (R i + 1) * Msq :=
              Nat.add_le_add_right hbs_h _
          _ ≤ (16 * alt h * Msq + 8 * (R i + 1) * Msq) + 8 * (R i + 1) * Msq :=
              Nat.add_le_add_right (Nat.add_le_add_right hih' _) _
          _ = (16 * alt h + 16 * (R i + 1)) * Msq := by ring
          _ ≤ 16 * alt g * Msq := Nat.mul_le_mul_right _ hsum_le
      have hswapD :
          ∑ j : Fin ℓ, #(univ.filter fun i : Fin ℓ =>
              i ≠ j ∧ g (flipBlock (D i ∪ B j) x) = g (flipBlock (B j) x)) =
          ∑ i : Fin ℓ, #(univ.filter fun j : Fin ℓ =>
              j ≠ i ∧ g (flipBlock (D i ∪ B j) x) = g (flipBlock (B j) x)) := by
        simp only [card_filter]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        by_cases h : i = j
        · subst h; simp
        · have h' : j ≠ i := Ne.symm h
          simp [h, h']
      have hswapU :
          ∑ j : Fin ℓ, #(univ.filter fun i : Fin ℓ =>
              i ≠ j ∧ g (flipBlock (U i ∪ B j) x) = g (flipBlock (B j) x)) =
          ∑ i : Fin ℓ, #(univ.filter fun j : Fin ℓ =>
              j ≠ i ∧ g (flipBlock (U i ∪ B j) x) = g (flipBlock (B j) x)) := by
        simp only [card_filter]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        by_cases h : i = j
        · subst h; simp
        · have h' : j ≠ i := Ne.symm h
          simp [h, h']
      have hsum_lb : 2 * ℓ * ℓ ≤
          (∑ i : Fin ℓ, blockSensitivityAt g (flipBlock (D i) x)) +
          (∑ i : Fin ℓ, blockSensitivityAt g (flipBlock (U i) x)) +
          (∑ i : Fin ℓ, 8 * L i * Msq) + (∑ i : Fin ℓ, 8 * R i * Msq) := by
        have h1 := sum_le_sum fun j (_ : j ∈ univ) => col_bound_D g x B j hBdisj
        have h2 := sum_le_sum fun j (_ : j ∈ univ) => col_bound_U g x B j hBdisj
        simp only [sum_const, card_fin, smul_eq_mul, sum_add_distrib, mul_one] at h1 h2
        rw [hswapD] at h1
        rw [hswapU] at h2
        have hbsD : (∑ i : Fin ℓ, #(univ.filter fun j : Fin ℓ =>
              j ≠ i ∧ g (flipBlock (D i ∪ B j) x) = g (flipBlock (B j) x))) + ℓ ≤
            ∑ i : Fin ℓ, blockSensitivityAt g (flipBlock (D i) x) := by
          have := sum_le_sum fun i (_ : i ∈ univ) =>
            bs_lb_of_good_blocks g x B D U i hBmin hBdisj (filter_subset _ _) (filter_subset _ _)
              (hU_ne i) (hDU_disj i) (hDU_union i) (hgD i)
          simpa [sum_add_distrib] using this
        have hbsU : (∑ i : Fin ℓ, #(univ.filter fun j : Fin ℓ =>
              j ≠ i ∧ g (flipBlock (U i ∪ B j) x) = g (flipBlock (B j) x))) + ℓ ≤
            ∑ i : Fin ℓ, blockSensitivityAt g (flipBlock (U i) x) := by
          have := sum_le_sum fun i (_ : i ∈ univ) =>
            bs_lb_of_good_blocks g x B U D i hBmin hBdisj (filter_subset _ _) (filter_subset _ _)
              (hD_ne i) (hDU_disj i).symm (by rw [union_comm, hDU_union i]) (hgU i)
          simpa [sum_add_distrib] using this
        have h2ll : 2 * ℓ * ℓ = ℓ * ℓ + ℓ * ℓ := by ring
        dsimp only [L, R, Msq] at *
        omega
      have hsum_ub :
          (∑ i : Fin ℓ, blockSensitivityAt g (flipBlock (D i) x)) +
          (∑ i : Fin ℓ, blockSensitivityAt g (flipBlock (U i) x)) +
          (∑ i : Fin ℓ, 8 * L i * Msq) + (∑ i : Fin ℓ, 8 * R i * Msq) ≤
          32 * ℓ * alt g * Msq := by
        have h1 : ∑ i : Fin ℓ, (blockSensitivityAt g (flipBlock (D i) x) + 8 * (L i + 1) * Msq) ≤
            ∑ _i : Fin ℓ, (16 * alt g * Msq) :=
          sum_le_sum fun i _ => hD_upper i
        have h2 : ∑ i : Fin ℓ, (blockSensitivityAt g (flipBlock (U i) x) + 8 * (R i + 1) * Msq) ≤
            ∑ _i : Fin ℓ, (16 * alt g * Msq) :=
          sum_le_sum fun i _ => hU_upper i
        have hLle : ∑ i : Fin ℓ, 8 * L i * Msq ≤ ∑ i : Fin ℓ, 8 * (L i + 1) * Msq :=
          sum_le_sum fun i _ => Nat.mul_le_mul_right Msq (Nat.mul_le_mul_left 8 (Nat.le_succ _))
        have hRle : ∑ i : Fin ℓ, 8 * R i * Msq ≤ ∑ i : Fin ℓ, 8 * (R i + 1) * Msq :=
          sum_le_sum fun i _ => Nat.mul_le_mul_right Msq (Nat.mul_le_mul_left 8 (Nat.le_succ _))
        simp only [sum_add_distrib, sum_const, card_fin, smul_eq_mul] at h1 h2
        have h32 : ℓ * (16 * alt g * Msq) + ℓ * (16 * alt g * Msq) = 32 * ℓ * alt g * Msq := by
          ring
        omega
      have hcancel : 2 * ℓ * ℓ ≤ 2 * ℓ * (16 * alt g * Msq) := by
        have hle := hsum_lb.trans hsum_ub
        have h32 : 32 * ℓ * alt g * Msq = 2 * ℓ * (16 * alt g * Msq) := by ring
        omega
      exact Nat.le_of_mul_le_mul_left hcancel (by omega)
  exact hstrong (alt f) f le_rfl

/-- **Corollary `cor:bounded-alt-D`** (`ε = 1/3` explicit form): for every Boolean function `f`,
`D(f) ≤ 4096 * alt(f)³ * M(f)⁶`. -/
theorem complexity_le_of_alt {n : ℕ} (f : BooleanFunction n) :
    complexity f ≤ 4096 * alt f ^ 3 * maxApproxNdegThird f ^ 6 := by
  have hbs := blockSensitivity_le_sixteen_mul_alt_mul_maxApproxNdegThird_sq f
  calc complexity f ≤ blockSensitivity f ^ 3 := complexity_le_blockSensitivity_pow_three f
    _ ≤ (16 * alt f * maxApproxNdegThird f ^ 2) ^ 3 := Nat.pow_le_pow_left hbs 3
    _ = 4096 * alt f ^ 3 * maxApproxNdegThird f ^ 6 := by ring

/-- **Corollary `cor:bounded-alt-D`** (general `0 < ε < 1`): for every fixed `0 < ε < 1`, there
exists `C > 0` such that every Boolean function `f` satisfies `D(f) ≤ C * alt(f)³ * M_ε(f)⁶`. -/
theorem complexity_le_of_alt_eps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (f : BooleanFunction n),
      (complexity f : ℝ) ≤ C * (alt f : ℝ) ^ 3 * (maxApproxNdeg ε f : ℝ) ^ 6 := by
  obtain ⟨k, _, _, hM_amp⟩ := exists_amp_const hε0 hε1
  refine ⟨4096 * (k : ℝ) ^ 6, by positivity, fun f => ?_⟩
  have h1 := complexity_le_of_alt f
  have h2 := hM_amp f
  have h3 : complexity f ≤ 4096 * alt f ^ 3 * (k * maxApproxNdeg ε f) ^ 6 :=
    h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 6))
  have h3R : (complexity f : ℝ) ≤
      4096 * (alt f : ℝ) ^ 3 * ((k : ℝ) * (maxApproxNdeg ε f : ℝ)) ^ 6 := by
    exact_mod_cast h3
  calc (complexity f : ℝ)
      ≤ 4096 * (alt f : ℝ) ^ 3 * ((k : ℝ) * (maxApproxNdeg ε f : ℝ)) ^ 6 := h3R
    _ = 4096 * (k : ℝ) ^ 6 * (alt f : ℝ) ^ 3 * (maxApproxNdeg ε f : ℝ) ^ 6 := by ring

end Papers.arxiv_2605_23336
