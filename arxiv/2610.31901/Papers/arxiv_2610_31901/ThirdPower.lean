module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Chau, Tai Huy Ha, Thanh Vu,
   "Associated primes and v-numbers of integral closures of powers of edge ideals",
   arXiv:2610.31901, https://arxiv.org/abs/2610.31901. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31901.Defs
public import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds

import Mathlib.Algebra.BigOperators.Finprod

/-!
# Third-Power Associated Primes and v-Numbers for Edge Ideals (`arXiv:2610.31901`)

Proves Theorem 3.1 of Chau–Hà–Vu (*Associated primes and v-numbers of
integral closures of powers of edge ideals*, `arXiv:2610.31901`):
- `two_mul_matchingNumber_eq_maxMatchedOn`: `2 * H.matchingNumber = H.maxMatchedOn Finset.univ`.
- `mem_integralClosure_edgeIdeal_cube_iff` (`[MV, Theorem 2.10]` for `t = 3`): proved via
  Gallai–Edmonds on `parallelGraph G a`.
- `thm_third_power_colon`, `thm_third_power_colon_monomial`, `thm_third_power_ass`,
  `localVNumber_edgeIdeal_cube_le_integralClosure`, `thm_third_power_vNumber`.

## Source correspondence

Section 3 of
`VnumberIntegralClosures.tex` (`arXiv:2610.31901`, lines 245–268).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_31901

open MvPolynomial SimpleGraph

/-! ### 1. Matching Number and Gallai–Edmonds Maximum Matched Count -/

section MatchingBridge

private lemma exists_cliqueUnion_of_isMatchOn_aux {W : Type*} {H : SimpleGraph W} :
    ∀ (n : ℕ) (S : Finset W) (m : W → Option W), S.card = n → H.IsMatchOn S m →
      ∃ (k : ℕ) (f g : Fin k → W), matchedOn S m = 2 * k ∧
        Function.Injective f ∧ Function.Injective g ∧ (∀ i j, f i ≠ g j) ∧
        (∀ i, f i ∈ S ∧ g i ∈ S ∧ H.Adj (f i) (g i)) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S m hSn hm
    by_cases h0 : matchedOn S m = 0
    · exact ⟨0, Fin.elim0, Fin.elim0, by simp [h0], fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    · obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      obtain ⟨huS, hmu⟩ := Finset.mem_filter.mp hu
      obtain ⟨v, huv⟩ := Option.isSome_iff_exists.mp hmu
      have hvS := (hm.1 u v huv).2.1; have hadj := (hm.1 u v huv).2.2
      have hvu := hm.2 u v huv; have hne := H.ne_of_adj hadj
      let S' : Finset W := (S.erase u).erase v
      let m' : W → Option W := fun x ↦ if x = u ∨ x = v then none else m x
      have hm'_eq : ∀ {x y}, m' x = some y → x ≠ u ∧ x ≠ v ∧ m x = some y := fun {x y} hxy ↦ by
        by_cases hx : x = u ∨ x = v
        · simp [m', hx] at hxy
        · simp only [m', hx, ↓reduceIte] at hxy
          exact ⟨fun h ↦ hx (.inl h), fun h ↦ hx (.inr h), hxy⟩
      have hm' : H.IsMatchOn S' m' := by
        have hyn : ∀ {x y}, m' x = some y → y ≠ u ∧ y ≠ v := fun {x y} hxy ↦ by
          obtain ⟨hxu, hxv, hmx⟩ := hm'_eq hxy
          exact ⟨fun hy ↦ hxv (Option.some.inj ((hm.2 x y hmx).symm.trans (hy ▸ huv))),
            fun hy ↦ hxu (Option.some.inj ((hm.2 x y hmx).symm.trans (hy ▸ hvu)))⟩
        refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
        · obtain ⟨hxu, hxv, hmx⟩ := hm'_eq hxy; obtain ⟨hyu, hyv⟩ := hyn hxy
          exact ⟨Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, (hm.1 x y hmx).1⟩⟩,
            Finset.mem_erase.mpr ⟨hyv, Finset.mem_erase.mpr ⟨hyu, (hm.1 x y hmx).2.1⟩⟩,
            (hm.1 x y hmx).2.2⟩
        · obtain ⟨_, _, hmx⟩ := hm'_eq hxy; obtain ⟨hyu, hyv⟩ := hyn hxy
          simp [m', hyu, hyv, hm.2 x y hmx]
      have hu_notS' : u ∉ S' := by simp [S']
      have hv_notS' : v ∉ S' := by simp [S']
      have hfilt : S.filter (fun x ↦ (m x).isSome) =
          insert u (insert v (S'.filter fun x ↦ (m' x).isSome)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, S']
        by_cases hxu : x = u
        · subst hxu; simp [huS, huv]
        · by_cases hxv : x = v
          · subst hxv; simp [hvS, hvu, hne.symm]
          · simp [m', hxu, hxv, Finset.mem_erase]
      have hcard_eq : matchedOn S m = matchedOn S' m' + 2 := by
        rw [matchedOn_def, hfilt, Finset.card_insert_of_notMem (by simp [hne, hu_notS']),
          Finset.card_insert_of_notMem (by simp [hv_notS'])]; rfl
      have hS'lt : S'.card < n := by
        have := Finset.card_erase_lt_of_mem huS
        have : S'.card ≤ (S.erase u).card := Finset.card_erase_le; omega
      obtain ⟨k, f', g', hkc, hf', hg', hfg', hmem'⟩ := ih S'.card hS'lt S' m' rfl hm'
      refine ⟨k + 1, Fin.snoc f' u, Fin.snoc g' v, by omega, ?_, ?_, ?_, ?_⟩
      · intro i j hij; induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        · rfl
        · exact False.elim (hu_notS' (hij ▸ (hmem' _).1))
        · exact False.elim (hu_notS' (hij.symm ▸ (hmem' _).1))
        · exact congrArg Fin.castSucc (hf' hij)
      · intro i j hij; induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        · rfl
        · exact False.elim (hv_notS' (hij ▸ (hmem' _).2.1))
        · exact False.elim (hv_notS' (hij.symm ▸ (hmem' _).2.1))
        · exact congrArg Fin.castSucc (hg' hij)
      · intro i j hij; induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        · exact hne hij
        · exact hu_notS' (hij ▸ (hmem' _).2.1)
        · exact hv_notS' (hij.symm ▸ (hmem' _).1)
        · exact hfg' _ _ hij
      · intro i; induction i using Fin.lastCases with
        | last => simp [Fin.snoc_last, huS, hvS, hadj]
        | cast i =>
          have h := hmem' i; simp only [Fin.snoc_castSucc]
          exact ⟨Finset.erase_subset _ _ (Finset.erase_subset _ _ h.1),
            Finset.erase_subset _ _ (Finset.erase_subset _ _ h.2.1), h.2.2⟩

/-- For every finite simple graph `H`, twice the matching number equals `H.maxMatchedOn univ`. -/
theorem two_mul_matchingNumber_eq_maxMatchedOn {W : Type*} [Fintype W] (H : SimpleGraph W) :
    2 * H.matchingNumber = H.maxMatchedOn Finset.univ := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨f, g, hf, hg, hfg, hadj⟩ :=
      cliqueUnion_two_isContained_iff.mp (cliqueUnion_two_isContained_matchingNumber H)
    let k := H.matchingNumber
    let m : W → Option W := fun x ↦
      if hx : ∃ i : Fin k, f i = x then some (g hx.choose)
      else if hy : ∃ i : Fin k, g i = x then some (f hy.choose) else none
    have hm : H.IsMatchOn Finset.univ m := by
      refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
      · dsimp only [m] at hxy; split_ifs at hxy with hx hy
        · cases hxy; exact ⟨Finset.mem_univ _, Finset.mem_univ _,
            (congrArg (fun z ↦ H.Adj z (g hx.choose)) hx.choose_spec).mp (hadj hx.choose)⟩
        · cases hxy; exact ⟨Finset.mem_univ _, Finset.mem_univ _,
            (congrArg (fun z ↦ H.Adj z (f hy.choose)) hy.choose_spec).mp (hadj hy.choose).symm⟩
      · dsimp only [m] at hxy ⊢; split_ifs at hxy with hx hy
        · cases hxy
          have hnf : ¬ ∃ j : Fin k, f j = g hx.choose := fun ⟨j, hj⟩ ↦ hfg j hx.choose hj
          have hgy : ∃ j : Fin k, g j = g hx.choose := ⟨hx.choose, rfl⟩
          simp only [hnf, ↓reduceDIte, hgy]; rw [hg hgy.choose_spec, hx.choose_spec]
        · cases hxy
          have hfx : ∃ j : Fin k, f j = f hy.choose := ⟨hy.choose, rfl⟩
          simp only [hfx, ↓reduceDIte]; rw [hf hfx.choose_spec, hy.choose_spec]
    have hfilt : Finset.univ.filter (fun x ↦ (m x).isSome) =
        Finset.univ.image f ∪ Finset.univ.image g := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image]
      refine ⟨fun hs ↦ ?_, ?_⟩
      · dsimp only [m] at hs; split_ifs at hs with hx hy
        · exact Or.inl ⟨hx.choose, hx.choose_spec⟩
        · exact Or.inr ⟨hy.choose, hy.choose_spec⟩
        · simp at hs
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · simp [m, show ∃ j : Fin k, f j = f i from ⟨i, rfl⟩]
        · have hnf : ¬ ∃ j : Fin k, f j = g i := fun ⟨j, hj⟩ ↦ hfg j i hj
          simp [m, hnf, show ∃ j : Fin k, g j = g i from ⟨i, rfl⟩]
    have hdisj : Disjoint (Finset.univ.image f) (Finset.univ.image g) :=
      Finset.disjoint_left.mpr fun x hx hy ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy; exact hfg i j hj.symm
    have hcard : matchedOn Finset.univ m = 2 * k := by
      rw [matchedOn_def, hfilt, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ hf, Finset.card_image_of_injective _ hg,
        Finset.card_univ, Fintype.card_fin]; omega
    exact hcard ▸ matchedOn_le_maxMatchedOn hm
  · obtain ⟨m, hm, hmax⟩ := H.exists_isMatchOn_maxMatchedOn Finset.univ
    obtain ⟨k, f, g, hkc, hf, hg, hfg, hmem⟩ :=
      exists_cliqueUnion_of_isMatchOn_aux Finset.univ.card Finset.univ m rfl hm
    have hk_le := le_matchingNumber_iff.mpr (cliqueUnion_two_isContained_iff.mpr
      ⟨f, g, hf, hg, hfg, fun i ↦ (hmem i).2.2⟩)
    omega

end MatchingBridge

/-! ### 2. Integral Closure of the Third Power of an Edge Ideal -/

section ThirdPowerIntegralClosure

private lemma sum_single_one_apply {V : Type*} [DecidableEq V] (S : Finset V) (w : V) :
    (∑ v ∈ S, (Finsupp.single v 1 : V →₀ ℕ)) w = if w ∈ S then 1 else 0 := by
  have hlin := map_sum (Finsupp.lapply w : (V →₀ ℕ) →ₗ[ℕ] ℕ)
    (fun v ↦ (Finsupp.single v 1 : V →₀ ℕ)) S
  change (∑ v ∈ S, (Finsupp.single v 1 : V →₀ ℕ)) w = _ at hlin
  rw [hlin]; simp only [Finsupp.lapply_apply]; split_ifs with hw
  · rw [Finset.sum_eq_single w (fun v _ hvw ↦ Finsupp.single_eq_of_ne hvw.symm)
      (fun h ↦ False.elim (h hw)), Finsupp.single_eq_same]
  · exact Finset.sum_eq_zero fun v hv ↦ Finsupp.single_eq_of_ne (fun h ↦ hw (h ▸ hv))

private lemma mem_edgeIdeal_cube_of_three_edges {V k : Type*} [CommRing k]
    {G : SimpleGraph V} {δ : V →₀ ℕ} {u₁ v₁ u₂ v₂ u₃ v₃ : V}
    (h1 : G.Adj u₁ v₁) (h2 : G.Adj u₂ v₂) (h3 : G.Adj u₃ v₃)
    (hle : Finsupp.single u₁ 1 + Finsupp.single v₁ 1 +
      (Finsupp.single u₂ 1 + Finsupp.single v₂ 1) +
      (Finsupp.single u₃ 1 + Finsupp.single v₃ 1) ≤ δ) :
    monomial δ (1 : k) ∈ G.edgeIdeal k ^ 3 := by
  have hprod : (X u₁ * X v₁) * (X u₂ * X v₂) * (X u₃ * X v₃ : MvPolynomial V k) ∈
      G.edgeIdeal k ^ 3 := by
    rw [pow_succ, pow_two]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (mul_X_mem_edgeIdeal_of_adj k h1)
      (mul_X_mem_edgeIdeal_of_adj k h2)) (mul_X_mem_edgeIdeal_of_adj k h3)
  have hmon : (X u₁ * X v₁) * (X u₂ * X v₂) * (X u₃ * X v₃ : MvPolynomial V k) =
      monomial (Finsupp.single u₁ 1 + Finsupp.single v₁ 1 +
        (Finsupp.single u₂ 1 + Finsupp.single v₂ 1) +
        (Finsupp.single u₃ 1 + Finsupp.single v₃ 1)) (1 : k) := by
    simp only [X, monomial_mul_monomial, mul_one]
  exact monomial_one_mem_of_le hle (hmon ▸ hprod)

private lemma mem_integralClosure_edgeIdeal_cube_of_triangles {V k : Type*} [CommRing k]
    [DecidableEq V] {G : SimpleGraph V} {a : V →₀ ℕ} {C D : Finset V}
    (hC : C.card = 3) (hD : D.card = 3) (hCcl : G.IsClique (C : Set V))
    (hDcl : G.IsClique (D : Set V)) (hdisj : ∀ c ∈ C, ∀ d ∈ D, c ≠ d)
    (ha : ∀ v ∈ C ∪ D, 1 ≤ a v) :
    monomial a (1 : k) ∈ (G.edgeIdeal k ^ 3).integralClosureIdeal := by
  obtain ⟨c₁, c₂, c₃, hc₁₂, hc₁₃, hc₂₃, rfl⟩ := Finset.card_eq_three.mp hC
  obtain ⟨d₁, d₂, d₃, hd₁₂, hd₁₃, hd₂₃, rfl⟩ := Finset.card_eq_three.mp hD
  have hmemC : (X c₁ * X c₂) * (X c₂ * X c₃) * (X c₃ * X c₁ : MvPolynomial V k) ∈
      G.edgeIdeal k ^ 3 := by
    rw [pow_succ, pow_two]; exact Ideal.mul_mem_mul (Ideal.mul_mem_mul
      (mul_X_mem_edgeIdeal_of_adj k (hCcl (by simp) (by simp) hc₁₂))
      (mul_X_mem_edgeIdeal_of_adj k (hCcl (by simp) (by simp) hc₂₃)))
      (mul_X_mem_edgeIdeal_of_adj k (hCcl (by simp) (by simp) hc₁₃.symm))
  have hmemD : (X d₁ * X d₂) * (X d₂ * X d₃) * (X d₃ * X d₁ : MvPolynomial V k) ∈
      G.edgeIdeal k ^ 3 := by
    rw [pow_succ, pow_two]; exact Ideal.mul_mem_mul (Ideal.mul_mem_mul
      (mul_X_mem_edgeIdeal_of_adj k (hDcl (by simp) (by simp) hd₁₂))
      (mul_X_mem_edgeIdeal_of_adj k (hDcl (by simp) (by simp) hd₂₃)))
      (mul_X_mem_edgeIdeal_of_adj k (hDcl (by simp) (by simp) hd₁₃.symm))
  let m : MvPolynomial V k := (X c₁ * X c₂ * X c₃) * (X d₁ * X d₂ * X d₃)
  have hm_int := Ideal.pow_mem_pow_imp_mem_integralClosureIdeal (n := 2) (by decide) (by
    have heq : m ^ 2 = ((X c₁ * X c₂) * (X c₂ * X c₃) * (X c₃ * X c₁)) *
        ((X d₁ * X d₂) * (X d₂ * X d₃) * (X d₃ * X d₁)) := by dsimp only [m]; ring
    rw [heq, pow_two]; exact Ideal.mul_mem_mul hmemC hmemD)
  have hdisj' : Disjoint ({c₁, c₂, c₃} : Finset V) {d₁, d₂, d₃} :=
    Finset.disjoint_left.mpr fun c hc hd ↦ hdisj c hc c hd rfl
  have hm_eq : m = monomial (∑ v ∈ ({c₁, c₂, c₃} ∪ {d₁, d₂, d₃} : Finset V),
      Finsupp.single v 1) (1 : k) := by
    rw [Finset.sum_union hdisj', Finset.sum_insert (by simp [hc₁₂, hc₁₃]), Finset.sum_pair hc₂₃,
      Finset.sum_insert (by simp [hd₁₂, hd₁₃]), Finset.sum_pair hd₂₃]
    dsimp only [m]; simp only [X, monomial_mul_monomial, mul_one]; congr 1; abel_nf
  have hle : ∑ v ∈ ({c₁, c₂, c₃} ∪ {d₁, d₂, d₃} : Finset V), Finsupp.single v 1 ≤ a := fun w ↦ by
    rw [sum_single_one_apply]; split_ifs with hw
    · exact ha w hw
    · exact Nat.zero_le _
  exact monomial_one_mem_of_le hle (hm_eq ▸ hm_int)

private lemma fracMatchingNum_le_gallaiEdmonds_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) (a : V →₀ ℕ) :
    2 * fracMatchingNum G a ≤ ((parallelGraph G a).maxMatchedOn Finset.univ : ℝ) +
      (((parallelGraph G a).gallaiEdmondsComps Finset.univ).filter fun K ↦ 3 ≤ K.card).card := by
  classical
  let H := parallelGraph G a; let S : Finset (Σ v : V, Fin (a v)) := Finset.univ
  let D := H.gallaiEdmondsD S; let A := H.gallaiEdmondsA S
  let Comps := H.gallaiEdmondsComps S; let CompsEq1 := Comps.filter fun K ↦ K.card = 1
  let CompsGe3 := Comps.filter fun K ↦ 3 ≤ K.card; let C := S \ (D ∪ A)
  obtain ⟨hodd, hstruc⟩ := H.gallai_edmonds_structure S
  obtain ⟨hCbasic, hCclosed, hCdisj, hCun⟩ := H.gallaiEdmondsComps_props S
  have hCdisj' : (Comps : Set (Finset (Σ v : V, Fin (a v)))).PairwiseDisjoint id := hCdisj
  have hD_un : Comps.biUnion id = D := hCun
  let yW : (Σ v : V, Fin (a v)) → ℝ := fun x ↦
    if x ∈ A then 1 else if ∃ K ∈ Comps, x ∈ K ∧ K.card = 1 then 0 else (1 / 2 : ℝ)
  have hyW_nonneg : ∀ x, 0 ≤ yW x := fun x ↦ by dsimp only [yW]; split_ifs <;> norm_num
  have hyW_adj : ∀ x₁ x₂, H.Adj x₁ x₂ → 1 ≤ yW x₁ + yW x₂ := fun x₁ x₂ hadj ↦ by
    by_cases hx₁A : x₁ ∈ A
    · have := hyW_nonneg x₂; simp only [yW, hx₁A, ↓reduceIte]; linarith
    · by_cases hx₂A : x₂ ∈ A
      · have := hyW_nonneg x₁; simp only [yW, hx₂A, ↓reduceIte]; linarith
      · have hnot1 : ∀ u v, H.Adj u v → u ∉ A → v ∉ A →
            ¬ ∃ K ∈ Comps, u ∈ K ∧ K.card = 1 := by
          rintro u v huv _ hvA ⟨K, hK, huK, hK1⟩
          by_cases hvD : v ∈ D
          · have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr
              ⟨huK, Finset.singleton_subset_iff.mpr (hCclosed K hK u huK v hvD huv)⟩)
            rw [Finset.card_pair (H.ne_of_adj huv), hK1] at hle; omega
          · exact hvA (mem_gallaiEdmondsA.mpr
              ⟨Finset.mem_univ _, hvD, u, (hCbasic K hK).2.1 huK, huv⟩)
        have h1 : yW x₁ = 1 / 2 := by
          simp only [yW, hx₁A, ↓reduceIte, hnot1 x₁ x₂ hadj hx₁A hx₂A]
        have h2 : yW x₂ = 1 / 2 := by
          simp only [yW, hx₂A, ↓reduceIte, hnot1 x₂ x₁ hadj.symm hx₂A hx₁A]
        linarith
  let y : V → ℝ := fun v ↦
    if hv : 0 < a v then Finset.univ.inf' ⟨⟨0, hv⟩, Finset.mem_univ _⟩ fun i ↦ yW ⟨v, i⟩ else 1
  have hy_nonneg : ∀ v, 0 ≤ y v := fun v ↦ by
    dsimp only [y]; split_ifs
    · exact Finset.le_inf' _ _ fun i _ ↦ hyW_nonneg ⟨v, i⟩
    · exact zero_le_one
  have hy_poly : y ∈ coveringPolyhedron G := mem_coveringPolyhedron_iff.mpr ⟨hy_nonneg, by
    intro u v huv
    by_cases hau : a u = 0
    · have := hy_nonneg v; simp [y, hau]; linarith
    · by_cases hav : a v = 0
      · have := hy_nonneg u; simp [y, hav]; linarith
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf'
          ⟨⟨0, Nat.pos_of_ne_zero hau⟩, Finset.mem_univ _⟩ (fun i ↦ yW ⟨u, i⟩)
        obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf'
          ⟨⟨0, Nat.pos_of_ne_zero hav⟩, Finset.mem_univ _⟩ (fun j ↦ yW ⟨v, j⟩)
        have hyu : y u = yW ⟨u, i₀⟩ := by simp [y, Nat.pos_of_ne_zero hau, hi₀]
        have hyv : y v = yW ⟨v, j₀⟩ := by simp [y, Nat.pos_of_ne_zero hav, hj₀]
        rw [hyu, hyv]; exact hyW_adj ⟨u, i₀⟩ ⟨v, j₀⟩ ((parallelGraph_adj G a _ _).mpr huv)⟩
  have hsum_le : ∑ᶠ v : V, (a v : ℝ) * y v ≤ ∑ x : Σ v : V, Fin (a v), yW x := by
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sigma]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    by_cases hv : 0 < a v
    · calc (a v : ℝ) * y v = ∑ _i : Fin (a v), y v := by simp
        _ ≤ ∑ i : Fin (a v), yW ⟨v, i⟩ := Finset.sum_le_sum fun i _ ↦ by
            simp only [y, hv, ↓reduceDIte]; exact Finset.inf'_le _ (Finset.mem_univ i)
    · simp [Nat.eq_zero_of_not_pos hv]
  have hpart1 : Disjoint D A := H.disjoint_gallaiEdmondsD_gallaiEdmondsA S
  have hpart2 : Disjoint (D ∪ A) C := disjoint_sdiff_self_right
  have hS_union : (D ∪ A) ∪ C = S := Finset.union_sdiff_of_subset
    (Finset.union_subset (H.gallaiEdmondsD_subset S) (H.gallaiEdmondsA_subset S))
  have hComps_disj : Disjoint CompsEq1 CompsGe3 := Finset.disjoint_left.mpr fun K h1 h3 ↦ by
    rw [Finset.mem_filter] at h1 h3; omega
  have hComps_union : CompsEq1 ∪ CompsGe3 = Comps := by
    ext K; simp only [CompsEq1, CompsGe3, Finset.mem_union, Finset.mem_filter]
    refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun hK ↦ ?_⟩
    obtain ⟨r, hr⟩ := hodd K hK
    by_cases h3 : 3 ≤ K.card
    · exact Or.inr ⟨hK, h3⟩
    · exact Or.inl ⟨hK, by omega⟩
  have hsumA : ∑ x ∈ A, yW x = (A.card : ℝ) := by
    rw [Finset.sum_congr rfl fun x hx ↦ show yW x = 1 by simp only [yW, hx, ↓reduceIte],
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsumC : ∑ x ∈ C, yW x = (C.card : ℝ) * (1 / 2 : ℝ) := by
    have h : ∀ x ∈ C, yW x = 1 / 2 := fun x hx ↦ by
      have hs := Finset.mem_sdiff.mp hx
      have hxA : x ∉ A := fun hA ↦ hs.2 (Finset.mem_union_right _ hA)
      have hxD : x ∉ D := fun hD ↦ hs.2 (Finset.mem_union_left _ hD)
      have hno : ¬ ∃ K ∈ Comps, x ∈ K ∧ K.card = 1 :=
        fun ⟨K, hK, hxK, _⟩ ↦ hxD ((hCbasic K hK).2.1 hxK)
      simp [yW, hxA, hno]
    rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  have hsumD : ∑ x ∈ D, yW x = (∑ K ∈ CompsGe3, (K.card : ℝ)) * (1 / 2 : ℝ) := by
    rw [← hD_un, Finset.sum_biUnion (fun K₁ hK₁ K₂ hK₂ hne ↦ hCdisj' hK₁ hK₂ hne)]
    simp only [id_eq]; rw [← hComps_union, Finset.sum_union hComps_disj]
    have hsum1 : ∑ K ∈ CompsEq1, ∑ x ∈ K, yW x = 0 :=
      Finset.sum_eq_zero fun K hK ↦ Finset.sum_eq_zero fun x hx ↦ by
        obtain ⟨hKm, hK1⟩ := Finset.mem_filter.mp hK
        have hxA : x ∉ A := Finset.disjoint_left.mp hpart1 ((hCbasic K hKm).2.1 hx)
        simp [yW, hxA, show ∃ K' ∈ Comps, x ∈ K' ∧ K'.card = 1 from ⟨K, hKm, hx, hK1⟩]
    have hsum3 : ∑ K ∈ CompsGe3, ∑ x ∈ K, yW x =
        (∑ K ∈ CompsGe3, (K.card : ℝ)) * (1 / 2 : ℝ) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun K hK ↦ ?_
      obtain ⟨hKm, hK3⟩ := Finset.mem_filter.mp hK
      have hterm : ∀ x ∈ K, yW x = 1 / 2 := fun x hx ↦ by
        have hxA : x ∉ A := Finset.disjoint_left.mp hpart1 ((hCbasic K hKm).2.1 hx)
        have hno : ¬ ∃ K' ∈ Comps, x ∈ K' ∧ K'.card = 1 := fun ⟨K', hK', hxK', hK'1⟩ ↦ by
          have heq : K = K' := by
            by_contra hne; exact Finset.disjoint_left.mp (hCdisj' hKm hK' hne) hx hxK'
          have : K.card = 1 := heq ▸ hK'1; omega
        simp [yW, hxA, hno]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [hsum1, zero_add, hsum3]
  have hS_card : S.card = D.card + A.card + C.card := by
    rw [← hS_union, Finset.card_union_of_disjoint hpart2, Finset.card_union_of_disjoint hpart1]
  have hD_card : D.card = CompsEq1.card + ∑ K ∈ CompsGe3, K.card := by
    rw [← hD_un, Finset.card_biUnion (fun K₁ hK₁ K₂ hK₂ hne ↦ hCdisj' hK₁ hK₂ hne)]
    simp only [id_eq]; rw [← hComps_union, Finset.sum_union hComps_disj,
      Finset.sum_congr rfl fun K hK ↦ (Finset.mem_filter.mp hK).2,
      Finset.sum_const, smul_eq_mul, mul_one]
  have hComps_card : Comps.card = CompsEq1.card + CompsGe3.card := by
    rw [← hComps_union, Finset.card_union_of_disjoint hComps_disj]
  have hstruc' : S.card + A.card = H.maxMatchedOn S + Comps.card := hstruc
  have hnat_eq : 2 * A.card + C.card + ∑ K ∈ CompsGe3, K.card =
      H.maxMatchedOn S + CompsGe3.card := by omega
  have hreal_eq : 2 * ∑ x : Σ v : V, Fin (a v), yW x =
      (H.maxMatchedOn S : ℝ) + (CompsGe3.card : ℝ) := by
    have hsplit : ∑ x : Σ v : V, Fin (a v), yW x =
        ∑ x ∈ A, yW x + ∑ x ∈ C, yW x + ∑ x ∈ D, yW x := by
      change ∑ x ∈ S, yW x = _
      rw [← hS_union, Finset.sum_union hpart2, Finset.sum_union hpart1]; ring
    rw [hsplit, hsumA, hsumC, hsumD]
    have hc : ((2 * A.card + C.card + ∑ K ∈ CompsGe3, K.card : ℕ) : ℝ) =
        ((H.maxMatchedOn S + CompsGe3.card : ℕ) : ℝ) := by exact_mod_cast hnat_eq
    push_cast at hc; linarith
  have hfrac := fracMatchingNum_le_sum_covering (a := a) hy_poly
  change 2 * fracMatchingNum G a ≤ (H.maxMatchedOn S : ℝ) + (CompsGe3.card : ℝ)
  linarith

private lemma gallaiEdmonds_tight_card_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a : V →₀ ℕ) :
    ((parallelGraph G a).gallaiEdmondsA Finset.univ).card +
      (Finset.univ \ ((parallelGraph G a).gallaiEdmondsD Finset.univ ∪
        (parallelGraph G a).gallaiEdmondsA Finset.univ)).card +
      ∑ K ∈ ((parallelGraph G a).gallaiEdmondsComps Finset.univ).filter (fun K ↦ 3 ≤ K.card),
        (K.card - 1) ≤ (parallelGraph G a).maxMatchedOn Finset.univ := by
  classical
  let H := parallelGraph G a; let S : Finset (Σ v : V, Fin (a v)) := Finset.univ
  let D := H.gallaiEdmondsD S; let A := H.gallaiEdmondsA S; let C := S \ (D ∪ A)
  let CompsGe3 := (H.gallaiEdmondsComps S).filter fun K ↦ 3 ≤ K.card
  obtain ⟨m, hm, hmax⟩ := H.exists_isMatchOn_maxMatchedOn S
  obtain ⟨hAtight, hKtight⟩ := H.gallai_edmonds_tightness hm hmax
  obtain ⟨hCbasic, _, hCdisj, _⟩ := H.gallaiEdmondsComps_props S
  have hA_eq : matchedOn A m = A.card := by
    rw [matchedOn_def]; refine Finset.card_filter_eq_iff.mpr fun x hx ↦ ?_
    obtain ⟨v, _, hxv⟩ := hAtight x hx; simp [hxv]
  have hC_eq : matchedOn C m = C.card := by
    rw [matchedOn_def]; refine Finset.card_filter_eq_iff.mpr fun x hx ↦ ?_
    have hxD : x ∉ D := fun hD ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ hD)
    by_contra hnot
    exact hxD (mem_gallaiEdmondsD.mpr ⟨Finset.mem_univ _, m, hm, hmax,
      Option.not_isSome_iff_eq_none.mp hnot⟩)
  have hK_ge : ∀ K ∈ CompsGe3, K.card - 1 ≤ matchedOn K m := fun K hK ↦ by
    obtain ⟨_, _, huniq⟩ := hKtight K (Finset.mem_filter.mp hK).1
    have hunm_le : unmatchedOn K m ≤ 1 := by
      by_contra! hgt
      obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp hgt
      exact hne ((huniq x₁ ⟨(Finset.mem_filter.mp hx₁).1,
        Or.inl (Finset.mem_filter.mp hx₁).2⟩).trans
        (huniq x₂ ⟨(Finset.mem_filter.mp hx₂).1, Or.inl (Finset.mem_filter.mp hx₂).2⟩).symm)
    have := matchedOn_add_unmatchedOn K m; omega
  let U : Finset (Σ v : V, Fin (a v)) := CompsGe3.biUnion id
  have hU_sub_D : U ⊆ D := Finset.biUnion_subset.mpr fun K hK ↦
    (hCbasic K (Finset.mem_filter.mp hK).1).2.1
  have hdisj_UA : Disjoint U A :=
    Disjoint.mono_left hU_sub_D (H.disjoint_gallaiEdmondsD_gallaiEdmondsA S)
  have hdisj_UC : Disjoint U C := Disjoint.mono_left hU_sub_D (Disjoint.mono_right
    (Finset.sdiff_subset_sdiff Finset.Subset.rfl Finset.subset_union_left)
    disjoint_sdiff_self_right)
  have hdisj_AC : Disjoint A C := Disjoint.mono_right
    (Finset.sdiff_subset_sdiff Finset.Subset.rfl Finset.subset_union_right)
    disjoint_sdiff_self_right
  have hdisj_ACU : Disjoint (A ∪ C) U :=
    Finset.disjoint_union_left.mpr ⟨hdisj_UA.symm, hdisj_UC.symm⟩
  have hmatched_mono : matchedOn (A ∪ C ∪ U) m ≤ matchedOn S m := by
    rw [matchedOn_def, matchedOn_def]
    exact Finset.card_le_card (Finset.filter_subset_filter _ fun x _ ↦ Finset.mem_univ x)
  have hmatched_union : matchedOn (A ∪ C ∪ U) m =
      matchedOn A m + matchedOn C m + matchedOn U m := by
    rw [matchedOn_def, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_ACU),
      Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_AC)]
    rfl
  have hmatched_U : matchedOn U m = ∑ K ∈ CompsGe3, matchedOn K m := by
    dsimp only [matchedOn_def, U]; rw [Finset.filter_biUnion, Finset.card_biUnion]
    · rfl
    · intro K₁ hK₁ K₂ hK₂ hne
      exact Finset.disjoint_filter_filter
        (hCdisj (Finset.mem_filter.mp hK₁).1 (Finset.mem_filter.mp hK₂).1 hne)
  have hsum_le := Finset.sum_le_sum hK_ge
  change A.card + C.card + ∑ K ∈ CompsGe3, (K.card - 1) ≤ H.maxMatchedOn S; omega

private lemma isClique_comp_of_maxMatchedOn_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} {a : V →₀ ℕ}
    (hmax4 : (parallelGraph G a).maxMatchedOn Finset.univ = 4)
    (hS_D : ∀ x, x ∈ (parallelGraph G a).gallaiEdmondsD Finset.univ)
    {K₁ K₂ : Finset (Σ v : V, Fin (a v))}
    (hK₁ : K₁ ∈ (parallelGraph G a).gallaiEdmondsComps Finset.univ)
    (hK₂ : K₂ ∈ (parallelGraph G a).gallaiEdmondsComps Finset.univ)
    (hne : K₁ ≠ K₂) (hK₁3 : K₁.card = 3) (hK₂3 : K₂.card = 3)
    (hComps3 : ∀ K ∈ (parallelGraph G a).gallaiEdmondsComps Finset.univ,
      3 ≤ K.card → K = K₁ ∨ K = K₂) :
    (parallelGraph G a).IsClique (K₁ : Set (Σ v : V, Fin (a v))) := by
  classical
  let H := parallelGraph G a; let S : Finset (Σ v : V, Fin (a v)) := Finset.univ
  let Comps := H.gallaiEdmondsComps S
  obtain ⟨hodd, _⟩ := H.gallai_edmonds_structure S
  obtain ⟨hCbasic, hCclosed, hCdisj, hCun⟩ := H.gallaiEdmondsComps_props S
  have hCdisj' : (Comps : Set (Finset (Σ v : V, Fin (a v)))).PairwiseDisjoint id := hCdisj
  have hS_un : Comps.biUnion id = S := hCun.trans (Finset.eq_univ_iff_forall.mpr hS_D)
  intro u hu v hv huv
  have huK₁ : u ∈ K₁ := hu; have hvK₁ : v ∈ K₁ := hv
  have herase1 : (K₁.erase u).card = 2 := by rw [Finset.card_erase_of_mem huK₁, hK₁3]
  have herase2 : ((K₁.erase u).erase v).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hvK₁⟩), herase1]
  obtain ⟨w, hw_er⟩ := Finset.card_eq_one.mp herase2
  have hw_mem : w ∈ (K₁.erase u).erase v := hw_er ▸ Finset.mem_singleton_self w
  have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).1
  have hwv : w ≠ v := (Finset.mem_erase.mp hw_mem).1
  have hwK₁ : w ∈ K₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).2
  obtain ⟨_, m, hm, hmax, hmw⟩ := mem_gallaiEdmondsD.mp ((hCbasic K₁ hK₁).2.1 hwK₁)
  have hclosed_m : ∀ K ∈ Comps, ∀ x ∈ K, ∀ y, m x = some y → y ∈ K := fun K hK x hx y hxy ↦
    hCclosed K hK x hx y (hS_D y) (hm.1 x y hxy).2.2
  have hmatched_K1 : matchedOn K₁ m ≤ 2 := by
    have hsub : K₁.filter (fun x ↦ (m x).isSome) ⊆ K₁.erase w := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun hxw ↦ by
        have h := (Finset.mem_filter.mp hx).2; simp [hxw, hmw] at h,
        (Finset.mem_filter.mp hx).1⟩
    calc matchedOn K₁ m ≤ (K₁.erase w).card := Finset.card_le_card hsub
      _ = 2 := by rw [Finset.card_erase_of_mem hwK₁, hK₁3]
  have hmatched_K2 : matchedOn K₂ m ≤ 2 := by
    obtain ⟨_, hKtight⟩ := H.gallai_edmonds_tightness hm hmax
    obtain ⟨z, ⟨hzK, hcond⟩, _⟩ := hKtight K₂ hK₂
    have hmz : m z = none := hcond.elim id fun ⟨y, hzy, hyK⟩ ↦
      False.elim (hyK (hclosed_m K₂ hK₂ z hzK y hzy))
    have hsub : K₂.filter (fun x ↦ (m x).isSome) ⊆ K₂.erase z := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun hxz ↦ by
        have h := (Finset.mem_filter.mp hx).2; simp [hxz, hmz] at h,
        (Finset.mem_filter.mp hx).1⟩
    calc matchedOn K₂ m ≤ (K₂.erase z).card := Finset.card_le_card hsub
      _ = 2 := by rw [Finset.card_erase_of_mem hzK, hK₂3]
  have hmatched_other : ∀ K ∈ Comps, K ≠ K₁ → K ≠ K₂ → matchedOn K m = 0 := fun K hK hne1 hne2 ↦ by
    have hK1 : K.card = 1 := by
      by_contra hnot1; obtain ⟨r, hr⟩ := hodd K hK
      rcases hComps3 K hK (by omega) with rfl | rfl <;> contradiction
    rw [matchedOn_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hsome; obtain ⟨y, hxy⟩ := Option.isSome_iff_exists.mp (by simpa using hsome)
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hK1
    exact H.ne_of_adj (hm.1 x y hxy).2.2 ((Finset.mem_singleton.mp (hz ▸ hx)).trans
      (Finset.mem_singleton.mp (hz ▸ hclosed_m K hK x hx y hxy)).symm)
  have hmatched_sum : matchedOn S m = matchedOn K₁ m + matchedOn K₂ m := by
    rw [matchedOn_def, ← hS_un, Finset.filter_biUnion, Finset.card_biUnion
      (fun A₁ hA₁ A₂ hA₂ hne' ↦ Finset.disjoint_filter_filter (hCdisj' hA₁ hA₂ hne'))]
    change ∑ K ∈ Comps, matchedOn K m = matchedOn K₁ m + matchedOn K₂ m
    rw [← Finset.add_sum_erase Comps (fun K ↦ matchedOn K m) hK₁,
      ← Finset.add_sum_erase (Comps.erase K₁) (fun K ↦ matchedOn K m)
        (Finset.mem_erase.mpr ⟨hne.symm, hK₂⟩)]
    have hrest : ∑ K ∈ (Comps.erase K₁).erase K₂, matchedOn K m = 0 :=
      Finset.sum_eq_zero fun K hK ↦
        hmatched_other K (Finset.mem_erase.mp (Finset.mem_erase.mp hK).2).2
          (Finset.mem_erase.mp (Finset.mem_erase.mp hK).2).1 (Finset.mem_erase.mp hK).1
    rw [hrest, add_zero]
  have hmatched_K1_eq : matchedOn K₁ m = 2 := by
    have h4 : matchedOn S m = 4 := hmax.trans hmax4; omega
  have hu_matched : (m u).isSome := by
    by_contra hnot
    have hsub : K₁.filter (fun x ↦ (m x).isSome) ⊆ (K₁.erase w).erase u := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun hxu ↦ hnot (hxu ▸ (Finset.mem_filter.mp hx).2),
        Finset.mem_erase.mpr ⟨fun hxw ↦ by
          have := (Finset.mem_filter.mp hx).2; simp [hxw, hmw] at this,
          (Finset.mem_filter.mp hx).1⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwu.symm, huK₁⟩),
      Finset.card_erase_of_mem hwK₁, hK₁3] at hle
    change matchedOn K₁ m ≤ 1 at hle; omega
  obtain ⟨y, huy⟩ := Option.isSome_iff_exists.mp hu_matched
  have hK₁_eq : ({u, v, w} : Finset _) = K₁ := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨huK₁, Finset.insert_subset_iff.mpr ⟨hvK₁,
      Finset.singleton_subset_iff.mpr hwK₁⟩⟩)
    (by rw [Finset.card_insert_of_notMem (by simp [huv, hwu.symm]),
      Finset.card_pair hwv.symm, hK₁3])
  have hy_cases : y = u ∨ y = v ∨ y = w := by
    simpa [← hK₁_eq] using hclosed_m K₁ hK₁ u huK₁ y huy
  have hy_ne_u : y ≠ u := (H.ne_of_adj (hm.1 u y huy).2.2).symm
  have hy_ne_w : y ≠ w := fun hyw ↦ by have := hm.2 u y huy; rw [hyw, hmw] at this; cases this
  exact (by tauto : y = v) ▸ (hm.1 u y huy).2.2

/-- **Mancini–Villarreal characterization (`[MV, Theorem 2.10]` for `t = 3`)**:
`monomial a 1 ∈ (G.edgeIdeal k ^ 3).integralClosureIdeal` iff either
`monomial a 1 ∈ G.edgeIdeal k ^ 3` or `G` contains two vertex-disjoint, non-adjacent triangles
`C, D` with `1 ≤ a v` for all `v ∈ C ∪ D`. -/
theorem mem_integralClosure_edgeIdeal_cube_iff {V k : Type*} [CommRing k] [IsDomain k] [Finite V]
    [DecidableEq V] (G : SimpleGraph V) (a : V →₀ ℕ) :
    monomial a (1 : k) ∈ (G.edgeIdeal k ^ 3).integralClosureIdeal ↔
      monomial a (1 : k) ∈ G.edgeIdeal k ^ 3 ∨
        ∃ C D : Finset V, C.card = 3 ∧ D.card = 3 ∧
          G.IsClique (C : Set V) ∧ G.IsClique (D : Set V) ∧
          (∀ c ∈ C, ∀ d ∈ D, c ≠ d ∧ ¬ G.Adj c d) ∧ (∀ v ∈ C ∪ D, 1 ≤ a v) := by
  classical
  constructor
  · intro ha_int
    by_cases ha3 : monomial a (1 : k) ∈ G.edgeIdeal k ^ 3
    · exact Or.inl ha3
    · right
      let _ : Fintype V := Fintype.ofFinite V
      let H := parallelGraph G a; let S : Finset (Σ v : V, Fin (a v)) := Finset.univ
      let D := H.gallaiEdmondsD S; let A := H.gallaiEdmondsA S; let C := S \ (D ∪ A)
      let Comps := H.gallaiEdmondsComps S; let CompsGe3 := Comps.filter fun K ↦ 3 ≤ K.card
      have hmat_lt : H.matchingNumber < 3 := by
        rw [← not_le, ← mem_edgeIdeal_pow_iff_le_matchingNumber (R := k) G 3 a]; exact ha3
      have hmax_le : H.maxMatchedOn S ≤ 4 := by
        rw [← two_mul_matchingNumber_eq_maxMatchedOn H]; omega
      have hfrac_ge : (3 : ℝ) ≤ fracMatchingNum G a := (lem_criterion_int G 3 a).mp ha_int
      have hfrac_le : 2 * fracMatchingNum G a ≤ (H.maxMatchedOn S : ℝ) + (CompsGe3.card : ℝ) :=
        fracMatchingNum_le_gallaiEdmonds_bound G a
      have h6 : 6 ≤ H.maxMatchedOn S + CompsGe3.card := Nat.cast_le.mp
        (show (6 : ℝ) ≤ ((H.maxMatchedOn S + CompsGe3.card : ℕ) : ℝ) by push_cast; linarith)
      have htight : A.card + C.card + ∑ K ∈ CompsGe3, (K.card - 1) ≤ H.maxMatchedOn S :=
        gallaiEdmonds_tight_card_bound G a
      have hsum_ge : 2 * CompsGe3.card ≤ ∑ K ∈ CompsGe3, (K.card - 1) := by
        calc 2 * CompsGe3.card = ∑ _K ∈ CompsGe3, 2 := by simp [mul_comm]
          _ ≤ ∑ K ∈ CompsGe3, (K.card - 1) := Finset.sum_le_sum fun K hK ↦ by
              have := (Finset.mem_filter.mp hK).2; omega
      have hmax4 : H.maxMatchedOn S = 4 := by omega
      have hC3_2 : CompsGe3.card = 2 := by omega
      have hA0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
      have hC0 : C = ∅ := Finset.card_eq_zero.mp (by omega)
      have hsum4 : ∑ K ∈ CompsGe3, (K.card - 1) = 4 := by omega
      obtain ⟨K₁, K₂, hne, hK12⟩ := Finset.card_eq_two.mp hC3_2
      have hK₁_mem : K₁ ∈ CompsGe3 := hK12 ▸ Finset.mem_insert_self K₁ {K₂}
      have hK₂_mem : K₂ ∈ CompsGe3 := hK12 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self K₂)
      have hK₁3_ge : 3 ≤ K₁.card := (Finset.mem_filter.mp hK₁_mem).2
      have hK₂3_ge : 3 ≤ K₂.card := (Finset.mem_filter.mp hK₂_mem).2
      have hsum_pair : (K₁.card - 1) + (K₂.card - 1) = 4 := by
        rw [hK12, Finset.sum_pair hne] at hsum4; exact hsum4
      have hK₁3 : K₁.card = 3 := by omega
      have hK₂3 : K₂.card = 3 := by omega
      have hK₁_comp : K₁ ∈ Comps := (Finset.mem_filter.mp hK₁_mem).1
      have hK₂_comp : K₂ ∈ Comps := (Finset.mem_filter.mp hK₂_mem).1
      have hS_D : ∀ x, x ∈ D := fun x ↦ by
        by_contra hxD
        have hmem : x ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by
          simp [hxD, show A = ∅ from hA0]⟩
        rw [hC0] at hmem; simp at hmem
      have hComps3 : ∀ K ∈ Comps, 3 ≤ K.card → K = K₁ ∨ K = K₂ := fun K hK h3 ↦ by
        have hmem : K ∈ ({K₁, K₂} : Finset _) := hK12 ▸ Finset.mem_filter.mpr ⟨hK, h3⟩
        simpa using hmem
      have hcl₁ := isClique_comp_of_maxMatchedOn_four
        hmax4 hS_D hK₁_comp hK₂_comp hne hK₁3 hK₂3 hComps3
      have hcl₂ := isClique_comp_of_maxMatchedOn_four
        hmax4 hS_D hK₂_comp hK₁_comp hne.symm hK₂3 hK₁3 (fun K hK h3 ↦ (hComps3 K hK h3).symm)
      obtain ⟨hCbasic, hCclosed, hCdisj, _⟩ := H.gallaiEdmondsComps_props S
      have hinj₁ : Set.InjOn Sigma.fst (K₁ : Set (Σ v : V, Fin (a v))) := fun x hx y hy hxy ↦ by
        by_contra hne_xy
        exact G.ne_of_adj ((parallelGraph_adj G a _ _).mp (hcl₁ hx hy hne_xy)) hxy
      have hinj₂ : Set.InjOn Sigma.fst (K₂ : Set (Σ v : V, Fin (a v))) := fun x hx y hy hxy ↦ by
        by_contra hne_xy
        exact G.ne_of_adj ((parallelGraph_adj G a _ _).mp (hcl₂ hx hy hne_xy)) hxy
      refine ⟨K₁.image Sigma.fst, K₂.image Sigma.fst, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injOn hinj₁, hK₁3]
      · rw [Finset.card_image_of_injOn hinj₂, hK₂3]
      · intro u hu v hv huv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
        exact (parallelGraph_adj G a _ _).mp (hcl₁ hx hy fun heq ↦ huv (congrArg Sigma.fst heq))
      · intro u hu v hv huv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
        exact (parallelGraph_adj G a _ _).mp (hcl₂ hx hy fun heq ↦ huv (congrArg Sigma.fst heq))
      · intro c hc d hd
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
        have hnadj : ¬ G.Adj x.1 y.1 := fun hadj ↦ by
          have hyK₁ := hCclosed K₁ hK₁_comp x hx y ((hCbasic K₂ hK₂_comp).2.1 hy)
            ((parallelGraph_adj G a _ _).mpr hadj)
          exact Finset.disjoint_left.mp (hCdisj hK₁_comp hK₂_comp hne) hyK₁ hy
        have hne_fst : x.1 ≠ y.1 := fun heq ↦ by
          obtain ⟨x', hx'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx, hK₁3]; decide)
          have hx'K₁ := (Finset.mem_erase.mp hx').2
          have hadj1 := (parallelGraph_adj G a _ _).mp
            (hcl₁ hx hx'K₁ (Finset.mem_erase.mp hx').1.symm)
          have hadj2 : H.Adj y x' := (parallelGraph_adj G a _ _).mpr (heq ▸ hadj1)
          have hx'K₂ := hCclosed K₂ hK₂_comp y hy x' ((hCbasic K₁ hK₁_comp).2.1 hx'K₁) hadj2
          exact Finset.disjoint_left.mp (hCdisj hK₁_comp hK₂_comp hne) hx'K₁ hx'K₂
        exact ⟨hne_fst, hnadj⟩
      · intro v hv; rcases Finset.mem_union.mp hv with hv₁ | hv₂
        · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv₁; exact x.2.pos
        · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv₂; exact x.2.pos
  · rintro (h3 | ⟨C, D, hC, hD, hCcl, hDcl, hdisj, ha⟩)
    · exact Ideal.le_integralClosureIdeal _ h3
    · exact mem_integralClosure_edgeIdeal_cube_of_triangles hC hD hCcl hDcl
        (fun c hc d hd ↦ (hdisj c hc d hd).1) ha

end ThirdPowerIntegralClosure

/-! ### 3. Third-Power Colon Equality, Associated Primes, and v-Numbers -/

section ThirdPowerTheorem

private lemma colon_monomial_eq_colon_monomial_one {V k : Type*} [Field k]
    (I : Ideal (MvPolynomial V k)) (a : V →₀ ℕ) {c : k} (hc : c ≠ 0) :
    I.colon ({monomial a c} : Set (MvPolynomial V k)) =
      I.colon ({monomial a (1 : k)} : Set (MvPolynomial V k)) := by
  have hmc : monomial a c = C c * monomial a (1 : k) := by rw [C_mul_monomial, mul_one]
  ext r; simp only [Submodule.mem_colon_singleton, smul_eq_mul, hmc]
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · have hcc : (C c : MvPolynomial V k) * C c⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    have hmul : r * monomial a (1 : k) = C c⁻¹ * (r * (C c * monomial a (1 : k))) := by
      calc r * monomial a (1 : k) = (C c * C c⁻¹) * (r * monomial a (1 : k)) := by rw [hcc, one_mul]
        _ = C c⁻¹ * (r * (C c * monomial a (1 : k))) := by ring
    exact hmul ▸ I.mul_mem_left _ hr
  · exact (show r * (C c * monomial a (1 : k)) = C c * (r * monomial a (1 : k)) by ring) ▸
      I.mul_mem_left _ hr

private lemma mem_edgeIdeal_cube_iff_exists_edges {V k : Type*} [CommRing k] [IsDomain k]
    {G : SimpleGraph V} {δ : V →₀ ℕ} :
    monomial δ (1 : k) ∈ G.edgeIdeal k ^ 3 →
      ∃ u v : Fin 3 → V, (∀ i, G.Adj (u i) (v i)) ∧
        ∑ i : Fin 3, (Finsupp.single (u i) 1 + Finsupp.single (v i) 1) ≤ δ := by
  classical
  intro hmem
  have hI := isMonomialIdeal_edgeIdeal (R := k) G
  rw [← mem_monomialUpperSet_iff, hI.mem_monomialUpperSet_pow_iff] at hmem
  obtain ⟨f, hf, hfle⟩ := hmem
  have hex : ∀ i : Fin 3, ∃ uv : V × V,
      G.Adj uv.1 uv.2 ∧ Finsupp.single uv.1 1 + Finsupp.single uv.2 1 ≤ f i := fun i ↦ by
    have hfi : monomial (f i) (1 : k) ∈ G.edgeIdeal k := mem_monomialUpperSet_iff.mp (hf i)
    rw [mem_edgeIdeal_iff] at hfi
    have hnot := hfi (f i) (mem_support_iff.mpr (by simp))
    simp only [isIndepSet_iff, Set.Pairwise] at hnot; push Not at hnot
    obtain ⟨u, hu, v, hv, hne, hadj⟩ := hnot
    refine ⟨(u, v), hadj, fun w ↦ ?_⟩; rw [Finsupp.add_apply]
    rcases eq_or_ne w u with rfl | hwu
    · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, add_zero]
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hu))
    · rcases eq_or_ne w v with rfl | hwv
      · rw [Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_same, zero_add]
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hv))
      · rw [Finsupp.single_eq_of_ne hwu, Finsupp.single_eq_of_ne hwv, add_zero]; exact Nat.zero_le _
  choose uv huv_adj huv_le using hex
  exact ⟨fun i ↦ (uv i).1, fun i ↦ (uv i).2, huv_adj,
    (Finset.sum_le_sum fun i _ ↦ huv_le i).trans hfle⟩

private lemma triple_edge_shared_le {V : Type*} {x y z d₁ d₂ : V} {a : V →₀ ℕ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hxd1 : x ≠ d₁) (hxd2 : x ≠ d₂)
    (hyd1 : y ≠ d₁) (hyd2 : y ≠ d₂) (hzd1 : z ≠ d₁) (hzd2 : z ≠ d₂) (hd12 : d₁ ≠ d₂)
    (hay : 2 ≤ a y) (haz : 1 ≤ a z) (had1 : 1 ≤ a d₁) (had2 : 1 ≤ a d₂) :
    Finsupp.single x 1 + Finsupp.single y 1 + (Finsupp.single y 1 + Finsupp.single z 1) +
      (Finsupp.single d₁ 1 + Finsupp.single d₂ 1) ≤ Finsupp.single x 1 + a := by
  classical
  intro w; simp only [Finsupp.add_apply, Finsupp.single_apply]
  rcases eq_or_ne w x with rfl | hwx
  · simp [hxy.symm, hxz.symm, hxd1.symm, hxd2.symm]
  · rcases eq_or_ne w y with rfl | hwy
    · simp [hxy, hyz.symm, hyd1.symm, hyd2.symm]; omega
    · rcases eq_or_ne w z with rfl | hwz
      · simp [hxz, hyz, hzd1.symm, hzd2.symm]; omega
      · rcases eq_or_ne w d₁ with rfl | hwd1
        · simp [hxd1, hyd1, hzd1, hd12.symm]; omega
        · rcases eq_or_ne w d₂ with rfl | hwd2
          · simp [hxd2, hyd2, hzd2, hd12]; omega
          · simp [hwx.symm, hwy.symm, hwz.symm, hwd1.symm, hwd2.symm]

private lemma triple_edge_disjoint_le {V : Type*} {x y z w d₁ d₂ : V} {a : V →₀ ℕ}
    (hxz : x ≠ z) (hxy : x ≠ y) (hxw : x ≠ w) (hxd1 : x ≠ d₁) (hxd2 : x ≠ d₂)
    (hyz : y ≠ z) (hyw : y ≠ w) (hyd1 : y ≠ d₁) (hyd2 : y ≠ d₂) (hzw : z ≠ w)
    (hzd1 : z ≠ d₁) (hzd2 : z ≠ d₂) (hwd1 : w ≠ d₁) (hwd2 : w ≠ d₂) (hd12 : d₁ ≠ d₂)
    (hay : 1 ≤ a y) (haz : 1 ≤ a z) (haw : 1 ≤ a w) (had1 : 1 ≤ a d₁) (had2 : 1 ≤ a d₂) :
    Finsupp.single x 1 + Finsupp.single z 1 + (Finsupp.single y 1 + Finsupp.single w 1) +
      (Finsupp.single d₁ 1 + Finsupp.single d₂ 1) ≤ Finsupp.single x 1 + a := by
  classical
  intro t; simp only [Finsupp.add_apply, Finsupp.single_apply]
  rcases eq_or_ne t x with rfl | htx
  · simp [hxz.symm, hxy.symm, hxw.symm, hxd1.symm, hxd2.symm]
  · rcases eq_or_ne t y with rfl | hty
    · simp [hxy, hyz.symm, hyw.symm, hyd1.symm, hyd2.symm]; omega
    · rcases eq_or_ne t z with rfl | htz
      · simp [hxz, hyz, hzw.symm, hzd1.symm, hzd2.symm]; omega
      · rcases eq_or_ne t w with rfl | htw
        · simp [hxw, hyw, hzw, hwd1.symm, hwd2.symm]; omega
        · rcases eq_or_ne t d₁ with rfl | htd1
          · simp [hxd1, hyd1, hzd1, hwd1, hd12.symm]; omega
          · rcases eq_or_ne t d₂ with rfl | htd2
            · simp [hxd2, hyd2, hzd2, hwd2, hd12]; omega
            · simp [htx.symm, hty.symm, htz.symm, htw.symm, htd1.symm, htd2.symm]

private lemma notMem_edgeIdeal_cube_single_add_of_triangles {V k : Type*} [Field k]
    {G : SimpleGraph V} {a : V →₀ ℕ} {x y z : V} {D : Finset V}
    (ha_notL : monomial a (1 : k) ∉ (G.edgeIdeal k ^ 3).integralClosureIdeal)
    (hx_notI3 : monomial (Finsupp.single x 1 + a) (1 : k) ∉ G.edgeIdeal k ^ 3)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hadj_xz : G.Adj x z)
    (hD : D.card = 3) (hDcl : G.IsClique (D : Set V))
    (hyD : ∀ d ∈ D, y ≠ d ∧ ¬ G.Adj y d) (hzD : ∀ d ∈ D, z ≠ d) (hxD : ∀ d ∈ D, x ≠ d)
    (hax : a x = 0) (hay : a y = 1) (haz : a z = 1) (haD : ∀ d ∈ D, 1 ≤ a d) :
    monomial (Finsupp.single y 1 + a) (1 : k) ∉ G.edgeIdeal k ^ 3 := by
  classical
  intro hy_mem
  obtain ⟨u, v, hadj, hle⟩ := mem_edgeIdeal_cube_iff_exists_edges hy_mem
  let s : V →₀ ℕ := ∑ i : Fin 3, (Finsupp.single (u i) 1 + Finsupp.single (v i) 1)
  have hs_apply : ∀ w : V, s w =
      ∑ i : Fin 3, ((if u i = w then 1 else 0) + (if v i = w then 1 else 0)) := fun w ↦ by
    have hlin := map_sum (Finsupp.lapply w : (V →₀ ℕ) →ₗ[ℕ] ℕ)
      (fun i ↦ (Finsupp.single (u i) 1 + Finsupp.single (v i) 1 : V →₀ ℕ)) Finset.univ
    change s w = _ at hlin; rw [hlin]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have hs_y_le : s y ≤ 2 := by
    have hy := hle y; simp only [Finsupp.add_apply, Finsupp.single_eq_same, hay] at hy; exact hy
  by_cases hsy1 : s y ≤ 1
  · have hsa : s ≤ a := fun w ↦ by
      rcases eq_or_ne w y with rfl | hwy
      · omega
      · have hw : s w ≤ (Finsupp.single y 1 + a : V →₀ ℕ) w := hle w
        simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hwy, zero_add] at hw; exact hw
    have ha3 : monomial a (1 : k) ∈ G.edgeIdeal k ^ 3 := by
      change s ≤ a at hsa; dsimp only [s] at hsa; rw [Fin.sum_univ_three] at hsa
      exact mem_edgeIdeal_cube_of_three_edges (hadj 0) (hadj 1) (hadj 2) hsa
    exact ha_notL (Ideal.le_integralClosureIdeal _ ha3)
  · let p : Fin 3 → ℕ := fun i ↦ (if u i = y then 1 else 0) + (if v i = y then 1 else 0)
    have hp_le : ∀ i, p i ≤ 1 := fun i ↦ by
      dsimp only [p]; have hne := G.ne_of_adj (hadj i)
      by_cases h1 : u i = y <;> by_cases h2 : v i = y
      · exact False.elim (hne (h1.trans h2.symm))
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    have hsum_y : p 0 + p 1 + p 2 = 2 := by
      have hsy2 : s y = 2 := by omega
      rwa [hs_apply y, Fin.sum_univ_three] at hsy2
    have hex2 : ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧ p i₁ = 1 ∧ p i₂ = 1 := by
      have h0 := hp_le 0; have h1 := hp_le 1; have h2 := hp_le 2
      by_cases hp0 : p 0 = 1
      · by_cases hp1 : p 1 = 1
        · exact ⟨0, 1, by decide, hp0, hp1⟩
        · exact ⟨0, 2, by decide, hp0, by omega⟩
      · exact ⟨1, 2, by decide, by omega, by omega⟩
    obtain ⟨i₁, i₂, hi₁₂, hp1, hp2⟩ := hex2
    have hp_mem : ∀ i, p i = 1 → u i = y ∨ v i = y := fun i hi ↦ by
      dsimp only [p] at hi; by_contra h; push Not at h; simp [h.1, h.2] at hi
    let nb : Fin 3 → V := fun i ↦ if u i = y then v i else u i
    have hnb : ∀ i, p i = 1 → G.Adj y (nb i) ∧
        Finsupp.single (u i) 1 + Finsupp.single (v i) 1 =
          Finsupp.single y 1 + Finsupp.single (nb i) 1 := fun i hi ↦ by
      dsimp only [nb]; split_ifs with hu
      · exact ⟨hu ▸ hadj i, hu ▸ rfl⟩
      · have hv := (hp_mem i hi).resolve_left hu
        exact ⟨hv ▸ (hadj i).symm, by rw [hv, add_comm]⟩
    obtain ⟨hadj1, heq1⟩ := hnb i₁ hp1; obtain ⟨hadj2, heq2⟩ := hnb i₂ hp2
    have hpair_le : (Finsupp.single y 1 + Finsupp.single (nb i₁) 1) +
        (Finsupp.single y 1 + Finsupp.single (nb i₂) 1) ≤ Finsupp.single y 1 + a := by
      rw [← heq1, ← heq2]
      have hsub := Finset.sum_le_sum_of_subset
        (f := fun i ↦ Finsupp.single (u i) 1 + Finsupp.single (v i) 1)
        (Finset.subset_univ ({i₁, i₂} : Finset (Fin 3)))
      rw [Finset.sum_pair hi₁₂] at hsub; exact hsub.trans hle
    have hnot_both_z : ¬ (nb i₁ = z ∧ nb i₂ = z) := fun ⟨hz1, hz2⟩ ↦ by
      have hz := hpair_le z
      simp only [hz1, hz2, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hyz.symm, haz] at hz; omega
    have hw_ex : ∃ w : V, G.Adj y w ∧ w ≠ z ∧
        Finsupp.single y 1 + Finsupp.single w 1 ≤ Finsupp.single y 1 + a := by
      by_cases hw1 : nb i₁ = z
      · refine ⟨nb i₂, hadj2, fun h ↦ hnot_both_z ⟨hw1, h⟩, le_trans ?_ hpair_le⟩
        intro t; simp only [Finsupp.add_apply]; omega
      · refine ⟨nb i₁, hadj1, hw1, le_trans ?_ hpair_le⟩
        intro t; simp only [Finsupp.add_apply]; omega
    obtain ⟨w, hadj_yw, hwz, hwy_le⟩ := hw_ex
    have hwy := (G.ne_of_adj hadj_yw).symm
    have haw : 1 ≤ a w := by
      have hw := hwy_le w
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hwy, zero_add] at hw
      exact hw
    have hwx : w ≠ x := fun heq ↦ by rw [heq, hax] at haw; omega
    have hwD : w ∉ D := fun hwmem ↦ (hyD w hwmem).2 hadj_yw
    obtain ⟨d₁, d₂, d₃, hd₁₂, _, _, hDeq⟩ := Finset.card_eq_three.mp hD
    have hd₁D : d₁ ∈ D := hDeq ▸ by simp
    have hd₂D : d₂ ∈ D := hDeq ▸ by simp
    exact hx_notI3 (mem_edgeIdeal_cube_of_three_edges hadj_xz hadj_yw (hDcl hd₁D hd₂D hd₁₂)
      (triple_edge_disjoint_le hxz hxy hwx.symm (hxD d₁ hd₁D) (hxD d₂ hd₂D) hyz hwy.symm
        (hyD d₁ hd₁D).1 (hyD d₂ hd₂D).1 hwz.symm (hzD d₁ hd₁D) (hzD d₂ hd₂D)
        (fun h ↦ hwD (h ▸ hd₁D)) (fun h ↦ hwD (h ▸ hd₂D)) hd₁₂
        (by omega) (by omega) haw (haD d₁ hd₁D) (haD d₂ hd₂D)))

private lemma third_power_x_in_C_contra {V k : Type*} [Field k] [Finite V]
    {G : SimpleGraph V} {a : V →₀ ℕ} {P : Ideal (MvPolynomial V k)} (hP : P.IsPrime)
    (hcol : ((G.edgeIdeal k ^ 3).integralClosureIdeal).colon
      ({monomial a (1 : k)} : Set (MvPolynomial V k)) = P)
    (ha_notL : monomial a (1 : k) ∉ (G.edgeIdeal k ^ 3).integralClosureIdeal)
    {x : V} (hx_notI3 : monomial (Finsupp.single x 1 + a) (1 : k) ∉ G.edgeIdeal k ^ 3)
    {C D : Finset V} (hC : C.card = 3) (hD : D.card = 3)
    (hCcl : G.IsClique (C : Set V)) (hDcl : G.IsClique (D : Set V))
    (hdisj : ∀ c ∈ C, ∀ d ∈ D, c ≠ d ∧ ¬ G.Adj c d)
    (ha_le : ∀ v, v ∈ C ∨ v ∈ D → 1 ≤ (Finsupp.single x 1 + a : V →₀ ℕ) v)
    (hxC : x ∈ C) : False := by
  classical
  have hCe : (C.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxC, hC]
  obtain ⟨y, z, hyz, hCez⟩ := Finset.card_eq_two.mp hCe
  have hyC : y ∈ C := (Finset.mem_erase.mp (hCez ▸ Finset.mem_insert_self y {z})).2
  have hzC : z ∈ C := (Finset.mem_erase.mp (hCez ▸ Finset.mem_insert_of_mem
    (Finset.mem_singleton_self z))).2
  have hyx : y ≠ x := (Finset.mem_erase.mp (hCez ▸ Finset.mem_insert_self y {z})).1
  have hzx : z ≠ x := (Finset.mem_erase.mp (hCez ▸ Finset.mem_insert_of_mem
    (Finset.mem_singleton_self z))).1
  obtain ⟨d₁, d₂, d₃, hd₁₂, _, _, hDeq⟩ := Finset.card_eq_three.mp hD
  have hd₁D : d₁ ∈ D := hDeq ▸ by simp
  have hd₂D : d₂ ∈ D := hDeq ▸ by simp
  have hay1 : 1 ≤ a y := by
    simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne hyx] using ha_le y (.inl hyC)
  have haz1 : 1 ≤ a z := by
    simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne hzx] using ha_le z (.inl hzC)
  have haD1 : ∀ d ∈ D, 1 ≤ a d := fun d hd ↦ by
    simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne (hdisj x hxC d hd).1.symm] using
      ha_le d (.inr hd)
  have hax0 : a x = 0 := by
    by_contra hx0
    refine ha_notL ((mem_integralClosure_edgeIdeal_cube_iff G a).mpr
      (Or.inr ⟨C, D, hC, hD, hCcl, hDcl, hdisj, fun v hv ↦ ?_⟩))
    rcases eq_or_ne v x with rfl | hvx
    · exact Nat.one_le_iff_ne_zero.mpr hx0
    · simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne hvx] using ha_le v (Finset.mem_union.mp hv)
  have hadj_xy := hCcl hxC hyC hyx.symm; have hadj_xz := hCcl hxC hzC hzx.symm
  have hadj_yz := hCcl hyC hzC hyz; have hadj_d12 := hDcl hd₁D hd₂D hd₁₂
  have hay_eq : a y = 1 := by
    by_contra hne1
    exact hx_notI3 (mem_edgeIdeal_cube_of_three_edges hadj_xy hadj_yz hadj_d12
      (triple_edge_shared_le hyx.symm hzx.symm hyz (hdisj x hxC d₁ hd₁D).1
        (hdisj x hxC d₂ hd₂D).1 (hdisj y hyC d₁ hd₁D).1 (hdisj y hyC d₂ hd₂D).1
        (hdisj z hzC d₁ hd₁D).1 (hdisj z hzC d₂ hd₂D).1 hd₁₂
        (by omega) haz1 (haD1 d₁ hd₁D) (haD1 d₂ hd₂D)))
  have haz_eq : a z = 1 := by
    by_contra hne1
    exact hx_notI3 (mem_edgeIdeal_cube_of_three_edges hadj_xz hadj_yz.symm hadj_d12
      (triple_edge_shared_le hzx.symm hyx.symm hyz.symm (hdisj x hxC d₁ hd₁D).1
        (hdisj x hxC d₂ hd₂D).1 (hdisj z hzC d₁ hd₁D).1 (hdisj z hzC d₂ hd₂D).1
        (hdisj y hyC d₁ hd₁D).1 (hdisj y hyC d₂ hd₂D).1 hd₁₂
        (by omega) hay1 (haD1 d₁ hd₁D) (haD1 d₂ hd₂D)))
  have hy_notI3 := notMem_edgeIdeal_cube_single_add_of_triangles ha_notL hx_notI3 hyx.symm hzx.symm
    hyz hadj_xz hD hDcl (fun d hd ↦ hdisj y hyC d hd) (fun d hd ↦ (hdisj z hzC d hd).1)
    (fun d hd ↦ (hdisj x hxC d hd).1) hax0 hay_eq haz_eq haD1
  have hz_notI3 := notMem_edgeIdeal_cube_single_add_of_triangles ha_notL hx_notI3 hzx.symm hyx.symm
    hyz.symm hadj_xy hD hDcl (fun d hd ↦ hdisj z hzC d hd) (fun d hd ↦ (hdisj y hyC d hd).1)
    (fun d hd ↦ (hdisj x hxC d hd).1) hax0 haz_eq hay_eq haD1
  have hnotL : ∀ {u : V}, 1 ≤ a u →
      monomial (Finsupp.single u 1 + a) (1 : k) ∉ G.edgeIdeal k ^ 3 →
      monomial (Finsupp.single u 1 + a) (1 : k) ∉ (G.edgeIdeal k ^ 3).integralClosureIdeal :=
    fun {u} hau hu_notI3 huL ↦ by
      rcases (mem_integralClosure_edgeIdeal_cube_iff G _).mp huL with
        hu3 | ⟨C', D', hC', hD', hC'cl, hD'cl, hdisj', ha'⟩
      · exact hu_notI3 hu3
      · refine ha_notL ((mem_integralClosure_edgeIdeal_cube_iff G a).mpr
          (Or.inr ⟨C', D', hC', hD', hC'cl, hD'cl, hdisj', fun v hv ↦ ?_⟩))
        rcases eq_or_ne v u with rfl | hvu
        · exact hau
        · simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne hvu] using ha' v hv
  have hy_notP : X y ∉ P := fun hyP ↦ hnotL hay1 hy_notI3 (by
    have hyL := hcol ▸ hyP
    rwa [Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul] at hyL)
  have hz_notP : X z ∉ P := fun hzP ↦ hnotL haz1 hz_notI3 (by
    have hzL := hcol ▸ hzP
    rwa [Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul] at hzL)
  have hyz_P : (X y * X z : MvPolynomial V k) ^ 3 ∈ P := by
    rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul]
    exact Ideal.le_integralClosureIdeal _ (Ideal.mul_mem_right _ _
      (Ideal.pow_mem_pow (mul_X_mem_edgeIdeal_of_adj k hadj_yz) 3))
  exact (hP.mem_or_mem (hP.mem_of_pow_mem 3 hyz_P)).elim hy_notP hz_notP

/-- **Third-power colon equality**:
if `P` is prime and `((G.edgeIdeal k ^ 3).integralClosureIdeal).colon {monomial a 1} = P`,
then `(G.edgeIdeal k ^ 3).colon {monomial a 1} = P`. -/
theorem thm_third_power_colon {V k : Type*} [Field k] [Finite V] (G : SimpleGraph V)
    {a : V →₀ ℕ} {P : Ideal (MvPolynomial V k)} (hP : P.IsPrime)
    (hcol : ((G.edgeIdeal k ^ 3).integralClosureIdeal).colon
      ({monomial a (1 : k)} : Set (MvPolynomial V k)) = P) :
    (G.edgeIdeal k ^ 3).colon ({monomial a (1 : k)} : Set (MvPolynomial V k)) = P := by
  classical
  let L := (G.edgeIdeal k ^ 3).integralClosureIdeal
  have hL_mon : IsMonomialIdeal L :=
    (isMonomialIdeal_edgeIdeal G).isMonomialIdeal_integralClosureIdeal_pow 3
  have hPass : P ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ L) := by
    rw [← Ideal.ideal_associatedPrimes_eq_quotient, Submodule.AssociatePrimes.mem_iff,
      Submodule.isAssociatedPrime_iff]
    exact ⟨hP, monomial a 1, hcol.symm⟩
  have hP_eq := hL_mon.eq_coordVarIdeal_of_isAssociatedPrime hPass
  have ha_notL : monomial a (1 : k) ∉ L := fun haL ↦ by
    apply hP.ne_top; rw [← hcol]
    exact eq_top_iff.mpr fun r _ ↦ Submodule.mem_colon_singleton.mpr (L.mul_mem_left r haL)
  refine le_antisymm ?_ ?_
  · rw [← hcol]; intro r hr
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hr ⊢
    exact Ideal.le_integralClosureIdeal _ hr
  · rw [hP_eq, coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨x, hxP, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X,
      monomial_mul_monomial, one_mul]
    by_contra hx_notI3
    have hx_L : monomial (Finsupp.single x 1 + a) (1 : k) ∈ L := by
      have hx_col : X x ∈ L.colon ({monomial a (1 : k)} : Set (MvPolynomial V k)) := hcol ▸ hxP
      rwa [Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul] at hx_col
    rcases (mem_integralClosure_edgeIdeal_cube_iff G (Finsupp.single x 1 + a)).mp hx_L with
      hxI3 | ⟨C, D, hC, hD, hCcl, hDcl, hdisj, ha_le⟩
    · exact hx_notI3 hxI3
    · have hxCD : x ∈ C ∪ D := by
        by_contra hnot
        refine ha_notL ((mem_integralClosure_edgeIdeal_cube_iff G a).mpr
          (Or.inr ⟨C, D, hC, hD, hCcl, hDcl, hdisj, fun v hv ↦ ?_⟩))
        have hvx : v ≠ x := fun heq ↦ hnot (heq ▸ hv)
        simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne hvx] using ha_le v hv
      rcases Finset.mem_union.mp hxCD with hxC | hxD
      · exact third_power_x_in_C_contra hP hcol ha_notL hx_notI3 hC hD hCcl hDcl hdisj
          (fun v hv ↦ ha_le v (Finset.mem_union.mpr hv)) hxC
      · exact third_power_x_in_C_contra hP hcol ha_notL hx_notI3 hD hC hDcl hCcl
          (fun d hd c hc ↦ ⟨(hdisj c hc d hd).1.symm, fun hadj ↦ (hdisj c hc d hd).2 hadj.symm⟩)
          (fun v hv ↦ ha_le v (Finset.mem_union.mpr hv.symm)) hxD

/-- Monomial colon equality for general nonzero scalar multiples `monomial a c` (`c ≠ 0`). -/
theorem thm_third_power_colon_monomial {V k : Type*} [Field k] [Finite V] (G : SimpleGraph V)
    {a : V →₀ ℕ} {c : k} (hc : c ≠ 0) {P : Ideal (MvPolynomial V k)} (hP : P.IsPrime)
    (hcol : ((G.edgeIdeal k ^ 3).integralClosureIdeal).colon
      ({monomial a c} : Set (MvPolynomial V k)) = P) :
    (G.edgeIdeal k ^ 3).colon ({monomial a c} : Set (MvPolynomial V k)) = P := by
  rw [colon_monomial_eq_colon_monomial_one _ a hc] at hcol ⊢
  exact thm_third_power_colon G hP hcol

/-- **Third-power associated-prime containment**:
`Ass(S / \overline{I(G)^3}) ⊆ Ass(S / I(G)^3)`. -/
theorem thm_third_power_ass {V k : Type*} [Field k] [Finite V] (G : SimpleGraph V) :
    associatedPrimes (MvPolynomial V k)
        (MvPolynomial V k ⧸ (G.edgeIdeal k ^ 3).integralClosureIdeal) ⊆
      associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ G.edgeIdeal k ^ 3) := by
  intro P hP
  have hL_mon : IsMonomialIdeal (G.edgeIdeal k ^ 3).integralClosureIdeal :=
    (isMonomialIdeal_edgeIdeal G).isMonomialIdeal_integralClosureIdeal_pow 3
  obtain ⟨_, α, hα⟩ := hL_mon.exists_monomial_colon_eq_of_isAssociatedPrime hP
  have hcol := thm_third_power_colon G hP.isPrime hα
  rw [← Ideal.ideal_associatedPrimes_eq_quotient, Submodule.AssociatePrimes.mem_iff,
    Submodule.isAssociatedPrime_iff]
  exact ⟨hP.isPrime, monomial α 1, hcol.symm⟩

/-- For every `P ∈ Ass(S / \overline{I(G)^3})`, `v_P(I(G)^3) ≤ v_P(\overline{I(G)^3})`. -/
theorem localVNumber_edgeIdeal_cube_le_integralClosure {V k : Type*} [Field k] [Finite V]
    (G : SimpleGraph V) {P : Ideal (MvPolynomial V k)}
    (hP : P ∈ associatedPrimes (MvPolynomial V k)
      (MvPolynomial V k ⧸ (G.edgeIdeal k ^ 3).integralClosureIdeal)) :
    localVNumber (G.edgeIdeal k ^ 3) P ≤
      localVNumber (G.edgeIdeal k ^ 3).integralClosureIdeal P := by
  have hL_mon : IsMonomialIdeal (G.edgeIdeal k ^ 3).integralClosureIdeal :=
    (isMonomialIdeal_edgeIdeal G).isMonomialIdeal_integralClosureIdeal_pow 3
  obtain ⟨α, hdeg, hcol⟩ := exists_monomial_colon_eq_of_isAssociatedPrime_vNumber hL_mon hP
  rw [← hdeg]
  exact localVNumber_le_of_monomial (thm_third_power_colon G hP.isPrime hcol)

/-- **Third-power $v$-number inequality**:
`v(I(G)^3) ≤ v(\overline{I(G)^3})`. -/
theorem thm_third_power_vNumber {V k : Type*} [Field k] [Finite V] (G : SimpleGraph V) :
    vNumber (G.edgeIdeal k ^ 3) ≤ vNumber (G.edgeIdeal k ^ 3).integralClosureIdeal := by
  have _ : Fintype V := Fintype.ofFinite V
  let L := (G.edgeIdeal k ^ 3).integralClosureIdeal
  have hL_mon : IsMonomialIdeal L :=
    (isMonomialIdeal_edgeIdeal G).isMonomialIdeal_integralClosureIdeal_pow 3
  have hL_ne : L ≠ ⊤ := fun htop ↦ by
    have h0 : monomial (0 : V →₀ ℕ) (1 : k) ∈ L := htop ▸ Submodule.mem_top
    have h3 : (3 : ℝ) ≤ fracMatchingNum G 0 := (lem_criterion_int G 3 0).mp h0
    have hy1 : (fun _ : V ↦ (1 : ℝ)) ∈ coveringPolyhedron G :=
      mem_coveringPolyhedron_iff.mpr ⟨fun _ ↦ zero_le_one, fun _ _ _ ↦ by norm_num⟩
    have hle := fracMatchingNum_le_sum_covering (a := 0) hy1
    simp only [Pi.zero_apply, CharP.cast_eq_zero, zero_mul, finsum_zero] at hle
    linarith
  obtain ⟨P, hP, hPloc, _⟩ := exists_isAssociatedPrime_vNumber_eq hL_mon hL_ne
  exact (vNumber_le_localVNumber (thm_third_power_ass G hP)).trans
    ((localVNumber_edgeIdeal_cube_le_integralClosure G hP).trans hPloc.le)

end ThirdPowerTheorem

end Papers.arxiv_2610_31901
