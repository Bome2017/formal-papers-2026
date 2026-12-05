module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxwell West, M. Cerezo, Martin Larocca,
   "Ambient unitaries don't enable shallow group designs", arXiv:2608.13528,
   https://arxiv.org/abs/2608.13528. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13528.Majorana
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Shallow Matchgate 2-Design Lower Bound (Section 3.1, Corollary 1 of `arXiv:2608.13528`)

This module proves the exact matchgate Haar OTOC evaluation (Eq. (17)) and **Corollary 1**
(`cor:matchgate`) from Section 3.1 of Maxwell West, M. Cerezo, and Martin Larocca, *"Ambient
unitaries don't enable shallow group designs"* (`arXiv:2608.13528`).

## Main results

* `Papers.arxiv_2608_13528.matchgate_majorana_otoc`: for any `n ≥ 1` and any subset `S` of
  Majorana indices, `E_{W ~ μ_MG} F_{\bar L}(Ad_W(c_S)) = C(2n - 2, |S|) / C(2n, |S|)` on the
  last qubit.
* `Papers.arxiv_2608_13528.matchgate_shallow_design_lower_bound`: **Corollary 1
  (`cor:matchgate`)** — for even `n ≥ 2` and `2 * (L + 1) ≤ n`,
  `‖Φ_{μE}^(2) - Φ_{μ_{MG_n}}^(2)‖_◇ ≥ 1 - (n + 1) / (2(2n - 1))`.
* `Papers.arxiv_2608_13528.matchgate_shallow_design_lower_bound_odd`: odd-`n` analogue using
  `X_{(n-1)/2}` (`main.tex:946–947`).
* `Papers.arxiv_2608_13528.matchgate_shallow_design_witness`: concrete non-vacuity witness at
  `n = 4, L = 1`.
-/

public section

namespace Papers.arxiv_2608_13528

open Matrix MeasureTheory Cslib.Quantum Cslib.BitString Finset
open scoped Kronecker BigOperators

/-! ### Degree-`r` Majorana closure and exact matchgate OTOC (Eq. (17)) -/

private theorem listProd_anticomm_swap {n r : ℕ}
    {f : Fin r → Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hanti : ∀ i j : Fin r, i ≠ j → f i * f j = -(f j * f i))
    (i j : Fin r) (hij : i ≠ j) :
    (List.ofFn fun k ↦ f (Equiv.swap i j k)).prod = -(List.ofFn f).prod := by
  have hpair : ∀ (x y : Fin r) (l : List (Fin r)),
      (∀ z ∈ l, z ≠ x ∧ z ≠ y) → x ≠ y →
      (f x * ((l.map f).prod * f y)) = -(f y * ((l.map f).prod * f x)) := by
    intro x y l hl hxy
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, Matrix.one_mul]
      exact hanti x y hxy
    | cons z zs ih =>
      have hz := hl z (List.mem_cons_self ..)
      have hzs : ∀ w ∈ zs, w ≠ x ∧ w ≠ y := fun w hw ↦ hl w (List.mem_cons_of_mem z hw)
      simp only [List.map_cons, List.prod_cons]
      calc
        f x * (f z * (zs.map f).prod * f y)
          = (f x * f z) * ((zs.map f).prod * f y) := by simp only [Matrix.mul_assoc]
        _ = (-(f z * f x)) * ((zs.map f).prod * f y) := by rw [hanti x z hz.1.symm]
        _ = -(f z * (f x * ((zs.map f).prod * f y))) := by
            simp only [Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(f z * (-(f y * ((zs.map f).prod * f x)))) := by rw [ih hzs]
        _ = (f z * f y) * ((zs.map f).prod * f x) := by
            simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
        _ = (-(f y * f z)) * ((zs.map f).prod * f x) := by rw [hanti z y hz.2]
        _ = -(f y * (f z * (zs.map f).prod * f x)) := by
            simp only [Matrix.neg_mul, Matrix.mul_assoc]
  have hlt : ∀ {a b : Fin r}, a < b →
      (List.ofFn fun k ↦ f (Equiv.swap a b k)).prod = -(List.ofFn f).prod := by
    intro a b hab
    let l₁ : List (Fin r) := (List.finRange r).take a.1
    let l₂ : List (Fin r) := ((List.finRange r).drop (a.1 + 1)).take (b.1 - a.1 - 1)
    let l₃ : List (Fin r) := (List.finRange r).drop (b.1 + 1)
    have hsplit : List.finRange r = l₁ ++ [a] ++ l₂ ++ [b] ++ l₃ := by
      apply List.ext_getElem
      · simp only [l₁, l₂, l₃, List.length_append, List.length_take, List.length_drop,
          List.length_finRange, List.length_singleton]
        omega
      · intro k hk₁ hk₂
        have ha_lt : a.1 < r := a.2
        have hb_lt : b.1 < r := b.2
        have hk_lt : k < r := by simpa only [List.length_finRange] using hk₁
        simp only [List.getElem_finRange]
        ext
        simp only [l₁, l₂, l₃, List.getElem_append, List.length_append, List.length_take,
          List.length_drop, List.length_finRange, List.length_singleton]
        split_ifs <;> simp only [List.getElem_take, List.getElem_drop, List.getElem_finRange,
          List.getElem_singleton, Fin.val_cast] <;> omega
    have hl₂_mem : ∀ z ∈ l₂, z ≠ a ∧ z ≠ b := by
      intro z hz
      rw [List.mem_iff_getElem] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      have hlen : t < b.1 - a.1 - 1 := by
        simp only [l₂, List.length_take, List.length_drop, List.length_finRange] at ht
        omega
      have hval : (l₂[t]'ht).1 = a.1 + 1 + t := by simp [l₂]
      constructor <;> intro heq <;> have := congrArg Fin.val heq <;> omega
    have hmap_id : (List.ofFn f) = (List.finRange r).map f := List.ofFn_eq_map
    have hmap_sw : (List.ofFn fun k ↦ f (Equiv.swap a b k)) =
        (List.finRange r).map (fun k ↦ f (Equiv.swap a b k)) := List.ofFn_eq_map
    have hfix₁ : l₁.map (fun k ↦ f (Equiv.swap a b k)) = l₁.map f := by
      refine List.map_congr_left fun z hz ↦ ?_
      rw [List.mem_iff_getElem] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      have hlt_a : (l₁[t]'ht).1 < a.1 := by
        simp only [l₁, List.length_take, List.length_finRange] at ht
        simp [l₁]; omega
      have hna : l₁[t]'ht ≠ a := fun h ↦ by have := congrArg Fin.val h; omega
      have hnb : l₁[t]'ht ≠ b := fun h ↦ by have := congrArg Fin.val h; omega
      rw [Equiv.swap_apply_of_ne_of_ne hna hnb]
    have hfix₂ : l₂.map (fun k ↦ f (Equiv.swap a b k)) = l₂.map f := by
      refine List.map_congr_left fun z hz ↦ ?_
      rw [Equiv.swap_apply_of_ne_of_ne (hl₂_mem z hz).1 (hl₂_mem z hz).2]
    have hfix₃ : l₃.map (fun k ↦ f (Equiv.swap a b k)) = l₃.map f := by
      refine List.map_congr_left fun z hz ↦ ?_
      rw [List.mem_iff_getElem] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      have hgt_b : b.1 < (l₃[t]'ht).1 := by simp [l₃]; omega
      have hna : l₃[t]'ht ≠ a := fun h ↦ by have := congrArg Fin.val h; omega
      have hnb : l₃[t]'ht ≠ b := fun h ↦ by have := congrArg Fin.val h; omega
      rw [Equiv.swap_apply_of_ne_of_ne hna hnb]
    rw [hmap_sw, hmap_id, hsplit]
    simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      hfix₁, hfix₂, hfix₃, Equiv.swap_apply_left, Equiv.swap_apply_right]
    have hmid := hpair b a l₂ (fun z hz ↦ ⟨(hl₂_mem z hz).2, (hl₂_mem z hz).1⟩) (ne_of_gt hab)
    calc
      (l₁.map f).prod * f b * (l₂.map f).prod * f a * (l₃.map f).prod
        = (l₁.map f).prod * (f b * ((l₂.map f).prod * f a)) * (l₃.map f).prod := by
          simp only [Matrix.mul_assoc]
      _ = (l₁.map f).prod * (-(f a * ((l₂.map f).prod * f b))) * (l₃.map f).prod := by rw [hmid]
      _ = -((l₁.map f).prod * f a * (l₂.map f).prod * f b * (l₃.map f).prod) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt h
  · rw [Equiv.swap_comm]; exact hlt h

private theorem listProd_anticomm_perm {n r : ℕ}
    {f : Fin r → Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hanti : ∀ i j : Fin r, i ≠ j → f i * f j = -(f j * f i)) (σ : Equiv.Perm (Fin r)) :
    (List.ofFn fun k ↦ f (σ k)).prod = ((Equiv.Perm.sign σ : ℤ) : ℂ) • (List.ofFn f).prod := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul τ a b hab ih =>
    have hanti' : ∀ i j : Fin r, i ≠ j → f (τ i) * f (τ j) = -(f (τ j) * f (τ i)) := fun i j hij ↦
      hanti (τ i) (τ j) (fun h ↦ hij (τ.injective h))
    have hcomp : (fun k ↦ f ((Equiv.swap a b * τ) k)) =
        (fun k ↦ f (τ (Equiv.swap (τ.symm a) (τ.symm b) k))) := by
      ext k
      simp only [Equiv.Perm.mul_apply]
      congr 1
      by_cases h1 : τ k = a
      · have hk : k = τ.symm a := by rw [← h1, Equiv.symm_apply_apply]
        subst hk; simp
      · by_cases h2 : τ k = b
        · have hk : k = τ.symm b := by rw [← h2, Equiv.symm_apply_apply]
          subst hk; simp
        · have hk1 : k ≠ τ.symm a := fun h ↦ h1 (by rw [h, Equiv.apply_symm_apply])
          have hk2 : k ≠ τ.symm b := fun h ↦ h2 (by rw [h, Equiv.apply_symm_apply])
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hk1 hk2]
    have hne : τ.symm a ≠ τ.symm b := fun h ↦ hab (τ.symm.injective h)
    rw [hcomp, listProd_anticomm_swap hanti' (τ.symm a) (τ.symm b) hne, ih,
      Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]
    simp [neg_smul]

private theorem listProd_ofFn_sum {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {r : ℕ} (g : Fin r → α → Matrix β β ℂ) :
    (List.ofFn fun i : Fin r ↦ ∑ x : α, g i x).prod =
      ∑ φ : Fin r → α, (List.ofFn fun i : Fin r ↦ g i (φ i)).prod := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun i x ↦ g i.succ x), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    let e : (Fin (r + 1) → α) ≃ α × (Fin r → α) :=
      { toFun := fun φ ↦ (φ 0, fun i ↦ φ i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun φ ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨x, φ⟩ ↦ by ext <;> rfl }
    rw [← Fintype.sum_prod_type', ← Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun ⟨x, φ⟩ _ ↦ ?_
    simp [e, List.ofFn_succ]

private theorem majoranaListProd_injective_eq_pm_majoranaProd {n r : ℕ}
    {f : Fin r → Fin (2 * n)} (hf : Function.Injective f) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (List.ofFn fun i : Fin r ↦ majorana n (f i)).prod =
        s • majoranaProd n (Finset.image f Finset.univ) := by
  let T := Finset.image f Finset.univ
  have hTcard : T.card = r := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let g : Fin r → Fin (2 * n) :=
    fun i ↦ (T.sort (· ≤ ·)).get ⟨i.1, by rw [T.length_sort, hTcard]; exact i.2⟩
  have hg_inj : Function.Injective g := by
    intro i j hij
    exact Fin.ext (Fin.mk.inj ((List.Nodup.get_inj_iff (T.sort_nodup _)).mp hij))
  have hrange : ∀ i : Fin r, ∃ j : Fin r, g j = f i := by
    intro i
    have hmem : f i ∈ T.sort (· ≤ ·) :=
      (Finset.mem_sort _).mpr (Finset.mem_image_of_mem f (Finset.mem_univ i))
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
    refine ⟨⟨j.1, by rw [← hTcard, ← T.length_sort (· ≤ ·)]; exact j.2⟩, hj⟩
  have hperm : ∃ σ : Equiv.Perm (Fin r), ∀ i, f i = g (σ i) := by
    choose σ hσ using hrange
    have hσ_inj : Function.Injective σ := fun i j hij ↦ hf (by rw [← hσ i, ← hσ j, hij])
    exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj), fun i ↦ (hσ i).symm⟩
  obtain ⟨σ, hσ⟩ := hperm
  have hanti : ∀ i j : Fin r, i ≠ j →
      majorana n (g i) * majorana n (g j) = -(majorana n (g j) * majorana n (g i)) := fun i j hij ↦
    majorana_anticommute (fun h ↦ hij (hg_inj h))
  have hlist_eq : (List.ofFn fun i : Fin r ↦ majorana n (f i)) =
      (List.ofFn fun i : Fin r ↦ majorana n (g (σ i))) := by
    congr 1; ext i; rw [hσ i]
  have hprod_g : (List.ofFn fun i : Fin r ↦ majorana n (g i)).prod = majoranaProd n T := by
    rw [majoranaProd_eq]
    congr 1
    apply List.ext_getElem
    · simp [T.length_sort, hTcard]
    · intro k hk₁ hk₂; simp [g]
  rw [hlist_eq, listProd_anticomm_perm hanti σ, hprod_g]
  refine ⟨((Equiv.Perm.sign σ : ℤ) : ℂ), ?_, rfl⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private theorem adMatrix_majoranaProd_eq_sum {n : ℕ} (W : matchgateGroup n)
    (S : Finset (Fin (2 * n))) :
    adMatrix (W : Matrix _ _ ℂ) (majoranaProd n S) =
      ∑ T ∈ Finset.powersetCard S.card Finset.univ,
        (((2 ^ n : ℂ)⁻¹) * ((majoranaProd n T)ᴴ * adMatrix (W : Matrix _ _ ℂ)
          (majoranaProd n S)).trace) • majoranaProd n T := by
  have hexists : ∃ c : Finset (Fin (2 * n)) → ℂ,
      adMatrix (W : Matrix _ _ ℂ) (majoranaProd n S) =
        ∑ T ∈ Finset.powersetCard S.card Finset.univ, c T • majoranaProd n T := by
    let r := S.card
    let l := S.sort (· ≤ ·)
    have hl_len : l.length = r := S.length_sort _
    let a : Fin r → Fin (2 * n) := fun i ↦ l.get ⟨i.1, by rw [hl_len]; exact i.2⟩
    have ha_inj : Function.Injective a := by
      intro i j hij
      exact Fin.ext (Fin.mk.inj ((List.Nodup.get_inj_iff (S.sort_nodup _)).mp hij))
    have hprodS : majoranaProd n S = (List.ofFn fun i : Fin r ↦ majorana n (a i)).prod := by
      rw [majoranaProd_eq]
      congr 1
      apply List.ext_getElem
      · simp [l, hl_len]
      · intro k hk₁ hk₂; simp [a, l]
    have hAd_prod : ∀ (g : Fin r → Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
        adMatrix (W : Matrix _ _ ℂ) (List.ofFn g).prod =
          (List.ofFn fun i : Fin r ↦ adMatrix (W : Matrix _ _ ℂ) (g i)).prod := by
      have hW_mem : (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ∈
          unitaryGroup (Fin n → Bool) ℂ := W.1.prop
      have hWW : (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
          (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := (mem_unitaryGroup_iff').mp hW_mem
      have hWW' : (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
          (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ = 1 := (mem_unitaryGroup_iff).mp hW_mem
      have hmul_ad : ∀ X Y : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
          adMatrix (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (X * Y) =
          adMatrix (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) X *
            adMatrix (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) Y := fun X Y ↦ by
        simp only [adMatrix_apply, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ
          (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ), hWW, Matrix.one_mul]
      have h1_ad : adMatrix (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) 1 = 1 := by
        rw [adMatrix_apply, Matrix.mul_one, hWW']
      intro g
      have hlist : ∀ (xs : List (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)),
          adMatrix (W : Matrix _ _ ℂ) xs.prod = (xs.map (adMatrix (W : Matrix _ _ ℂ))).prod := by
        intro xs
        induction xs with
        | nil => exact h1_ad
        | cons x xs ih => rw [List.prod_cons, hmul_ad, ih, List.map_cons, List.prod_cons]
      rw [hlist, List.map_ofFn]
      rfl
    let f : Fin r → Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      fun i ↦ adMatrix (W : Matrix _ _ ℂ) (majorana n (a i))
    have hf_anti : ∀ i j : Fin r, i ≠ j → f i * f j = -(f j * f i) := by
      intro i j hij
      have hWW : (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
          (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := (mem_unitaryGroup_iff').mp W.1.prop
      have hmul : ∀ X Y : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
          adMatrix (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) X *
            adMatrix (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) Y =
          adMatrix (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (X * Y) := fun X Y ↦ by
        simp only [adMatrix_apply, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ
          (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ), hWW, Matrix.one_mul]
      rw [hmul, hmul, majorana_anticommute (fun h ↦ hij (ha_inj h)), map_neg]
    have havg : ((r.factorial : ℕ) : ℂ) • adMatrix (W : Matrix _ _ ℂ) (majoranaProd n S) =
        ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
          (List.ofFn fun i : Fin r ↦ f (σ i)).prod := by
      have hterm : ∀ σ : Equiv.Perm (Fin r),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) • (List.ofFn fun i : Fin r ↦ f (σ i)).prod =
            (List.ofFn f).prod := by
        intro σ
        rw [listProd_anticomm_perm hf_anti σ, smul_smul]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ, hprodS, hAd_prod]
    let R := matchgateRot n (W : Matrix _ _ ℂ)
    have hfac_ne : ((r.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hexpand : ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
        (List.ofFn fun i : Fin r ↦ f (σ i)).prod =
        ∑ φ : Fin r → Fin (2 * n),
          ((Matrix.of fun i j : Fin r ↦ (R (φ i) (a j) : ℂ)).det) •
            (List.ofFn fun i : Fin r ↦ majorana n (φ i)).prod := by
      have hσ_exp : ∀ σ : Equiv.Perm (Fin r),
          (List.ofFn fun i : Fin r ↦ f (σ i)).prod =
            ∑ φ : Fin r → Fin (2 * n),
              (∏ i : Fin r, (R (φ i) (a (σ i)) : ℂ)) •
                (List.ofFn fun i : Fin r ↦ majorana n (φ i)).prod := by
        intro σ
        have hf_eq : (fun i : Fin r ↦ f (σ i)) =
            fun i : Fin r ↦ ∑ b : Fin (2 * n), (R b (a (σ i)) : ℂ) • majorana n b := by
          funext i; exact matchgateGroup_adMatrix_majorana W (a (σ i))
        rw [hf_eq, listProd_ofFn_sum]
        refine Finset.sum_congr rfl fun φ _ ↦ ?_
        have hsmul : ∀ (k : ℕ) (c : Fin k → ℂ) (M : Fin k → Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
            (List.ofFn fun i : Fin k ↦ c i • M i).prod =
              (∏ i : Fin k, c i) • (List.ofFn M).prod := by
          intro k c M
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [List.ofFn_succ, List.prod_cons, ihk (fun i ↦ c i.succ) (fun i ↦ M i.succ),
              Matrix.smul_mul, Matrix.mul_smul, smul_smul, Fin.prod_univ_succ, List.ofFn_succ,
              List.prod_cons]
        exact hsmul r (fun i ↦ (R (φ i) (a (σ i)) : ℂ)) (fun i ↦ majorana n (φ i))
      simp_rw [hσ_exp, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      rw [← Finset.sum_smul]
      congr 1
      rw [← Matrix.det_transpose, Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp [Matrix.transpose_apply, Matrix.of_apply]
    rw [hexpand] at havg
    have hkill : ∀ φ : Fin r → Fin (2 * n), ¬ Function.Injective φ →
        (Matrix.of fun i j : Fin r ↦ (R (φ i) (a j) : ℂ)).det = 0 := by
      intro φ hnot
      rw [Function.Injective] at hnot
      push Not at hnot
      obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot
      exact Matrix.det_zero_of_row_eq hij_ne (funext fun k ↦ by simp [hij_eq])
    let coeff : (Fin r → Fin (2 * n)) → ℂ := fun φ ↦
      ((r.factorial : ℕ) : ℂ)⁻¹ * (Matrix.of fun i j : Fin r ↦ (R (φ i) (a j) : ℂ)).det
    have hsum_inj : adMatrix (W : Matrix _ _ ℂ) (majoranaProd n S) =
        ∑ φ ∈ Finset.univ.filter (fun φ : Fin r → Fin (2 * n) ↦ Function.Injective φ),
          coeff φ • (List.ofFn fun i : Fin r ↦ majorana n (φ i)).prod := by
      have h1 : adMatrix (W : Matrix _ _ ℂ) (majoranaProd n S) =
          ∑ φ : Fin r → Fin (2 * n),
            coeff φ • (List.ofFn fun i : Fin r ↦ majorana n (φ i)).prod := by
        calc
          adMatrix (W : Matrix _ _ ℂ) (majoranaProd n S)
            = ((r.factorial : ℕ) : ℂ)⁻¹ •
                (((r.factorial : ℕ) : ℂ) • adMatrix (W : Matrix _ _ ℂ) (majoranaProd n S)) := by
              rw [smul_smul, inv_mul_cancel₀ hfac_ne, one_smul]
          _ = ((r.factorial : ℕ) : ℂ)⁻¹ •
                ∑ φ : Fin r → Fin (2 * n),
                  ((Matrix.of fun i j : Fin r ↦ (R (φ i) (a j) : ℂ)).det) •
                    (List.ofFn fun i : Fin r ↦ majorana n (φ i)).prod := by rw [havg]
          _ = _ := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun φ _ ↦ by rw [smul_smul]
      rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun φ : Fin r → Fin (2 * n) ↦ Function.Injective φ)]
      have hzero : ∑ φ ∈ Finset.univ.filter (fun φ : Fin r → Fin (2 * n) ↦ ¬ Function.Injective φ),
          coeff φ • (List.ofFn fun i : Fin r ↦ majorana n (φ i)).prod = 0 := by
        refine Finset.sum_eq_zero fun φ hφ ↦ ?_
        have hnot := (Finset.mem_filter.mp hφ).2
        simp [coeff, hkill φ hnot]
      rw [hzero, add_zero]
    let sgn : (Fin r → Fin (2 * n)) → ℂ := fun φ ↦
      if h : Function.Injective φ then
        Classical.choose (majoranaListProd_injective_eq_pm_majoranaProd h)
      else 0
    have hsgn_spec : ∀ (φ : Fin r → Fin (2 * n)) (h : Function.Injective φ),
        (List.ofFn fun i : Fin r ↦ majorana n (φ i)).prod =
          sgn φ • majoranaProd n (Finset.image φ Finset.univ) := fun φ h ↦ by
      simp only [sgn, h, ↓reduceDIte]
      exact (Classical.choose_spec (majoranaListProd_injective_eq_pm_majoranaProd h)).2
    refine ⟨fun T ↦ ∑ φ ∈ (Finset.univ.filter (fun φ : Fin r → Fin (2 * n) ↦
        Function.Injective φ)).filter (fun φ ↦ Finset.image φ Finset.univ = T),
        coeff φ * sgn φ, ?_⟩
    rw [hsum_inj]
    have hmap : ∀ φ ∈ Finset.univ.filter (fun φ : Fin r → Fin (2 * n) ↦ Function.Injective φ),
        Finset.image φ Finset.univ ∈ Finset.powersetCard r Finset.univ := by
      intro φ hφ
      have hinj := (Finset.mem_filter.mp hφ).2
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _,
        by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun φ hφ ↦ ?_
    obtain ⟨hφ_inj, hφ_img⟩ := Finset.mem_filter.mp hφ
    have hinj := (Finset.mem_filter.mp hφ_inj).2
    rw [hsgn_spec φ hinj, hφ_img, smul_smul]
  obtain ⟨c, hc⟩ := hexists
  rw [hc]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  congr 1
  rw [Matrix.mul_sum, trace_sum]
  simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, trace_majoranaProd_conjTranspose_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, hT, ↓reduceIte]
  have hpos : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp [hpos]

private theorem sum_majoranaProd_otoc_invariant {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (W : matchgateGroup n) :
    let e := splitQubitsEquiv (n - 1) n (by omega)
    ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin (2 * n))),
        pauliOTOC ((adMatrix (W : Matrix _ _ ℂ) (majoranaProd n S)).submatrix e.symm e.symm) =
      ∑ T ∈ Finset.powersetCard r (Finset.univ : Finset (Fin (2 * n))),
        pauliOTOC ((majoranaProd n T).submatrix e.symm e.symm) := by
  intro e
  let E := Finset.powersetCard r (Finset.univ : Finset (Fin (2 * n)))
  let U : Finset (Fin (2 * n)) → Finset (Fin (2 * n)) → ℂ := fun T S ↦
    ((2 ^ n : ℂ)⁻¹) * ((majoranaProd n T)ᴴ * adMatrix (W : Matrix _ _ ℂ) (majoranaProd n S)).trace
  have hU_orth : ∀ T ∈ E, ∀ T' ∈ E,
      ∑ S ∈ E, star (U T S) * U T' S = if T = T' then 1 else 0 := by
    intro T hT T' hT'
    have hTr : T.card = r := (Finset.mem_powersetCard.mp hT).2
    have hT'r : T'.card = r := (Finset.mem_powersetCard.mp hT').2
    let Wm : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := W
    have hW_inv_coe : ((W⁻¹ : matchgateGroup n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        Wmᴴ := rfl
    have hWW' : Wm * Wmᴴ = 1 := (mem_unitaryGroup_iff).mp W.1.prop
    have hV_eq : ∀ A S,
        ((majoranaProd n S)ᴴ * adMatrix Wmᴴ (majoranaProd n A)).trace =
          star (((majoranaProd n A)ᴴ * adMatrix Wm (majoranaProd n S)).trace) := by
      intro A S
      rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, adMatrix_apply,
        adMatrix_apply, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        trace_mul_comm]
      simp only [Matrix.mul_assoc]
      calc
        (Wmᴴ * (majoranaProd n A * (Wm * (majoranaProd n S)ᴴ))).trace
          = (Wmᴴ * majoranaProd n A * (Wm * (majoranaProd n S)ᴴ)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Wm * (majoranaProd n S)ᴴ * (Wmᴴ * majoranaProd n A)).trace :=
              trace_mul_comm _ _
        _ = (Wm * ((majoranaProd n S)ᴴ * (Wmᴴ * majoranaProd n A))).trace := by
              simp only [Matrix.mul_assoc]
    have hAd_T := adMatrix_majoranaProd_eq_sum W⁻¹ T
    have hAd_T' := adMatrix_majoranaProd_eq_sum W⁻¹ T'
    rw [hTr, hW_inv_coe] at hAd_T
    rw [hT'r, hW_inv_coe] at hAd_T'
    have hinner : ((adMatrix Wmᴴ (majoranaProd n T))ᴴ *
        adMatrix Wmᴴ (majoranaProd n T')).trace =
        ((majoranaProd n T)ᴴ * majoranaProd n T').trace := by
      simp only [adMatrix_apply, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Wm Wmᴴ, hWW', Matrix.one_mul]
      calc
        (Wmᴴ * ((majoranaProd n T)ᴴ * (majoranaProd n T' * Wm))).trace
          = ((majoranaProd n T)ᴴ * (majoranaProd n T' * Wm) * Wmᴴ).trace := trace_mul_comm _ _
        _ = ((majoranaProd n T)ᴴ * (majoranaProd n T' * (Wm * Wmᴴ))).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((majoranaProd n T)ᴴ * majoranaProd n T').trace := by rw [hWW', Matrix.mul_one]
    rw [hAd_T, hAd_T', conjTranspose_sum, Finset.sum_mul, trace_sum] at hinner
    simp only [Finset.mul_sum, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_sum,
      trace_smul, smul_eq_mul, trace_majoranaProd_conjTranspose_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq] at hinner
    have hcoeff : ∀ A S, ((2 ^ n : ℂ)⁻¹) *
        ((majoranaProd n S)ᴴ * adMatrix Wmᴴ (majoranaProd n A)).trace =
        star (U A S) := by
      intro A S
      simp only [U, star_mul', star_inv₀, star_pow, Complex.star_def, map_ofNat]
      rw [hV_eq A S, Complex.star_def]
    have hsum_eq : ∑ S ∈ E, U T S * star (U T' S) = if T = T' then 1 else 0 := by
      have hLHS2 : ∑ x ∈ E, (if x ∈ E then
          (((2 ^ n : ℂ)⁻¹) *
            ((majoranaProd n x)ᴴ * adMatrix Wmᴴ (majoranaProd n T')).trace) *
            (star (((2 ^ n : ℂ)⁻¹) *
              ((majoranaProd n x)ᴴ * adMatrix Wmᴴ (majoranaProd n T)).trace) *
              (2 ^ n : ℂ)) else 0) = (2 ^ n : ℂ) * ∑ S ∈ E, U T S * star (U T' S) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        simp only [hS, ↓reduceIte]
        rw [hcoeff T S, hcoeff T' S, star_star]
        ring
      change (∑ x ∈ E, if x ∈ E then
          (((2 ^ n : ℂ)⁻¹) *
            ((majoranaProd n x)ᴴ * adMatrix Wmᴴ (majoranaProd n T')).trace) *
            (star (((2 ^ n : ℂ)⁻¹) *
              ((majoranaProd n x)ᴴ * adMatrix Wmᴴ (majoranaProd n T)).trace) *
              (2 ^ n : ℂ)) else 0) = (if T = T' then (2 ^ n : ℂ) else 0) at hinner
      rw [hLHS2] at hinner
      have hpos : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
      by_cases h : T = T'
      · simp only [h, ↓reduceIte] at hinner ⊢
        exact mul_left_cancel₀ hpos (by rw [hinner, mul_one])
      · simp only [h, ↓reduceIte] at hinner ⊢
        exact (mul_eq_zero.mp hinner).resolve_left hpos
    have hconj := congrArg star hsum_eq
    simp only [star_sum, star_mul', star_star] at hconj
    rw [hconj]
    split_ifs <;> simp
  have hOTOC_sum : ∀ S ∈ E,
      pauliOTOC ((adMatrix (W : Matrix _ _ ℂ) (majoranaProd n S)).submatrix e.symm e.symm) =
        ((Fintype.card ((Fin (n - 1) → Bool) × (Fin (n - (n - 1)) → Bool)) : ℝ)⁻¹) *
          (∑ T ∈ E, ∑ T' ∈ E, star (U T S) * U T' S *
            (((majoranaProd n T).submatrix e.symm e.symm)ᴴ *
              hsProjLeft (Fin (n - 1) → Bool) (Fin (n - (n - 1)) → Bool)
                ((majoranaProd n T').submatrix e.symm e.symm)).trace).re := by
    intro S hS
    have hSr : S.card = r := (Finset.mem_powersetCard.mp hS).2
    rw [pauliOTOC_eq_hsProjLeft, adMatrix_majoranaProd_eq_sum W S, hSr]
    congr 1
    have hsub : (∑ T ∈ E, U T S • majoranaProd n T).submatrix e.symm e.symm =
        ∑ T ∈ E, U T S • (majoranaProd n T).submatrix e.symm e.symm := by
      ext i j; simp
    rw [hsub, conjTranspose_sum, map_sum, Finset.sum_mul, trace_sum]
    congr 1
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    simp only [Finset.mul_sum, conjTranspose_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul,
      trace_sum, trace_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun T' _ ↦ by ring
  calc
    ∑ S ∈ E, pauliOTOC ((adMatrix (W : Matrix _ _ ℂ) (majoranaProd n S)).submatrix e.symm e.symm)
      = ∑ S ∈ E, ((Fintype.card ((Fin (n - 1) → Bool) × (Fin (n - (n - 1)) → Bool)) : ℝ)⁻¹) *
          (∑ T ∈ E, ∑ T' ∈ E, star (U T S) * U T' S *
            (((majoranaProd n T).submatrix e.symm e.symm)ᴴ *
              hsProjLeft (Fin (n - 1) → Bool) (Fin (n - (n - 1)) → Bool)
                ((majoranaProd n T').submatrix e.symm e.symm)).trace).re :=
        Finset.sum_congr rfl hOTOC_sum
    _ = ((Fintype.card ((Fin (n - 1) → Bool) × (Fin (n - (n - 1)) → Bool)) : ℝ)⁻¹) *
          (∑ S ∈ E, ∑ T ∈ E, ∑ T' ∈ E, star (U T S) * U T' S *
            (((majoranaProd n T).submatrix e.symm e.symm)ᴴ *
              hsProjLeft (Fin (n - 1) → Bool) (Fin (n - (n - 1)) → Bool)
                ((majoranaProd n T').submatrix e.symm e.symm)).trace).re := by
        rw [← Finset.mul_sum, Complex.re_sum]
    _ = ((Fintype.card ((Fin (n - 1) → Bool) × (Fin (n - (n - 1)) → Bool)) : ℝ)⁻¹) *
          (∑ T ∈ E, ∑ T' ∈ E, (∑ S ∈ E, star (U T S) * U T' S) *
            (((majoranaProd n T).submatrix e.symm e.symm)ᴴ *
              hsProjLeft (Fin (n - 1) → Bool) (Fin (n - (n - 1)) → Bool)
                ((majoranaProd n T').submatrix e.symm e.symm)).trace).re := by
        congr 2
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T' _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ((Fintype.card ((Fin (n - 1) → Bool) × (Fin (n - (n - 1)) → Bool)) : ℝ)⁻¹) *
          (∑ T ∈ E,
            (((majoranaProd n T).submatrix e.symm e.symm)ᴴ *
              hsProjLeft (Fin (n - 1) → Bool) (Fin (n - (n - 1)) → Bool)
                ((majoranaProd n T).submatrix e.symm e.symm)).trace).re := by
        congr 2
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        rw [Finset.sum_eq_single T
          (fun T' hT' hne ↦ by rw [hU_orth T hT T' hT']; simp [Ne.symm hne])
          (fun h ↦ (h hT).elim), hU_orth T hT T hT]
        simp
    _ = ∑ T ∈ E, pauliOTOC ((majoranaProd n T).submatrix e.symm e.symm) := by
        rw [Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ ↦ (pauliOTOC_eq_hsProjLeft _).symm

/-- **Exact matchgate Haar OTOC (Eq. (17) generalization)**: for any `n ≥ 1` and any subset `S`
of the `2n` Majorana indices, the Haar-averaged Pauli OTOC of `c_S` on the last qubit equals
`C(2n - 2, |S|) / C(2n, |S|)`. -/
theorem matchgate_majorana_otoc {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin (2 * n))) :
    let e := splitQubitsEquiv (n - 1) n (by omega)
    ∫ W : matchgateGroup n,
        pauliOTOC ((adMatrix (W : Matrix _ _ ℂ) (majoranaProd n S)).submatrix e.symm e.symm)
        ∂(TauCeti.haarProb (matchgateGroup n)) =
      (Nat.choose (2 * n - 2) S.card : ℝ) / (Nat.choose (2 * n) S.card : ℝ) := by
  intro e
  let r := S.card
  let E := Finset.powersetCard r (Finset.univ : Finset (Fin (2 * n)))
  let f : Finset (Fin (2 * n)) → ℝ := fun T ↦
    ∫ W : matchgateGroup n,
      pauliOTOC ((adMatrix (W : Matrix _ _ ℂ) (majoranaProd n T)).submatrix e.symm e.symm)
      ∂(TauCeti.haarProb (matchgateGroup n))
  have hswap : ∀ (T : Finset (Fin (2 * n))) (a b : Fin (2 * n)),
      a ∈ T → b ∉ T → f ((T.erase a) ∪ {b}) = f T := by
    intro T a b ha hb
    have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
    let g : matchgateGroup n :=
      ⟨⟨matchgateGivens n a b (Real.pi / 2), matchgateGivens_mem_unitaryGroup hab _⟩,
        matchgateGivens_mem_matchgateGroup hab _⟩
    have hAd_g : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
        adMatrix (g : Matrix _ _ ℂ) (majoranaProd n T) =
          s • majoranaProd n ((T.erase a) ∪ {b}) := by
      let l := T.sort (· ≤ ·)
      let k := T.card
      have hk : l.length = k := T.length_sort _
      let idx : Fin k → Fin (2 * n) := fun i ↦ l.get ⟨i.1, by rw [hk]; exact i.2⟩
      have hidx_inj : Function.Injective idx := fun i j hij ↦
        Fin.ext (Fin.mk.inj ((List.Nodup.get_inj_iff (T.sort_nodup _)).mp hij))
      let idx' : Fin k → Fin (2 * n) := fun i ↦ if idx i = a then b else idx i
      have hidx'_inj : Function.Injective idx' := by
        intro i j hij
        dsimp only [idx'] at hij
        split_ifs at hij with h1 h2 h2
        · exact hidx_inj (h1.trans h2.symm)
        · exact (hb (hij ▸ (Finset.mem_sort _).mp (List.get_mem l _))).elim
        · exact (hb (hij.symm ▸ (Finset.mem_sort _).mp (List.get_mem l _))).elim
        · exact hidx_inj hij
      have himg' : Finset.image idx' Finset.univ = (T.erase a) ∪ {b} := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_erase,
          Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩
          dsimp only [idx']
          split_ifs with h1
          · exact Or.inr rfl
          · exact Or.inl ⟨h1, (Finset.mem_sort _).mp (List.get_mem l _)⟩
        · rintro (⟨hxa, hxT⟩ | rfl)
          · obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((Finset.mem_sort (· ≤ ·)).mpr hxT)
            refine ⟨⟨j.1, hk ▸ j.2⟩, ?_⟩
            dsimp only [idx', idx]
            have hget : l[j.1]'(j.2) = x := by simpa only [List.get_eq_getElem] using hj
            simp only [List.get_eq_getElem, hget, hxa, ↓reduceIte]
          · obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((Finset.mem_sort (· ≤ ·)).mpr ha)
            refine ⟨⟨j.1, hk ▸ j.2⟩, ?_⟩
            dsimp only [idx', idx]
            have hget : l[j.1]'(j.2) = a := by simpa only [List.get_eq_getElem] using hj
            simp only [List.get_eq_getElem, hget, ↓reduceIte]
      have hprodT : majoranaProd n T = (List.ofFn fun i : Fin k ↦ majorana n (idx i)).prod := by
        rw [majoranaProd_eq]
        congr 1
        apply List.ext_getElem
        · simp [l, hk]
        · intro t ht₁ ht₂; simp [idx, l]
      have hAd_prod : adMatrix (g : Matrix _ _ ℂ) (majoranaProd n T) =
          (List.ofFn fun i : Fin k ↦ adMatrix (g : Matrix _ _ ℂ) (majorana n (idx i))).prod := by
        have hgg : (g : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
            (g : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := (mem_unitaryGroup_iff').mp g.1.prop
        have hgg' : (g : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
            (g : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ = 1 := (mem_unitaryGroup_iff).mp g.1.prop
        have hlist : ∀ (xs : List (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)),
            adMatrix (g : Matrix _ _ ℂ) xs.prod = (xs.map (adMatrix (g : Matrix _ _ ℂ))).prod := by
          intro xs
          induction xs with
          | nil => rw [List.prod_nil, adMatrix_apply, Matrix.mul_one, hgg']; rfl
          | cons x xs ih =>
            rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]
            simp only [adMatrix_apply, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (g : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ
              (g : Matrix (Fin n → Bool) (Fin n → Bool) ℂ), hgg, Matrix.one_mul]
        rw [hprodT, hlist, List.map_ofFn]; rfl
      have hterm : ∀ i : Fin k, adMatrix (g : Matrix _ _ ℂ) (majorana n (idx i)) =
          (if idx i = a then (-1 : ℂ) else 1) • majorana n (idx' i) := by
        intro i
        have hgi : (g : Matrix _ _ ℂ) = matchgateGivens n a b (Real.pi / 2) := rfl
        rw [hgi, adMatrix_matchgateGivens_majorana hab (Real.pi / 2) (idx i),
          Real.cos_pi_div_two, Real.sin_pi_div_two]
        have hnb : idx i ≠ b := fun h ↦ hb (h ▸ (Finset.mem_sort _).mp (List.get_mem l _))
        by_cases hia : idx i = a
        · simp [idx', hia]
        · simp [idx', hia, hnb]
      have hsmul : ∀ (m : ℕ) (c : Fin m → ℂ) (M : Fin m → Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
          (List.ofFn fun i : Fin m ↦ c i • M i).prod =
            (∏ i : Fin m, c i) • (List.ofFn M).prod := by
        intro m c M
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [List.ofFn_succ, List.prod_cons, ihm (fun i ↦ c i.succ) (fun i ↦ M i.succ),
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, Fin.prod_univ_succ, List.ofFn_succ,
            List.prod_cons]
      have hprod_eq : (List.ofFn fun i : Fin k ↦
          adMatrix (g : Matrix _ _ ℂ) (majorana n (idx i))).prod =
          (∏ i : Fin k, (if idx i = a then (-1 : ℂ) else 1)) •
            (List.ofFn fun i : Fin k ↦ majorana n (idx' i)).prod := by
        simp_rw [hterm]
        exact hsmul k _ _
      obtain ⟨s, hs, hs_eq⟩ := majoranaListProd_injective_eq_pm_majoranaProd hidx'_inj
      rw [himg'] at hs_eq
      have hprod_pm : (∏ i : Fin k, (if idx i = a then (-1 : ℂ) else 1)) = 1 ∨
          (∏ i : Fin k, (if idx i = a then (-1 : ℂ) else 1)) = -1 := by
        have hgen : ∀ (s : Finset (Fin k)),
            (∏ i ∈ s, (if idx i = a then (-1 : ℂ) else 1)) = 1 ∨
              (∏ i ∈ s, (if idx i = a then (-1 : ℂ) else 1)) = -1 := by
          intro s
          induction s using Finset.induction with
          | empty => left; simp
          | insert x xs hxs ih =>
            rw [Finset.prod_insert hxs]
            by_cases hx : idx x = a <;> rcases ih with h | h <;> simp [hx, h]
        exact hgen Finset.univ
      refine ⟨(∏ i : Fin k, (if idx i = a then (-1 : ℂ) else 1)) * s, ?_, ?_⟩
      · rcases hprod_pm with h1 | h1 <;> rcases hs with h2 | h2 <;> simp [h1, h2]
      · rw [hAd_prod, hprod_eq, hs_eq, smul_smul]
    obtain ⟨s, hs, hAd_g⟩ := hAd_g
    have hss : star s * s = 1 := by rcases hs with rfl | rfl <;> simp
    dsimp only [f]
    symm
    rw [← MeasureTheory.integral_mul_right_eq_self (μ := TauCeti.haarProb (matchgateGroup n)) _ g]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
    dsimp only
    have hmul_coe : ((W * g : matchgateGroup n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
          (g : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := rfl
    have hsub_smul : (s • adMatrix (W : Matrix _ _ ℂ)
        (majoranaProd n ((T.erase a) ∪ {b}))).submatrix e.symm e.symm =
        s • (adMatrix (W : Matrix _ _ ℂ)
          (majoranaProd n ((T.erase a) ∪ {b}))).submatrix e.symm e.symm := rfl
    rw [hmul_coe, adMatrix_mul, hAd_g, map_smul, hsub_smul, pauliOTOC_eq_hsProjLeft,
      pauliOTOC_eq_hsProjLeft, conjTranspose_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hss, one_smul]
  have hconst : ∀ T ∈ E, f T = f S := by
    have hstep : ∀ d : ℕ, ∀ T ∈ E, (T \ S).card = d → f T = f S := by
      intro d
      induction d with
      | zero =>
        intro T hT h0
        have hsub : T ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
        have hcard : T.card = S.card := (Finset.mem_powersetCard.mp hT).2
        rw [Finset.eq_of_subset_of_card_le hsub hcard.ge]
      | succ d ih =>
        intro T hT hd
        have hTcard : T.card = S.card := (Finset.mem_powersetCard.mp hT).2
        have hTS_ne : (T \ S).Nonempty := Finset.card_pos.mp (by omega)
        have hST_ne : (S \ T).Nonempty := by
          have h1 := Finset.card_sdiff_add_card_inter T S
          have h2 := Finset.card_sdiff_add_card_inter S T
          rw [Finset.inter_comm] at h2
          exact Finset.card_pos.mp (by omega)
        obtain ⟨a, ha⟩ := hTS_ne
        obtain ⟨b, hb⟩ := hST_ne
        have haT : a ∈ T := (Finset.mem_sdiff.mp ha).1
        have hbS : b ∈ S := (Finset.mem_sdiff.mp hb).1
        have hbT : b ∉ T := (Finset.mem_sdiff.mp hb).2
        let T' := (T.erase a) ∪ {b}
        have hT'_E : T' ∈ E := by
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          have hb_not : b ∉ T.erase a := fun h ↦ hbT (Finset.mem_of_mem_erase h)
          dsimp only [T']
          rw [Finset.union_singleton, Finset.card_insert_of_notMem hb_not,
            Finset.card_erase_of_mem haT]
          have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨a, haT⟩
          omega
        have hT'_diff : T' \ S = (T \ S).erase a := by
          ext x
          simp only [T', Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase,
            Finset.mem_singleton]
          constructor
          · rintro ⟨(⟨hxa, hxT⟩ | rfl), hxS⟩
            · exact ⟨hxa, hxT, hxS⟩
            · exact (hxS hbS).elim
          · rintro ⟨hxa, hxT, hxS⟩
            exact ⟨Or.inl ⟨hxa, hxT⟩, hxS⟩
        have hT'_card : (T' \ S).card = d := by
          rw [hT'_diff, Finset.card_erase_of_mem ha, hd]
          omega
        rw [← hswap T a b haT hbT]
        exact ih T' hT'_E hT'_card
    intro T hT
    exact hstep (T \ S).card T hT rfl
  have hint_T : ∀ T : Finset (Fin (2 * n)),
      Integrable (fun W : matchgateGroup n ↦
        pauliOTOC ((adMatrix (W : Matrix _ _ ℂ) (majoranaProd n T)).submatrix e.symm e.symm))
        (TauCeti.haarProb (matchgateGroup n)) := by
    intro T
    have hcont : Continuous fun W : matchgateGroup n ↦
        pauliOTOC ((adMatrix (W : Matrix _ _ ℂ) (majoranaProd n T)).submatrix e.symm e.symm) := by
      simp only [pauliOTOC_eq_hsProjLeft]
      have hval_cont : Continuous fun W : matchgateGroup n ↦
          ((W : unitaryGroup (Fin n → Bool) ℂ) :
            Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
        continuous_subtype_val.comp continuous_subtype_val
      have hW_cont : ∀ i j, Continuous fun W : matchgateGroup n ↦
          ((adMatrix (W : Matrix _ _ ℂ) (majoranaProd n T)).submatrix e.symm e.symm) i j := by
        intro i j
        simp only [submatrix_apply, adMatrix_apply, Matrix.mul_apply, conjTranspose_apply]
        refine continuous_finsetSum _ fun x _ ↦ ?_
        refine (continuous_finsetSum _ fun y _ ↦ ?_).mul ?_
        · exact (((continuous_apply y).comp
            ((continuous_apply (e.symm i) : Continuous fun M : Matrix _ _ ℂ ↦ M (e.symm i)).comp
              hval_cont))).mul continuous_const
        · exact continuous_star.comp ((continuous_apply x).comp
            ((continuous_apply (e.symm j) : Continuous fun M : Matrix _ _ ℂ ↦ M (e.symm j)).comp
              hval_cont))
      refine continuous_const.mul ?_
      simp only [trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
      refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        Complex.continuous_re.comp ((continuous_star.comp (hW_cont j i)).mul ?_)
      have hhs : ∀ W : matchgateGroup n,
          hsProjLeft (Fin (n - 1) → Bool) (Fin (n - (n - 1)) → Bool)
            ((adMatrix (W : Matrix _ _ ℂ) (majoranaProd n T)).submatrix e.symm e.symm) j i =
          ((Fintype.card (Fin (n - (n - 1)) → Bool) : ℂ)⁻¹) *
            ((∑ k : Fin (n - (n - 1)) → Bool,
              ((adMatrix (W : Matrix _ _ ℂ) (majoranaProd n T)).submatrix e.symm e.symm)
                (j.1, k) (i.1, k)) *
              (1 : Matrix (Fin (n - (n - 1)) → Bool) (Fin (n - (n - 1)) → Bool) ℂ) j.2 i.2) :=
        fun W ↦ by
          rw [hsProjLeft_apply, Matrix.smul_apply, kroneckerMap_apply, partialTraceRight_apply,
            smul_eq_mul]
      simp_rw [hhs]
      exact continuous_const.mul ((continuous_finsetSum _ fun k _ ↦
        hW_cont (j.1, k) (i.1, k)).mul continuous_const)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum_f : ∑ T ∈ E, f T = (Nat.choose (2 * n - 2) r : ℝ) := by
    calc
      ∑ T ∈ E, f T
        = ∫ W : matchgateGroup n,
            ∑ T ∈ E,
              pauliOTOC ((adMatrix (W : Matrix _ _ ℂ) (majoranaProd n T)).submatrix e.symm e.symm)
            ∂(TauCeti.haarProb (matchgateGroup n)) :=
          (integral_finsetSum E fun T _ ↦ hint_T T).symm
      _ = ∫ _W : matchgateGroup n,
            ∑ T ∈ E, pauliOTOC ((majoranaProd n T).submatrix e.symm e.symm)
            ∂(TauCeti.haarProb (matchgateGroup n)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
          exact sum_majoranaProd_otoc_invariant hn r W
      _ = ∑ T ∈ E, pauliOTOC ((majoranaProd n T).submatrix e.symm e.symm) := by simp
      _ = ∑ T ∈ E, if (⟨2 * n - 2, by omega⟩ : Fin (2 * n)) ∉ T ∧
            (⟨2 * n - 1, by omega⟩ : Fin (2 * n)) ∉ T then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun T _ ↦ majoranaProd_pauliOTOC_lastQubit hn T
      _ = ((E.filter fun T ↦ (⟨2 * n - 2, by omega⟩ : Fin (2 * n)) ∉ T ∧
            (⟨2 * n - 1, by omega⟩ : Fin (2 * n)) ∉ T).card : ℝ) := by
          simp [Finset.sum_boole]
      _ = (Nat.choose (2 * n - 2) r : ℝ) := by
          congr 1
          let U0 : Finset (Fin (2 * n)) :=
            Finset.univ.filter fun a : Fin (2 * n) ↦ a.1 < 2 * n - 2
          have hfilt : E.filter (fun T ↦ (⟨2 * n - 2, by omega⟩ : Fin (2 * n)) ∉ T ∧
              (⟨2 * n - 1, by omega⟩ : Fin (2 * n)) ∉ T) = Finset.powersetCard r U0 := by
            ext T
            simp only [E, U0, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
              true_and]
            constructor
            · rintro ⟨hcard, h0, h1⟩
              refine ⟨fun x hx ↦ ?_, hcard⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_contra hge
              have hx_lt : x.1 < 2 * n := x.2
              have hor : x.1 = 2 * n - 2 ∨ x.1 = 2 * n - 1 := by omega
              rcases hor with heq | heq
              · have hx0 : x = ⟨2 * n - 2, by omega⟩ := Fin.ext heq
                exact h0 (hx0 ▸ hx)
              · have hx1 : x = ⟨2 * n - 1, by omega⟩ := Fin.ext heq
                exact h1 (hx1 ▸ hx)
            · rintro ⟨hsub, hcard⟩
              refine ⟨hcard, ?_, ?_⟩
              · intro hm
                have h := (Finset.mem_filter.mp (hsub hm)).2; dsimp at h; omega
              · intro hm
                have h := (Finset.mem_filter.mp (hsub hm)).2; dsimp at h; omega
          have hU0_card : U0.card = 2 * n - 2 := by
            let g : Fin (2 * n - 2) → Fin (2 * n) := fun i ↦ ⟨i.1, by omega⟩
            have himg : Finset.image g Finset.univ = U0 := by
              ext a
              simp only [U0, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
              exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.2, fun ha ↦ ⟨⟨a.1, ha⟩, rfl⟩⟩
            rw [← himg, Finset.card_image_of_injective _ (fun i j h ↦ Fin.ext (Fin.mk.inj h)),
              Finset.card_univ, Fintype.card_fin]
          rw [hfilt, Finset.card_powersetCard, hU0_card]
  have hE_card : E.card = Nat.choose (2 * n) r := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hE_pos : (0 : ℝ) < (Nat.choose (2 * n) r : ℝ) := by
    exact_mod_cast Nat.choose_pos (by
      have := Finset.card_le_univ S
      simpa [r, Fintype.card_fin] using this)
  have hsum_const : ∑ T ∈ E, f T = (Nat.choose (2 * n) r : ℝ) * f S := by
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hE_card]
  rw [hsum_const] at hsum_f
  exact (eq_div_iff hE_pos.ne').mpr (by linarith)

/-! ### Perturbation `X_{j₀}` as a Majorana monomial and Corollary 1 (`cor:matchgate`) -/

private theorem pauliX_single_eq_smul_majoranaProd {n : ℕ} (j₀ : Fin n) :
    let S : Finset (Fin (2 * n)) := Finset.univ.filter fun a : Fin (2 * n) ↦ a.1 ≤ 2 * j₀.1
    S.card = 2 * j₀.1 + 1 ∧
      pauliXPow (fun k : Fin n ↦ decide (k = j₀)) = ((-Complex.I) ^ j₀.1) • majoranaProd n S := by
  intro S
  have hScard : S.card = 2 * j₀.1 + 1 := by
    let g : Fin (2 * j₀.1 + 1) → Fin (2 * n) := fun i ↦ ⟨i.1, by omega⟩
    have himg : Finset.image g Finset.univ = S := by
      ext a
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨i, hi⟩ ↦ by rw [← hi]; dsimp [g]; omega, fun ha ↦ ⟨⟨a.1, by omega⟩, rfl⟩⟩
    rw [← himg, Finset.card_image_of_injective _ (fun i j h ↦ Fin.ext (Fin.mk.inj h)),
      Finset.card_univ, Fintype.card_fin]
  refine ⟨hScard, ?_⟩
  have hsort : S.sort (· ≤ ·) =
      List.ofFn (fun i : Fin (2 * j₀.1 + 1) ↦ (⟨i.1, by omega⟩ : Fin (2 * n))) := by
    refine List.Perm.eq_of_pairwise' (S.pairwise_sort (· ≤ ·)) ?_ ?_
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [List.getElem_ofFn]
      exact Nat.le_of_lt hab
    · have hnd1 := S.sort_nodup (· ≤ ·)
      have hnd2 : (List.ofFn (fun i : Fin (2 * j₀.1 + 1) ↦
          (⟨i.1, by omega⟩ : Fin (2 * n)))).Nodup := by
        rw [List.nodup_ofFn]
        intro a b h
        exact Fin.ext (Fin.mk.inj h)
      rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
      intro x
      simp only [Finset.mem_sort, S, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_ofFn]
      exact ⟨fun hx ↦ ⟨⟨x.1, by omega⟩, rfl⟩,
        fun ⟨i, hi⟩ ↦ by rw [← hi]; exact Nat.lt_succ_iff.mp i.2⟩
  have hpair : ∀ (k : ℕ) (hk : k < n),
      majorana n ⟨2 * k, by omega⟩ * majorana n ⟨2 * k + 1, by omega⟩ =
        Complex.I • pauliZPow (fun m : Fin n ↦ decide (m.1 = k)) := by
    intro k hk
    have hm0 : (2 * k) % 2 = 0 := by omega
    have hm1 : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [majorana_eq, majorana_eq]
    simp only [hm0, hm1, ↓reduceIte, one_smul, Matrix.mul_smul, pauliString_mul_pauliString,
      smul_smul]
    have hdot : jwX n ⟨2 * k + 1, by omega⟩ ⬝ᵥ jwZ n ⟨2 * k, by omega⟩ = false := by
      rw [jwX_dotProduct, jwZ_apply]
      simp [hm0, show (2 * k + 1) / 2 = k by omega, show (2 * k) / 2 = k by omega]
    have hXsum : jwX n ⟨2 * k, by omega⟩ + jwX n ⟨2 * k + 1, by omega⟩ = 0 := by
      ext m
      have hm_eq : jwX n ⟨2 * k, by omega⟩ m = jwX n ⟨2 * k + 1, by omega⟩ m := by
        simp [jwX_apply, show (2 * k + 1) / 2 = k by omega, show (2 * k) / 2 = k by omega]
      rw [Pi.add_apply, hm_eq]
      cases jwX n ⟨2 * k + 1, by omega⟩ m <;> rfl
    have hZsum : jwZ n ⟨2 * k, by omega⟩ + jwZ n ⟨2 * k + 1, by omega⟩ =
        fun m : Fin n ↦ decide (m.1 = k) := by
      ext m
      simp only [Pi.add_apply, jwZ_apply, hm0, hm1, ↓reduceIte,
        show (2 * k + 1) / 2 = k by omega, show (2 * k) / 2 = k by omega]
      change (decide (m.1 < k) ^^ decide (m.1 ≤ k)) = decide (m.1 = k)
      by_cases h1 : m.1 < k
      · have h2 : m.1 ≤ k := h1.le
        have h3 : m.1 ≠ k := h1.ne
        simp [h1, h2, h3]
      · by_cases h2 : m.1 = k
        · subst h2; simp
        · have h3 : ¬ (m.1 ≤ k) := by omega
          simp [h1, h2, h3]
    rw [hdot, signVal_false, Complex.ofReal_one, mul_one, hXsum, hZsum, pauliString,
      pauliXPow_zero, Matrix.one_mul]
  have hprefix : ∀ (m : ℕ) (hm : m ≤ n),
      (List.ofFn (fun i : Fin (2 * m) ↦ majorana n ⟨i.1, by omega⟩)).prod =
        (Complex.I ^ m) • pauliZPow (fun k : Fin n ↦ decide (k.1 < m)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.mul_zero, List.ofFn_zero, List.prod_nil, pow_zero, one_smul, Nat.not_lt_zero,
        decide_false]
      exact pauliZPow_zero.symm
    | succ m ih =>
      intro hm
      have hsplit : List.ofFn (fun i : Fin (2 * (m + 1)) ↦ majorana n ⟨i.1, by omega⟩) =
          List.ofFn (fun i : Fin (2 * m) ↦ majorana n ⟨i.1, by omega⟩) ++
          [majorana n ⟨2 * m, by omega⟩, majorana n ⟨2 * m + 1, by omega⟩] := by
        apply List.ext_getElem
        · simp [Nat.mul_add]
        · intro t ht₁ ht₂
          have ht_lt : t < 2 * (m + 1) := by simpa only [List.length_ofFn] using ht₁
          simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
          split_ifs with h1
          · rfl
          · have hcases : t - 2 * m = 0 ∨ t - 2 * m = 1 := by omega
            rcases hcases with h0 | h0'
            · simp only [h0, List.getElem_cons_zero]
              congr 1; ext; dsimp; omega
            · simp only [h0', List.getElem_cons_succ, List.getElem_cons_zero]
              congr 1; ext; dsimp; omega
      rw [hsplit, List.prod_append, List.prod_cons, List.prod_singleton, ih (by omega),
        hpair m (by omega), Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliZPow_mul, pow_succ]
      congr 2
      ext k
      simp only [Pi.add_apply]
      change (decide (k.1 < m) ^^ decide (k.1 = m)) = decide (k.1 < m + 1)
      by_cases h1 : k.1 < m
      · have h2 : k.1 ≠ m := h1.ne
        have h3 : k.1 < m + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : k.1 = m
        · subst h2; simp
        · have h3 : ¬ (k.1 < m + 1) := by omega
          simp [h1, h2, h3]
  have hmajS : majoranaProd n S = (Complex.I ^ j₀.1) •
      pauliXPow (fun k : Fin n ↦ decide (k = j₀)) := by
    rw [majoranaProd_eq, hsort, List.map_ofFn]
    have hsplit : List.ofFn (fun i : Fin (2 * j₀.1 + 1) ↦ majorana n ⟨i.1, by omega⟩) =
        List.ofFn (fun i : Fin (2 * j₀.1) ↦ majorana n ⟨i.1, by omega⟩) ++
        [majorana n ⟨2 * j₀.1, by omega⟩] := by
      apply List.ext_getElem
      · simp
      · intro t ht₁ ht₂
        have ht_lt : t < 2 * j₀.1 + 1 := by simpa only [List.length_ofFn] using ht₁
        simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, List.getElem_singleton]
        split_ifs with h1
        · rfl
        · congr 1; ext; dsimp; omega
    have hcomp : ((fun i : Fin (2 * j₀.1 + 1) ↦ majorana n ⟨i.1, by omega⟩) :
        Fin (2 * j₀.1 + 1) → Matrix _ _ ℂ) =
        majorana n ∘ fun i : Fin (2 * j₀.1 + 1) ↦ ⟨i.1, by omega⟩ := rfl
    rw [← hcomp, hsplit, List.prod_append, List.prod_singleton, hprefix j₀.1 (by omega)]
    have hm0 : (2 * j₀.1) % 2 = 0 := by omega
    have hmaj_last : majorana n ⟨2 * j₀.1, by omega⟩ =
        pauliXPow (fun k : Fin n ↦ decide (k = j₀)) *
          pauliZPow (fun k : Fin n ↦ decide (k.1 < j₀.1)) := by
      rw [majorana_eq]
      simp only [hm0, ↓reduceIte, one_smul, pauliString]
      congr 1
      · congr 1; ext k; simp [jwX_apply, show (2 * j₀.1) / 2 = j₀.1 by omega, Fin.ext_iff]
      · congr 1; ext k; simp [jwZ_apply, hm0, show (2 * j₀.1) / 2 = j₀.1 by omega]
    rw [hmaj_last, Matrix.smul_mul, ← Matrix.mul_assoc, pauliZPow_mul_pauliXPow]
    have hdot : (fun k : Fin n ↦ decide (k = j₀)) ⬝ᵥ (fun k : Fin n ↦ decide (k.1 < j₀.1)) =
        false := by
      simp only [dotProduct]
      rw [Finset.sum_eq_single j₀
        (fun k _ hk ↦ by simp only [hk, decide_false]; cases decide (k.1 < j₀.1) <;> rfl)
        (fun h ↦ (h (Finset.mem_univ j₀)).elim)]
      simp only [decide_true, lt_self_iff_false, decide_false]
      rfl
    rw [hdot, signVal_false, Complex.ofReal_one, one_smul, Matrix.mul_assoc, pauliZPow_mul_self,
      Matrix.mul_one]
  rw [hmajS, smul_smul, ← mul_pow]
  simp

/-- **Corollary 1 (`cor:matchgate`)**: Let `μE` be any probability ensemble of `n`-qubit unitaries
supported on depth-`L` nearest-neighbour 1D circuits. For even `n ≥ 2` and `L ≤ n / 2 - 1`
(equivalently `2 * (L + 1) ≤ n`),
`‖Φ_{μE}^(2) - Φ_{μ_{MG_n}}^(2)‖_◇ ≥ 1 - (n + 1) / (2 * (2n - 1))`. -/
theorem matchgate_shallow_design_lower_bound {n L : ℕ} (heven : Even n) (hn : 2 ≤ n)
    (hL : 2 * (L + 1) ≤ n)
    (μE : Measure (unitaryGroup (Fin n → Bool) ℂ)) [IsProbabilityMeasure μE]
    (hdepth : ∀ U ∈ μE.support, IsDepthLCircuit n L U) :
    1 - ((n + 1 : ℝ) / (2 * (2 * (n : ℝ) - 1))) ≤
      diamondNorm (momentChannel μE 2 - momentChannel (haarMeasureOn (matchgateGroup n)) 2) := by
  let e := splitQubitsEquiv (n - 1) n (by omega)
  let j₀ : Fin n := ⟨n / 2 - 1, by omega⟩
  let V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := pauliXPow (fun k ↦ decide (k = j₀))
  have hV_unit : V ∈ unitaryGroup (Fin n → Bool) ℂ := pauliXPow_mem_unitaryGroup _
  have hV_supp : SupportedOn {j₀} V := by
    have hfun : (fun k : Fin n ↦ decide (k = j₀)) = Pi.single j₀ true := by
      ext k; by_cases hk : k = j₀
      · subst hk; simp
      · simp [hk]; rfl
    have hzero : (0 : Fin n → Bool) = Pi.single j₀ false := by
      ext k; by_cases hk : k = j₀
      · subst hk; simp; rfl
      · simp [hk]
    have h1 : V = pauliString (Pi.single j₀ true) (Pi.single j₀ false) := by
      rw [← hfun, ← hzero]
      simp [V, pauliString, pauliZPow_zero]
    rw [h1]
    exact supportedOn_pauliString_single j₀ true false
  have hsupp : ∀ U ∈ μE.support, ∃ U_L ∈ unitaryGroup (Fin (n - 1) → Bool) ℂ,
      (adMatrix (U : Matrix _ _ ℂ) V).submatrix e.symm e.symm =
        U_L ⊗ₖ (1 : Matrix (Fin (n - (n - 1)) → Bool) (Fin (n - (n - 1)) → Bool) ℂ) := by
    intro U hU
    have hcone : j₀.1 + L < n - 1 := by
      obtain ⟨m, rfl⟩ := heven
      dsimp [j₀]; omega
    obtain ⟨U_L, hUL_eq⟩ :=
      exists_kronecker_one_adMatrix_depthLCircuit (by omega) hcone (hdepth U hU) hV_supp
    have hAd_unit : (adMatrix (U : Matrix _ _ ℂ) V).submatrix e.symm e.symm ∈
        unitaryGroup ((Fin (n - 1) → Bool) × (Fin (n - (n - 1)) → Bool)) ℂ := by
      have hAd : adMatrix (U : Matrix _ _ ℂ) V ∈ unitaryGroup (Fin n → Bool) ℂ :=
        adMatrix_mem_unitaryGroup U.prop hV_unit
      have hU' := (unitaryGroupCongr e.symm ⟨_, hAd⟩).prop
      rwa [unitaryGroupCongr_apply] at hU'
    rw [hUL_eq] at hAd_unit
    exact ⟨U_L, mem_unitaryGroup_of_kronecker_one_mem hAd_unit, hUL_eq⟩
  have hbound := diamondNorm_momentChannel_two_ge_one_sub_otoc_of_equiv e (matchgateGroup n)
    (isMaximallyEntangled_matchgateInvariantState n) (matchgateInvariantState_invariant n)
    hV_unit μE hsupp
  let S : Finset (Fin (2 * n)) := Finset.univ.filter fun a : Fin (2 * n) ↦ a.1 ≤ 2 * j₀.1
  obtain ⟨hScard, hV_maj⟩ := pauliX_single_eq_smul_majoranaProd j₀
  have hSr : S.card = n - 1 := by
    change S.card = 2 * j₀.1 + 1 at hScard
    obtain ⟨m, rfl⟩ := heven
    dsimp [j₀] at hScard
    omega
  have hotoc_eq : ∫ W : matchgateGroup n,
      pauliOTOC ((adMatrix (W : Matrix _ _ ℂ) V).submatrix e.symm e.symm)
      ∂(TauCeti.haarProb (matchgateGroup n)) =
      (Nat.choose (2 * n - 2) (n - 1) : ℝ) / (Nat.choose (2 * n) (n - 1) : ℝ) := by
    have hpt : ∀ W : matchgateGroup n,
        pauliOTOC ((adMatrix (W : Matrix _ _ ℂ) V).submatrix e.symm e.symm) =
          pauliOTOC ((adMatrix (W : Matrix _ _ ℂ) (majoranaProd n S)).submatrix e.symm e.symm) := by
      intro W
      have hI : star ((-Complex.I) ^ j₀.1) * (-Complex.I) ^ j₀.1 = 1 := by
        rw [star_pow, star_neg, Complex.star_def, Complex.conj_I, neg_neg, ← mul_pow]
        simp
      have hV_eq : V = ((-Complex.I) ^ j₀.1) • majoranaProd n S := hV_maj
      have hsub_smul : (((-Complex.I) ^ j₀.1) •
          adMatrix (W : Matrix _ _ ℂ) (majoranaProd n S)).submatrix e.symm e.symm =
          ((-Complex.I) ^ j₀.1) •
            (adMatrix (W : Matrix _ _ ℂ) (majoranaProd n S)).submatrix e.symm e.symm := rfl
      rw [hV_eq, map_smul, hsub_smul, pauliOTOC_eq_hsProjLeft, pauliOTOC_eq_hsProjLeft,
        conjTranspose_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hI, one_smul]
    simp_rw [hpt]
    rw [matchgate_majorana_otoc (by omega) S, hSr]
  have hbinom : (Nat.choose (2 * n - 2) (n - 1) : ℝ) / (Nat.choose (2 * n) (n - 1) : ℝ) =
      ((n + 1 : ℝ) / (2 * (2 * (n : ℝ) - 1))) := by
    have hnat : Nat.choose (2 * n - 2) (n - 1) * (2 * n * (2 * n - 1)) =
        Nat.choose (2 * n) (n - 1) * ((n + 1) * n) := by
      have hf1 := Nat.choose_mul_factorial_mul_factorial (show n - 1 ≤ 2 * n - 2 by omega)
      have hf2 := Nat.choose_mul_factorial_mul_factorial (show n - 1 ≤ 2 * n by omega)
      have hs1 : 2 * n - 2 - (n - 1) = n - 1 := by omega
      have hs2 : 2 * n - (n - 1) = n + 1 := by omega
      rw [hs1] at hf1
      rw [hs2] at hf2
      have hfac2n : (2 * n).factorial = 2 * n * (2 * n - 1) * (2 * n - 2).factorial := by
        calc
          (2 * n).factorial = ((2 * n - 1) + 1).factorial := by congr 1; omega
          _ = (2 * n) * (2 * n - 1).factorial := by rw [Nat.factorial_succ]; congr 1; omega
          _ = (2 * n) * (((2 * n - 2) + 1).factorial) := by congr 2; omega
          _ = (2 * n) * ((2 * n - 1) * (2 * n - 2).factorial) := by
              rw [Nat.factorial_succ]; congr 2; omega
          _ = 2 * n * (2 * n - 1) * (2 * n - 2).factorial := by ring
      have hfacn : (n + 1).factorial = (n + 1) * n * (n - 1).factorial := by
        calc
          (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
          _ = (n + 1) * ((n - 1) + 1).factorial := by congr 2; omega
          _ = (n + 1) * (n * (n - 1).factorial) := by rw [Nat.factorial_succ]; congr 2; omega
          _ = (n + 1) * n * (n - 1).factorial := by ring
      have hprod : Nat.choose (2 * n - 2) (n - 1) * (2 * n * (2 * n - 1)) *
          ((n - 1).factorial * (n - 1).factorial) =
          Nat.choose (2 * n) (n - 1) * ((n + 1) * n) *
            ((n - 1).factorial * (n - 1).factorial) := by
        calc
          Nat.choose (2 * n - 2) (n - 1) * (2 * n * (2 * n - 1)) *
              ((n - 1).factorial * (n - 1).factorial)
            = (2 * n * (2 * n - 1)) *
                (Nat.choose (2 * n - 2) (n - 1) * (n - 1).factorial * (n - 1).factorial) := by ring
          _ = (2 * n * (2 * n - 1)) * (2 * n - 2).factorial := by rw [hf1]
          _ = (2 * n).factorial := hfac2n.symm
          _ = Nat.choose (2 * n) (n - 1) * (n - 1).factorial * (n + 1).factorial := hf2.symm
          _ = Nat.choose (2 * n) (n - 1) * (n - 1).factorial *
                ((n + 1) * n * (n - 1).factorial) := by rw [hfacn]
          _ = _ := by ring
      exact Nat.eq_of_mul_eq_mul_right
        (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hprod
    have hreal : (Nat.choose (2 * n - 2) (n - 1) : ℝ) * (2 * (n : ℝ) * (2 * (n : ℝ) - 1)) =
        (Nat.choose (2 * n) (n - 1) : ℝ) * (((n : ℝ) + 1) * (n : ℝ)) := by
      have hc : ((Nat.choose (2 * n - 2) (n - 1) * (2 * n * (2 * n - 1)) : ℕ) : ℝ) =
          ((Nat.choose (2 * n) (n - 1) * ((n + 1) * n) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub (show 1 ≤ 2 * n by omega)] at hc
      exact hc
    have hch_ne : (Nat.choose (2 * n) (n - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have h2n_ne : (2 * (n : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [div_eq_div_iff hch_ne (mul_ne_zero two_ne_zero h2n_ne)]
    apply mul_right_cancel₀ hn_ne
    linarith
  rw [hotoc_eq, hbinom] at hbound
  exact hbound

/-- **Odd-`n` companion to Corollary 1 (`main.tex:946–947`)**: for odd `n ≥ 3` and
`2 * L + 1 ≤ n` (equivalently `L ≤ (n - 1) / 2`), taking the perturbation `V = X_{(n-1)/2}`
(1-indexed) yields `‖Φ_{μE}^(2) - Φ_{μ_{MG_n}}^(2)‖_◇ ≥ 1 - C(2n - 2, n - 2) / C(2n, n - 2)`. -/
theorem matchgate_shallow_design_lower_bound_odd {n L : ℕ} (hodd : Odd n) (hn : 3 ≤ n)
    (hL : 2 * L + 1 ≤ n)
    (μE : Measure (unitaryGroup (Fin n → Bool) ℂ)) [IsProbabilityMeasure μE]
    (hdepth : ∀ U ∈ μE.support, IsDepthLCircuit n L U) :
    1 - (Nat.choose (2 * n - 2) (n - 2) : ℝ) / (Nat.choose (2 * n) (n - 2) : ℝ) ≤
      diamondNorm (momentChannel μE 2 - momentChannel (haarMeasureOn (matchgateGroup n)) 2) := by
  let e := splitQubitsEquiv (n - 1) n (by omega)
  let j₀ : Fin n := ⟨(n - 1) / 2 - 1, by omega⟩
  let V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := pauliXPow (fun k ↦ decide (k = j₀))
  have hV_unit : V ∈ unitaryGroup (Fin n → Bool) ℂ := pauliXPow_mem_unitaryGroup _
  have hV_supp : SupportedOn {j₀} V := by
    have hfun : (fun k : Fin n ↦ decide (k = j₀)) = Pi.single j₀ true := by
      ext k; by_cases hk : k = j₀
      · subst hk; simp
      · simp [hk]; rfl
    have hzero : (0 : Fin n → Bool) = Pi.single j₀ false := by
      ext k; by_cases hk : k = j₀
      · subst hk; simp; rfl
      · simp [hk]
    have h1 : V = pauliString (Pi.single j₀ true) (Pi.single j₀ false) := by
      rw [← hfun, ← hzero]
      simp [V, pauliString, pauliZPow_zero]
    rw [h1]
    exact supportedOn_pauliString_single j₀ true false
  have hsupp : ∀ U ∈ μE.support, ∃ U_L ∈ unitaryGroup (Fin (n - 1) → Bool) ℂ,
      (adMatrix (U : Matrix _ _ ℂ) V).submatrix e.symm e.symm =
        U_L ⊗ₖ (1 : Matrix (Fin (n - (n - 1)) → Bool) (Fin (n - (n - 1)) → Bool) ℂ) := by
    intro U hU
    have hcone : j₀.1 + L < n - 1 := by
      obtain ⟨m, rfl⟩ := hodd
      dsimp [j₀]; omega
    obtain ⟨U_L, hUL_eq⟩ :=
      exists_kronecker_one_adMatrix_depthLCircuit (by omega) hcone (hdepth U hU) hV_supp
    have hAd_unit : (adMatrix (U : Matrix _ _ ℂ) V).submatrix e.symm e.symm ∈
        unitaryGroup ((Fin (n - 1) → Bool) × (Fin (n - (n - 1)) → Bool)) ℂ := by
      have hAd : adMatrix (U : Matrix _ _ ℂ) V ∈ unitaryGroup (Fin n → Bool) ℂ :=
        adMatrix_mem_unitaryGroup U.prop hV_unit
      have hU' := (unitaryGroupCongr e.symm ⟨_, hAd⟩).prop
      rwa [unitaryGroupCongr_apply] at hU'
    rw [hUL_eq] at hAd_unit
    exact ⟨U_L, mem_unitaryGroup_of_kronecker_one_mem hAd_unit, hUL_eq⟩
  have hbound := diamondNorm_momentChannel_two_ge_one_sub_otoc_of_equiv e (matchgateGroup n)
    (isMaximallyEntangled_matchgateInvariantState n) (matchgateInvariantState_invariant n)
    hV_unit μE hsupp
  let S : Finset (Fin (2 * n)) := Finset.univ.filter fun a : Fin (2 * n) ↦ a.1 ≤ 2 * j₀.1
  obtain ⟨hScard, hV_maj⟩ := pauliX_single_eq_smul_majoranaProd j₀
  have hSr : S.card = n - 2 := by
    change S.card = 2 * j₀.1 + 1 at hScard
    obtain ⟨m, rfl⟩ := hodd
    dsimp [j₀] at hScard
    omega
  have hotoc_eq : ∫ W : matchgateGroup n,
      pauliOTOC ((adMatrix (W : Matrix _ _ ℂ) V).submatrix e.symm e.symm)
      ∂(TauCeti.haarProb (matchgateGroup n)) =
      (Nat.choose (2 * n - 2) (n - 2) : ℝ) / (Nat.choose (2 * n) (n - 2) : ℝ) := by
    have hpt : ∀ W : matchgateGroup n,
        pauliOTOC ((adMatrix (W : Matrix _ _ ℂ) V).submatrix e.symm e.symm) =
          pauliOTOC ((adMatrix (W : Matrix _ _ ℂ) (majoranaProd n S)).submatrix e.symm e.symm) := by
      intro W
      have hI : star ((-Complex.I) ^ j₀.1) * (-Complex.I) ^ j₀.1 = 1 := by
        rw [star_pow, star_neg, Complex.star_def, Complex.conj_I, neg_neg, ← mul_pow]
        simp
      have hV_eq : V = ((-Complex.I) ^ j₀.1) • majoranaProd n S := hV_maj
      have hsub_smul : (((-Complex.I) ^ j₀.1) •
          adMatrix (W : Matrix _ _ ℂ) (majoranaProd n S)).submatrix e.symm e.symm =
          ((-Complex.I) ^ j₀.1) •
            (adMatrix (W : Matrix _ _ ℂ) (majoranaProd n S)).submatrix e.symm e.symm := rfl
      rw [hV_eq, map_smul, hsub_smul, pauliOTOC_eq_hsProjLeft, pauliOTOC_eq_hsProjLeft,
        conjTranspose_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hI, one_smul]
    simp_rw [hpt]
    rw [matchgate_majorana_otoc (by omega) S, hSr]
  rwa [hotoc_eq] at hbound

/-- Non-vacuity witness for Corollary 1 (`n = 4`, `L = 1`): the Dirac ensemble on the identity
circuit satisfies all hypotheses of `matchgate_shallow_design_lower_bound` and achieves diamond
distance at least `9 / 14` from the 4-qubit matchgate 2-design. -/
theorem matchgate_shallow_design_witness :
    (9 / 14 : ℝ) ≤
      diamondNorm (momentChannel (Measure.dirac (1 : unitaryGroup (Fin 4 → Bool) ℂ)) 2 -
        momentChannel (haarMeasureOn (matchgateGroup 4)) 2) := by
  have hsupp : ∀ U ∈ (Measure.dirac (1 : unitaryGroup (Fin 4 → Bool) ℂ)).support,
      IsDepthLCircuit 4 1 U := by
    intro U hU
    have h1 : U = 1 := by
      by_contra hne
      have hopen : IsOpen ({(1 : unitaryGroup (Fin 4 → Bool) ℂ)}ᶜ) := isOpen_compl_singleton
      have hnhds : ({(1 : unitaryGroup (Fin 4 → Bool) ℂ)}ᶜ) ∈ nhds U := hopen.mem_nhds hne
      have hzero : Measure.dirac (1 : unitaryGroup (Fin 4 → Bool) ℂ) ({1}ᶜ) = 0 := by
        rw [Measure.dirac_apply' _ hopen.measurableSet]
        simp
      exact (Measure.notMem_support_iff_exists.mpr ⟨_, hnhds, hzero⟩) hU
    rw [h1]
    exact isDepthLCircuit_one 4 1
  have h := matchgate_shallow_design_lower_bound (n := 4) (L := 1) ⟨2, rfl⟩ (by decide)
    (by decide) (Measure.dirac 1) hsupp
  norm_num at h
  exact h

end Papers.arxiv_2608_13528
