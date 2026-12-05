module

public import Papers.arxiv_2602_08778.FallowEM

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Le Houérou, Ludovic Patey,
   "Partition theorems for Ketonen-Solovay largeness: Hardy-like version", arXiv:2602.08778,
   https://arxiv.org/abs/2602.08778. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Transitive Ramsey and Tight Pair Ramsey Bounds (`arxiv-2602.08778`)

Formalization under standard Lean axioms of the generalized Ketonen–Solovay bound for
$\omega$-$g$-largeness (`prop:ketonen-solovay-revisited`), the hybrid and explicit bounds for
transitive Ramsey's theorem for pairs and $\ADS$ (`prop:trRT-nk-large`, `cor:trRT-explicit`,
`cor:ads-2n+3-large`), and the main tight $\omega^{kn+3}$-largeness bound for Ramsey's theorem
for pairs (`thm:rt22-largeness-revisited`, `thm:rt22-tight-bound`) from Subsections 3.7 and 3.8
of Quentin Le Houérou and Ludovic Patey, *Partition theorems for Ketonen–Solovay largeness:
Hardy-like version* (`arXiv:2602.08778`).
-/

@[expose] public section

namespace Papers.arxiv_2602_08778

universe u

/-! ### 1. Ketonen–Solovay Revisited for $\omega$-$g$-Largeness (`prop:ketonen-solovay-revisited`)
-/

section KetonenSolovayRevisited

private lemma omega0_opow_mul_lt_epsilon0 (n k : ℕ) :
    (Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast k : Ordinal.{u}) <
      Ordinal.epsilon.{u} 0 := by
  have h1 : (Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
    Ordinal.omega0_opow_lt_epsilon0
      ((Ordinal.natCast_lt_omega0 n).trans (Ordinal.omega0_lt_epsilon 0))
  induction k with
  | zero => simp [Ordinal.epsilon_pos 0]
  | succ k ih =>
    rw [Nat.cast_succ, mul_add_one]
    exact Ordinal.add_lt_epsilon0 ih h1

private lemma isKSLarge_omega0_opow_add_one_nonempty {n : ℕ} {X : Finset ℕ}
    (hX : Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) + 1) X) :
    X.Nonempty := by
  rw [Finset.isKSLarge_add_one_iff
    (Ordinal.omega0_opow_lt_epsilon0
      ((Ordinal.natCast_lt_omega0 n).trans (Ordinal.omega0_lt_epsilon 0)))] at hX
  exact hX.1

private lemma mul_pow_le_pow_ramsey_of_le {k x gx : ℕ}
    (hk : 2 ≤ k) (hx : 2 ≤ x) (hxg : x ≤ gx) :
    x * k ^ x ≤ k ^ ramseyNumber k (2 * gx) := by
  have h2x3 : 3 ≤ 2 * gx := by omega
  have hR_gt : 2 * (2 * gx - 1) < ramseyNumber k (2 * gx) := two_mul_pred_lt_ramseyNumber hk h2x3
  have h2x_le : 2 * x ≤ ramseyNumber k (2 * gx) := by omega
  calc x * k ^ x ≤ k ^ x * k ^ x :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hk x))
    _ = k ^ (x + x) := (pow_add k x x).symm
    _ ≤ k ^ ramseyNumber k (2 * gx) := Nat.pow_le_pow_right (by omega) (by omega)

private lemma base_mul_le_pow {b r : ℕ} (hb : 2 ≤ b) (hr : 2 ≤ r) :
    b * r ≤ b ^ r := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [pow_succ']
  have hle : r' + 1 ≤ b ^ r' :=
    (Nat.lt_two_pow_self (n := r')).trans_le (Nat.pow_le_pow_left hb r')
  exact Nat.mul_le_mul_left b hle

private def fuseTwoColors {k : ℕ} (hk : 1 ≤ k) (c₀ c₁ : Fin (k + 1)) : Fin (k + 1) → Fin k :=
  let a : Fin (k + 1) := if c₀.1 < c₁.1 then c₀ else c₁
  let b : Fin (k + 1) := if c₀.1 < c₁.1 then c₁ else c₀
  fun c ↦
    if c = b then ⟨min a.1 (k - 1), by omega⟩
    else if h : c.1 < k then ⟨c.1, h⟩
    else ⟨min b.1 (k - 1), by omega⟩

private lemma fuseTwoColors_eq_of_ne {k : ℕ} (hk : 1 ≤ k) {c₀ c₁ : Fin (k + 1)}
    (hne : c₀ ≠ c₁) :
    fuseTwoColors hk c₀ c₁ c₀ = fuseTwoColors hk c₀ c₁ c₁ := by
  have hval : c₀.1 ≠ c₁.1 := fun h ↦ hne (Fin.ext h)
  have hc0lt : c₀.1 < k + 1 := c₀.2
  have hc1lt : c₁.1 < k + 1 := c₁.2
  apply Fin.ext
  dsimp only [fuseTwoColors]
  by_cases h01 : c₀.1 < c₁.1
  · have hc0k : c₀.1 < k := by omega
    simp only [h01, ↓reduceIte, hne, hc0k, ↓reduceDIte, Nat.min_eq_left (by omega : c₀.1 ≤ k - 1)]
  · have hc10 : c₁.1 < c₀.1 := by omega
    have hc1k : c₁.1 < k := by omega
    simp only [h01, ↓reduceIte, hne.symm, hc1k, ↓reduceDIte,
      Nat.min_eq_left (by omega : c₁.1 ≤ k - 1)]

private lemma fuseTwoColors_pair_of_ne {k : ℕ} (hk : 1 ≤ k) {c₀ c₁ : Fin (k + 1)}
    (hne : c₀ ≠ c₁) {x y : Fin (k + 1)}
    (hfuse : fuseTwoColors hk c₀ c₁ x = fuseTwoColors hk c₀ c₁ y) (hxy : x ≠ y) :
    (x = c₀ ∧ y = c₁) ∨ (x = c₁ ∧ y = c₀) := by
  have hval01 : c₀.1 ≠ c₁.1 := fun h ↦ hne (Fin.ext h)
  have hvalxy : x.1 ≠ y.1 := fun h ↦ hxy (Fin.ext h)
  have hxlt : x.1 < k + 1 := x.2
  have hylt : y.1 < k + 1 := y.2
  have hc0lt : c₀.1 < k + 1 := c₀.2
  have hc1lt : c₁.1 < k + 1 := c₁.2
  have hval := congrArg Fin.val hfuse
  dsimp only [fuseTwoColors] at hval
  simp only [apply_ite Fin.val, apply_dite Fin.val] at hval
  split_ifs at hval <;> simp only [Fin.ext_iff] at * <;> omega

/-- Generalized Ketonen–Solovay bound (`prop:ketonen-solovay-revisited`) for any strictly
increasing function `g : ℕ → ℕ`: if `X` is `ω^k + 1`-large (`1 ≤ k`) and `g`-sparse when
`k = 1` or `(x ↦ k ^ ramseyNumber k (2 * g x))`-sparse when `k ≥ 2`, then `X` is
$\RT^2_k$-$\omega$-$g$-large. -/
theorem ketonen_solovay_revisited_of_strictMono {k : ℕ} (hk : 1 ≤ k) {g : ℕ → ℕ}
    (hg_strict : StrictMono g) {X : Finset ℕ}
    (hsparse : if k = 1 then IsFunSparse g X
               else IsFunSparse (fun x ↦ k ^ ramseyNumber k (2 * g x)) X)
    (hX : Finset.IsKSLarge
      ((Ordinal.omega0.{u}) ^ (k : Ordinal.{u}) + 1) X) :
    IsRT2OmegaGLarge k g X := by
  induction k, hk using Nat.le_induction generalizing X with
  | base =>
    simp only [↓reduceIte] at hsparse
    intro f
    rw [Nat.cast_one, Ordinal.opow_one,
      Finset.isKSLarge_add_one_iff (Ordinal.omega0_lt_epsilon 0)] at hX
    obtain ⟨hXne, hX'_omega⟩ := hX
    set x₀ : ℕ := X.min' hXne
    rw [Finset.isKSLarge_omega0_iff] at hX'_omega
    obtain ⟨hX'ne, hcard'⟩ := hX'_omega
    set x₁ : ℕ := (X.erase x₀).min' hX'ne
    have hx₁_mem : x₁ ∈ X.erase x₀ := Finset.min'_mem _ hX'ne
    have hx₀_lt_x₁ : x₀ < x₁ :=
      lt_of_le_of_ne (Finset.min'_le X x₁ (Finset.mem_of_mem_erase hx₁_mem))
        (Ne.symm (Finset.ne_of_mem_erase hx₁_mem))
    have hgx₀_lt_x₁ : g x₀ < x₁ :=
      hsparse x₀ (Finset.min'_mem X hXne) x₁ (Finset.mem_of_mem_erase hx₁_mem) hx₀_lt_x₁
    have hcard_X : (X.erase x₀).card + 1 = X.card :=
      Finset.card_erase_add_one (Finset.min'_mem X hXne)
    have hgx₀_eq : g (X.min' hXne) = g x₀ := rfl
    refine ⟨X, Finset.Subset.rfl, ⟨hXne, by rw [hgx₀_eq]; omega⟩,
      ⟨0, Nat.zero_lt_one⟩, fun _ _ _ _ _ ↦ ?_⟩
    exact Subsingleton.elim _ _
  | succ k hk ih =>
    have hk1_ne : k + 1 ≠ 1 := by omega
    simp only [hk1_ne, ↓reduceIte] at hsparse
    have hk1_ge2 : 2 ≤ k + 1 := by omega
    intro f
    have hX_succ := hX
    rw [Finset.isKSLarge_add_one_iff
      (Ordinal.omega0_opow_lt_epsilon0
        ((Ordinal.natCast_lt_omega0 (k + 1)).trans (Ordinal.omega0_lt_epsilon 0)))] at hX_succ
    obtain ⟨hXne, hX'_large⟩ := hX_succ
    set x₀ : ℕ := X.min' hXne
    rw [Nat.cast_succ, Finset.isKSLarge_omega0_opow_succ_iff] at hX'_large
    obtain ⟨hX'ne, hX''_large⟩ := hX'_large
    set x₁ : ℕ := (X.erase x₀).min' hX'ne
    have hx₁_mem : x₁ ∈ X.erase x₀ := Finset.min'_mem _ hX'ne
    have hx₀_lt_x₁ : x₀ < x₁ :=
      lt_of_le_of_ne (Finset.min'_le X x₁ (Finset.mem_of_mem_erase hx₁_mem))
        (Ne.symm (Finset.ne_of_mem_erase hx₁_mem))
    by_cases hgx₀_lt2 : g x₀ < 2
    · refine ⟨{x₀, x₁}, ?_, ?_, f x₀ x₁, ?_⟩
      · exact Finset.insert_subset (Finset.min'_mem X hXne)
          (Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hx₁_mem))
      · have hne : ({x₀, x₁} : Finset ℕ).Nonempty := Finset.insert_nonempty _ _
        have hmin : ({x₀, x₁} : Finset ℕ).min' hne = x₀ := by
          apply le_antisymm
          · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
          · exact (Finset.le_min'_iff _ _).mpr fun z hz ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> omega
        refine ⟨hne, ?_⟩
        rw [hmin, Finset.card_pair hx₀_lt_x₁.ne]
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
    · have hgx₀_ge2 : 2 ≤ g x₀ := by omega
      have hx₁_gt : (k + 1) ^ ramseyNumber (k + 1) (2 * g x₀) < x₁ :=
        hsparse x₀ (Finset.min'_mem X hXne) x₁ (Finset.mem_of_mem_erase hx₁_mem) hx₀_lt_x₁
      let R_val : ℕ := ramseyNumber (k + 1) (2 * g x₀)
      have hR_ge2 : 2 ≤ R_val := two_le_ramseyNumber (by omega : 2 ≤ 2 * g x₀)
      have hR_pos : 1 ≤ R_val := by omega
      have hprod_le_x₁ : R_val * (k + 1) ≤ x₁ :=
        by rw [Nat.mul_comm]; exact (base_mul_le_pow hk1_ge2 hR_ge2).trans hx₁_gt.le
      have hX'_mul : Finset.IsKSLarge
          ((Ordinal.omega0.{u}) ^ (k : Ordinal.{u}) *
            (Nat.cast (R_val * (k + 1)) : Ordinal.{u}))
          (X.erase x₀) := by
        obtain ⟨Q, hQX', hQlt, hQlarge⟩ := Finset.isKSLarge_omega0_opow_mul_iff.mp hX''_large
        refine Finset.isKSLarge_omega0_opow_mul_iff.mpr
          ⟨fun i : Fin (R_val * (k + 1)) ↦ Q ⟨i.1, by omega⟩,
            fun i ↦ (hQX' _).trans (Finset.erase_subset _ _),
            fun i j hij ↦ hQlt _ _ (Fin.mk_lt_mk.mpr hij),
            fun i ↦ hQlarge _⟩
      obtain ⟨Y, hYX', c₀, hY_large, hY_hom⟩ :=
        pigeonhole_principle_enhanced_one hR_pos (by omega : 1 ≤ k + 1) hX'_mul
          (fun y ↦ f x₀ y)
      have hY_min : ∀ hYne : Y.Nonempty, (k + 1) ^ R_val ≤ Y.min' hYne := by
        intro hYne
        have hle : x₁ ≤ Y.min' hYne := Finset.min'_le (X.erase x₀) _ (hYX' (Finset.min'_mem Y hYne))
        have hx₁_ge : (k + 1) ^ R_val < x₁ := hx₁_gt
        omega
      have hY_sparse : IsFunSparse (fun x ↦ x * (k + 1) ^ x) Y := by
        intro a ha b hb hab
        have ha_ge : 2 ≤ a := by
          have hle : (k + 1) ^ R_val ≤ a := (hY_min ⟨a, ha⟩).trans (Finset.min'_le Y a ha)
          have hpow : 2 ≤ (k + 1) ^ R_val :=
            calc 2 ≤ (k + 1) ^ 1 := by simp; omega
              _ ≤ (k + 1) ^ R_val := Nat.pow_le_pow_right (by omega) hR_pos
          omega
        exact lt_of_le_of_lt
          (mul_pow_le_pow_ramsey_of_le hk1_ge2 ha_ge (hg_strict.id_le a))
          (hsparse a (Finset.mem_of_mem_erase (hYX' ha))
            b (Finset.mem_of_mem_erase (hYX' hb)) hab)
      obtain ⟨Z, c₁, hZY, hZ_lt, hZ_large, hZ_col⟩ :=
        new_stabilize_bounds_optimal (by omega : 1 ≤ k + 1) hY_min hY_sparse hY_large f
      let hZne : ∀ s : Fin (g x₀), (Z s).Nonempty :=
        fun s ↦ isKSLarge_omega0_opow_add_one_nonempty (hZ_large s)
      by_cases hc_eq : c₀ = c₁
      · subst hc_eq
        let M : Finset ℕ := Finset.univ.image fun s : Fin (g x₀) ↦ (Z s).min' (hZne s)
        have hM_inj : Function.Injective (fun s : Fin (g x₀) ↦ (Z s).min' (hZne s)) := by
          intro s t heq
          rcases lt_trichotomy s t with hlt | rfl | hgt
          · exact absurd heq
              (ne_of_lt (hZ_lt s t hlt _ (Finset.min'_mem _ _) _ (Finset.min'_mem _ _)))
          · rfl
          · exact absurd heq
              (ne_of_gt (hZ_lt t s hgt _ (Finset.min'_mem _ _) _ (Finset.min'_mem _ _)))
        have hx₀_lt_M : ∀ m ∈ M, x₀ < m := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨s, _, rfl⟩
          have hmemX' := hYX' (hZY s (Finset.min'_mem _ (hZne s)))
          exact lt_of_le_of_ne (Finset.min'_le X _ (Finset.mem_of_mem_erase hmemX'))
            (Ne.symm (Finset.ne_of_mem_erase hmemX'))
        refine ⟨insert x₀ M, ?_, ?_, c₀, ?_⟩
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hm
          · exact Finset.min'_mem X hXne
          · rcases Finset.mem_image.mp hm with ⟨s, _, rfl⟩
            exact Finset.mem_of_mem_erase (hYX' (hZY s (Finset.min'_mem _ _)))
        · have hne : (insert x₀ M).Nonempty := Finset.insert_nonempty _ _
          have hmin : (insert x₀ M).min' hne = x₀ := by
            apply le_antisymm
            · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
            · exact (Finset.le_min'_iff _ _).mpr fun z hz ↦ by
                rcases Finset.mem_insert.mp hz with rfl | hm
                · exact le_rfl
                · exact (hx₀_lt_M z hm).le
          refine ⟨hne, ?_⟩
          rw [hmin, Finset.card_insert_of_notMem (fun hmem ↦ (hx₀_lt_M x₀ hmem).false),
            Finset.card_image_of_injective _ hM_inj, Finset.card_univ, Fintype.card_fin]
          omega
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | haM <;>
            rcases Finset.mem_insert.mp hb with rfl | hbM
          · omega
          · rcases Finset.mem_image.mp hbM with ⟨t, _, rfl⟩
            exact hY_hom _ (hZY t (Finset.min'_mem _ _))
          · exact absurd hab (not_lt_of_gt (hx₀_lt_M a haM))
          · rcases Finset.mem_image.mp haM with ⟨s, _, rfl⟩
            rcases Finset.mem_image.mp hbM with ⟨t, _, rfl⟩
            have hst : s < t := by
              by_contra hle
              rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hgt
              · exact lt_irrefl _ hab
              · exact lt_asymm hab (hZ_lt t s hgt _ (Finset.min'_mem _ _) _ (Finset.min'_mem _ _))
            exact hZ_col s t hst _ (Finset.min'_mem _ _) _ (Finset.min'_mem _ _)
      · let s₀ : Fin (g x₀) := ⟨0, by omega⟩
        let s₁ : Fin (g x₀) := ⟨1, by omega⟩
        have hs₀_lt_s₁ : s₀ < s₁ := Fin.mk_lt_mk.mpr (by omega)
        have hZs₁_X : Z s₁ ⊆ X := (hZY s₁).trans (hYX'.trans (Finset.erase_subset _ _))
        have hZs₁_sparse :
            if k = 1 then IsFunSparse g (Z s₁)
            else IsFunSparse (fun x ↦ k ^ ramseyNumber k (2 * g x)) (Z s₁) := by
          split_ifs with hk1
          · intro a ha b hb hab
            have hsp := hsparse a (hZs₁_X ha) b (hZs₁_X hb) hab
            have hR_le : g a ≤ (k + 1) ^ ramseyNumber (k + 1) (2 * g a) := by
              calc g a ≤ 2 * g a := by omega
                _ ≤ ramseyNumber (k + 1) (2 * g a) := le_ramseyNumber (by omega)
                _ ≤ (k + 1) ^ ramseyNumber (k + 1) (2 * g a) :=
                    (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hk1_ge2 _)
            exact lt_of_le_of_lt hR_le hsp
          · intro a ha b hb hab
            have hsp := hsparse a (hZs₁_X ha) b (hZs₁_X hb) hab
            have hpow_le : k ^ ramseyNumber k (2 * g a) ≤
                (k + 1) ^ ramseyNumber (k + 1) (2 * g a) :=
              le_trans (Nat.pow_le_pow_left (by omega : k ≤ k + 1) _)
                (Nat.pow_le_pow_right (by omega : 1 ≤ k + 1)
                  (ramseyNumber_mono hk (by omega : k ≤ k + 1) le_rfl))
            exact lt_of_le_of_lt hpow_le hsp
        obtain ⟨Z₁, hZ₁Zs₁, hZ₁_omegaG, c', hZ₁_hom⟩ :=
          ih hZs₁_sparse (hZ_large s₁) (fun x y ↦ fuseTwoColors hk c₀ c₁ (f x y))
        by_cases hhomZ₁ : IsPairHomogeneous f Z₁
        · exact ⟨Z₁, hZ₁Zs₁.trans hZs₁_X, hZ₁_omegaG, hhomZ₁⟩
        · have hf_two : ∀ x ∈ Z₁, ∀ y ∈ Z₁, x < y → f x y = c₀ ∨ f x y = c₁ := by
            by_contra hnot
            push Not at hnot
            obtain ⟨u, hu, v, hv, huv, hne0, hne1⟩ := hnot
            apply hhomZ₁
            refine ⟨f u v, fun x hx y hy hxy ↦ ?_⟩
            by_contra hfne
            have hfeq : fuseTwoColors hk c₀ c₁ (f x y) = fuseTwoColors hk c₀ c₁ (f u v) :=
              (hZ₁_hom x hx y hy hxy).trans (hZ₁_hom u hu v hv huv).symm
            rcases fuseTwoColors_pair_of_ne hk hc_eq hfeq hfne with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact hne1 rfl
            · exact hne0 rfl
          obtain ⟨hZ₁ne, hZ₁_card_gt⟩ := hZ₁_omegaG
          set z₀ : ℕ := (Z s₀).min' (hZne s₀)
          set z₁ : ℕ := Z₁.min' hZ₁ne
          have hx₀_lt_z₀ : x₀ < z₀ := by
            have hmemX' := hYX' (hZY s₀ (Finset.min'_mem _ (hZne s₀)))
            exact lt_of_le_of_ne (Finset.min'_le X _ (Finset.mem_of_mem_erase hmemX'))
              (Ne.symm (Finset.ne_of_mem_erase hmemX'))
          have hz₀_lt_z₁ : z₀ < z₁ :=
            hZ_lt s₀ s₁ hs₀_lt_s₁ z₀ (Finset.min'_mem _ _) z₁ (hZ₁Zs₁ (Finset.min'_mem _ _))
          have hz₀_X : z₀ ∈ X :=
            Finset.mem_of_mem_erase (hYX' (hZY s₀ (Finset.min'_mem _ (hZne s₀))))
          have hz₁_X : z₁ ∈ X := hZs₁_X (hZ₁Zs₁ (Finset.min'_mem _ _))
          have hz₁_gt : (k + 1) ^ ramseyNumber (k + 1) (2 * g z₀) < z₁ :=
            hsparse z₀ hz₀_X z₁ hz₁_X hz₀_lt_z₁
          have hR2_le : ramseyNumber 2 (g z₀) ≤ Z₁.card := by
            have h1 : ramseyNumber 2 (g z₀) ≤ ramseyNumber (k + 1) (2 * g z₀) :=
              ramseyNumber_mono (by decide : 1 ≤ 2) hk1_ge2 (by omega : g z₀ ≤ 2 * g z₀)
            have h2 : ramseyNumber (k + 1) (2 * g z₀) ≤
                (k + 1) ^ ramseyNumber (k + 1) (2 * g z₀) :=
              (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hk1_ge2 _)
            have h3 : z₁ ≤ g z₁ := hg_strict.id_le z₁
            omega
          let f₂ : ℕ → ℕ → Fin 2 := fun x y ↦ if f x y = c₀ then 0 else 1
          obtain ⟨W, hWZ₁, hWcard, c₂, hW_hom⟩ :=
            exists_homogeneous_of_ramseyNumber_le hR2_le f₂
          fin_cases c₂
          · have hW_c₀ : ∀ x ∈ W, ∀ y ∈ W, x < y → f x y = c₀ := by
              intro x hx y hy hxy
              have h2 := hW_hom x hx y hy hxy
              dsimp only [f₂] at h2
              split_ifs at h2 with h0
              · exact h0
              · simp at h2
            have hx₀_lt_W : ∀ w ∈ W, x₀ < w := by
              intro w hw
              have hz₁_le : z₁ ≤ w := Finset.min'_le Z₁ w (hWZ₁ hw)
              omega
            refine ⟨insert x₀ W, ?_, ?_, c₀, ?_⟩
            · intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hw
              · exact Finset.min'_mem X hXne
              · exact hZs₁_X (hZ₁Zs₁ (hWZ₁ hw))
            · have hne : (insert x₀ W).Nonempty := Finset.insert_nonempty _ _
              have hmin : (insert x₀ W).min' hne = x₀ := by
                apply le_antisymm
                · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
                · exact (Finset.le_min'_iff _ _).mpr fun z hz ↦ by
                    rcases Finset.mem_insert.mp hz with rfl | hw
                    · exact le_rfl
                    · exact (hx₀_lt_W z hw).le
              refine ⟨hne, ?_⟩
              rw [hmin, Finset.card_insert_of_notMem (fun hmem ↦ (hx₀_lt_W x₀ hmem).false), hWcard]
              have hgx₀_le : g x₀ ≤ g z₀ := hg_strict.monotone hx₀_lt_z₀.le
              omega
            · intro a ha b hb hab
              rcases Finset.mem_insert.mp ha with rfl | haW <;>
                rcases Finset.mem_insert.mp hb with rfl | hbW
              · omega
              · exact hY_hom b (hZY s₁ (hZ₁Zs₁ (hWZ₁ hbW)))
              · exact absurd hab (not_lt_of_gt (hx₀_lt_W a haW))
              · exact hW_c₀ a haW b hbW hab
          · have hW_c₁ : ∀ x ∈ W, ∀ y ∈ W, x < y → f x y = c₁ := by
              intro x hx y hy hxy
              have h2 := hW_hom x hx y hy hxy
              dsimp only [f₂] at h2
              split_ifs at h2 with h0
              · simp at h2
              · rcases hf_two x (hWZ₁ hx) y (hWZ₁ hy) hxy with h | h
                · exact absurd h h0
                · exact h
            have hz₀_lt_W : ∀ w ∈ W, z₀ < w := fun w hw ↦
              hZ_lt s₀ s₁ hs₀_lt_s₁ z₀ (Finset.min'_mem _ _) w (hZ₁Zs₁ (hWZ₁ hw))
            refine ⟨insert z₀ W, ?_, ?_, c₁, ?_⟩
            · intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hw
              · exact hz₀_X
              · exact hZs₁_X (hZ₁Zs₁ (hWZ₁ hw))
            · have hne : (insert z₀ W).Nonempty := Finset.insert_nonempty _ _
              have hmin : (insert z₀ W).min' hne = z₀ := by
                apply le_antisymm
                · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
                · exact (Finset.le_min'_iff _ _).mpr fun z hz ↦ by
                    rcases Finset.mem_insert.mp hz with rfl | hw
                    · exact le_rfl
                    · exact (hz₀_lt_W z hw).le
              refine ⟨hne, ?_⟩
              rw [hmin, Finset.card_insert_of_notMem (fun hmem ↦ (hz₀_lt_W z₀ hmem).false), hWcard]
              omega
            · intro a ha b hb hab
              rcases Finset.mem_insert.mp ha with rfl | haW <;>
                rcases Finset.mem_insert.mp hb with rfl | hbW
              · omega
              · exact hZ_col s₀ s₁ hs₀_lt_s₁ z₀ (Finset.min'_mem _ _) b (hZ₁Zs₁ (hWZ₁ hbW))
              · exact absurd hab (not_lt_of_gt (hz₀_lt_W a haW))
              · exact hW_c₁ a haW b hbW hab

/-- **Generalized Ketonen–Solovay bound** (`prop:ketonen-solovay-revisited`):
for every increasing primitive recursive function $g : \mathbb{N} \to \mathbb{N}$ (where the
increasing hypothesis is carried over from the preceding definition of $\omega$-$g$-largeness in
`main.tex:794`) and $k \ge 1$, if $X$ is $(\omega^k + 1)$-large and $g$-sparse when $k = 1$ or
$(x \mapsto k^{R_k(2g(x))})$-sparse when $k \ge 2$, then $X$ is $\RT^2_k$-$\omega$-$g$-large. -/
theorem ketonen_solovay_revisited {k : ℕ} (hk : 1 ≤ k) {g : ℕ → ℕ}
    (_hg_prim : Nat.Primrec g) (hg_strict : StrictMono g) {X : Finset ℕ}
    (hsparse : if k = 1 then IsFunSparse g X
               else IsFunSparse (fun x ↦ k ^ ramseyNumber k (2 * g x)) X)
    (hX : Finset.IsKSLarge
      ((Ordinal.omega0.{u}) ^ (k : Ordinal.{u}) + 1) X) :
    IsRT2OmegaGLarge k g X :=
  ketonen_solovay_revisited_of_strictMono hk hg_strict hsparse hX

end KetonenSolovayRevisited

/-! ### 2. Transitive Ramsey and $\ADS$ Bounds (`prop:trRT-nk-large`, `cor:trRT-explicit`,
`cor:ads-2n+3-large`) -/

section TransitiveRamseyBounds

/-- **Hybrid sparsity/largeness bound for transitive Ramsey's theorem for pairs**
(`prop:trRT-nk-large`): for every $n \in \mathbb{N}$ and $k \ge 1$, if $X \subseteq_{\mathrm{fin}}
\mathbb{N}$ is $(\omega^{kn} + 1)$-large and $(x \mapsto (kn)^{R_{kn}(2x + 2)})$-sparse, then $X$
is $\trRT^2_k$-$\omega^n$-large. -/
theorem trRT_nk_large {n k : ℕ} (hk : 1 ≤ k) {X : Finset ℕ}
    (hsparse : IsFunSparse (fun x ↦ (k * n) ^ ramseyNumber (k * n) (2 * x + 2)) X)
    (hX : Finset.IsKSLarge
      ((Ordinal.omega0.{u}) ^ ((k * n : ℕ) : Ordinal.{u}) + 1) X) :
    IsTrRT2Large k (Ordinal.omega0.{u} ^ (n : Ordinal.{u})) X := by
  intro f hf_trans
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hXne := isKSLarge_omega0_opow_add_one_nonempty hX
    refine ⟨{X.min' hXne}, Finset.singleton_subset_iff.mpr (Finset.min'_mem X hXne), ?_,
      ⟨0, hk⟩, fun x hx y hy hxy ↦ ?_⟩
    · rw [Nat.cast_zero, Ordinal.opow_zero, ← Nat.cast_one, Finset.isKSLarge_natCast_iff]
      simp
    · rw [Finset.mem_singleton] at hx hy; omega
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [one_mul] at hX
      have hX_succ := hX
      rw [Finset.isKSLarge_add_one_iff
        (Ordinal.omega0_opow_lt_epsilon0
          ((Ordinal.natCast_lt_omega0 n).trans (Ordinal.omega0_lt_epsilon 0)))] at hX_succ
      obtain ⟨hXne, hX'_large⟩ := hX_succ
      refine ⟨X.erase (X.min' hXne), Finset.erase_subset _ _, hX'_large, ⟨0, Nat.zero_lt_one⟩,
        fun _ _ _ _ _ ↦ Subsingleton.elim _ _⟩
    · have hkn_ge2 : 2 ≤ k * n := by nlinarith
      have hkn_ne1 : k * n ≠ 1 := by omega
      classical
      let Good : ℕ → ℕ → ℕ → Prop := fun x y j ↦
        ∃ H ⊆ X ∩ Finset.Ico x y,
          x ∈ H ∧
          Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ ((j + 1 : ℕ) : Ordinal.{u})) H ∧
          IsPairHomogeneous f (insert y H)
      let idxJ : ℕ → ℕ → ℕ := fun x y ↦
        if h : ∃ j < n, ¬ Good x y j then Nat.find h else n - 1
      have hidxJ_lt : ∀ x y : ℕ, idxJ x y < n := by
        intro x y
        dsimp only [idxJ]
        split_ifs with h
        · exact (Nat.find_spec h).1
        · omega
      let f_bar : ℕ → ℕ → Fin (k * n) := fun x y ↦
        ⟨k * idxJ x y + (f x y).1, by nlinarith [hidxJ_lt x y, (f x y).2]⟩
      have hks_sparse :
          if k * n = 1 then IsFunSparse (fun x ↦ x + 1) X
          else IsFunSparse (fun x ↦ (k * n) ^ ramseyNumber (k * n) (2 * (x + 1))) X := by
        simp only [hkn_ne1, ↓reduceIte]
        simpa [Nat.mul_add] using hsparse
      obtain ⟨Y, hYX, ⟨hYne, hY_card_gt⟩, c_bar, hY_hom⟩ :=
        ketonen_solovay_revisited_of_strictMono (by omega : 1 ≤ k * n)
          (fun _ _ h ↦ Nat.add_le_add_right h 1) hks_sparse hX f_bar
      let j : ℕ := c_bar.1 / k
      let i_val : ℕ := c_bar.1 % k
      have hj_lt : j < n := Nat.div_lt_of_lt_mul (by linarith [c_bar.2])
      have hi_lt : i_val < k := Nat.mod_lt c_bar.1 hk
      let i_col : Fin k := ⟨i_val, hi_lt⟩
      have hfbar_decomp : ∀ a ∈ Y, ∀ b ∈ Y, a < b →
          idxJ a b = j ∧ f a b = i_col := by
        intro a ha b hb hab
        have hcb := hY_hom a ha b hb hab
        have hval : k * idxJ a b + (f a b).1 = k * j + i_val := by
          have := congrArg Fin.val hcb
          dsimp only [f_bar] at this
          have hdiv := Nat.div_add_mod c_bar.1 k
          dsimp only [j, i_val]
          omega
        have hmod : (f a b).1 = i_val := by
          have h1 := congrArg (· % k) hval
          simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (f a b).2, Nat.mod_eq_of_lt hi_lt] at h1
          exact h1
        have hdiv_eq : idxJ a b = j := by nlinarith
        exact ⟨hdiv_eq, Fin.ext hmod⟩
      let l : ℕ := Y.card - 1
      let embY : Fin Y.card ↪o ℕ := Y.orderEmbOfFin rfl
      let y : ℕ → ℕ := fun s ↦ if hs : s < Y.card then embY ⟨s, hs⟩ else 0
      have hy_eq_emb : ∀ {s : ℕ} (hs : s < Y.card), y s = embY ⟨s, hs⟩ := by
        intro s hs
        dsimp only [y]
        split_ifs
        rfl
      have hy_mem : ∀ {s : ℕ} (hs : s < Y.card), y s ∈ Y := by
        intro s hs
        rw [hy_eq_emb hs]
        exact Finset.orderEmbOfFin_mem Y rfl ⟨s, hs⟩
      have hy_strict : ∀ {s t : ℕ} (hs : s < Y.card) (ht : t < Y.card), s < t → y s < y t := by
        intro s t hs ht hst
        rw [hy_eq_emb hs, hy_eq_emb ht]
        exact embY.strictMono (Fin.mk_lt_mk.mpr hst)
      have hy₀_eq : y 0 = Y.min' hYne := by
        have h0 : 0 < Y.card := Finset.card_pos.mpr hYne
        apply le_antisymm
        · refine (Finset.le_min'_iff _ _).mpr fun z hz ↦ ?_
          have hmem : z ∈ Set.range embY := by
            rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hz
          rcases hmem with ⟨⟨idx, hidx⟩, rfl⟩
          rw [← hy_eq_emb hidx]
          rcases Nat.eq_zero_or_pos idx with rfl | hpos
          · exact le_rfl
          · exact (hy_strict h0 hidx hpos).le
        · exact Finset.min'_le Y _ (hy_mem h0)
      have hl_gt : y 0 < l := by
        have hcard_gt : Y.min' hYne + 1 < Y.card := hY_card_gt
        dsimp only [l]
        rw [hy₀_eq]
        omega
      have hstep_good : ∀ s (hs : s < l),
          ∃ H_s ⊆ X ∩ Finset.Ico (y s) (y (s + 1)),
            y s ∈ H_s ∧
            Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (j : Ordinal.{u})) H_s ∧
            IsPairHomogeneous f (insert (y (s + 1)) H_s) := by
        intro s hs
        have hs1 : s + 1 < Y.card := by dsimp only [l] at hs; omega
        have hs0 : s < Y.card := by omega
        have hys_lt := hy_strict hs0 hs1 (by omega)
        obtain ⟨hidx_eq, hfab⟩ := hfbar_decomp (y s) (hy_mem hs0) (y (s + 1)) (hy_mem hs1) hys_lt
        rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
        · refine ⟨{y s}, ?_, Finset.mem_singleton_self _, ?_, ?_⟩
          · intro z hz
            rw [Finset.mem_singleton] at hz; subst hz
            exact Finset.mem_inter.mpr ⟨hYX (hy_mem hs0), Finset.mem_Ico.mpr ⟨le_rfl, hys_lt⟩⟩
          · rw [hj0, Nat.cast_zero, Ordinal.opow_zero, ← Nat.cast_one,
              Finset.isKSLarge_natCast_iff]
            simp
          · refine ⟨i_col, fun a ha b hb hab ↦ ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl
            · rcases hb with rfl | rfl
              · exact absurd hab (lt_irrefl _)
              · exact absurd hab (not_lt_of_gt hys_lt)
            · rcases hb with rfl | rfl
              · exact hfab
              · exact absurd hab (lt_irrefl _)
        · have hnot_bad : ¬ ¬ Good (y s) (y (s + 1)) (j - 1) := by
            intro hbad
            dsimp only [idxJ] at hidx_eq
            split_ifs at hidx_eq with hex
            · have hle := Nat.find_min' hex ⟨by omega, hbad⟩
              omega
            · exact hex ⟨j - 1, by omega, hbad⟩
          push Not at hnot_bad
          have hj_eq : j - 1 + 1 = j := by omega
          dsimp only [Good] at hnot_bad
          simpa [hj_eq] using hnot_bad
      choose H_seq hH_sub hH_ys hH_large hH_hom using hstep_good
      have hH_color : ∀ s (hs : s < l) a (ha : a ∈ insert (y (s + 1)) (H_seq s hs))
          b (hb : b ∈ insert (y (s + 1)) (H_seq s hs)), a < b → f a b = i_col := by
        intro s hs a ha b hb hab
        have hs1 : s + 1 < Y.card := by dsimp only [l] at hs; omega
        have hs0 : s < Y.card := by omega
        have hys_lt := hy_strict hs0 hs1 (by omega)
        obtain ⟨_, hfab⟩ := hfbar_decomp (y s) (hy_mem hs0) (y (s + 1)) (hy_mem hs1) hys_lt
        obtain ⟨c_s, hc_s⟩ := hH_hom s hs
        have h1 := hc_s a ha b hb hab
        have h2 := hc_s (y s) (Finset.mem_insert_of_mem (hH_ys s hs))
          (y (s + 1)) (Finset.mem_insert_self _ _) hys_lt
        exact h1.trans (h2.symm.trans hfab)
      let H_all : Finset ℕ := insert (y 0)
        (Finset.univ.biUnion fun s : Fin (l - 1) ↦ H_seq (s.1 + 1) (by omega))
      have hHall_sub : H_all ⊆ X ∩ Finset.Ico (y 0) (y l) := by
        intro z hz
        simp only [H_all, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and] at hz
        rcases hz with rfl | ⟨s, hzs⟩
        · have h0 : 0 < Y.card := Finset.card_pos.mpr hYne
          have hl_lt : l < Y.card := by dsimp only [l]; omega
          exact Finset.mem_inter.mpr ⟨hYX (hy_mem h0),
            Finset.mem_Ico.mpr ⟨le_rfl, hy_strict h0 hl_lt (by omega)⟩⟩
        · have hmem := hH_sub (s.1 + 1) (by omega) hzs
          rw [Finset.mem_inter, Finset.mem_Ico] at hmem ⊢
          have h0 : 0 < Y.card := Finset.card_pos.mpr hYne
          have hs1_lt : s.1 + 1 < Y.card := by dsimp only [l] at hl_gt ⊢; omega
          have hs2_le : s.1 + 1 + 1 ≤ l := by omega
          have hl_lt : l < Y.card := by dsimp only [l]; omega
          refine ⟨hmem.1, (hy_strict h0 hs1_lt (by omega)).le.trans hmem.2.1, ?_⟩
          rcases eq_or_lt_of_le hs2_le with heq | hlt
          · rw [← heq]; exact hmem.2.2
          · exact hmem.2.2.trans (hy_strict (by omega) hl_lt hlt)
      have hH_blk_lt : ∀ s₁ s₂ : Fin (l - 1), s₁ < s₂ →
          Finset.StrictBlockLT (H_seq (s₁.1 + 1) (by omega)) (H_seq (s₂.1 + 1) (by omega)) := by
        intro s₁ s₂ hs a ha b hb
        have ha_ico := (Finset.mem_inter.mp (hH_sub (s₁.1 + 1) (by omega) ha)).2
        have hb_ico := (Finset.mem_inter.mp (hH_sub (s₂.1 + 1) (by omega) hb)).2
        rw [Finset.mem_Ico] at ha_ico hb_ico
        have hle_idx : s₁.1 + 1 + 1 ≤ s₂.1 + 1 := by omega
        rcases eq_or_lt_of_le hle_idx with heq | hlt
        · rw [heq] at ha_ico; omega
        · have hs12 : s₁.1 + 1 + 1 < Y.card := by dsimp only [l] at hl_gt ⊢; omega
          have hs2 : s₂.1 + 1 < Y.card := by dsimp only [l] at hl_gt ⊢; omega
          exact ha_ico.2.trans_le ((hy_strict hs12 hs2 hlt).le.trans hb_ico.1)
      have hy₀_lt_Hseq : ∀ s : Fin (l - 1), ∀ z ∈ H_seq (s.1 + 1) (by omega), y 0 < z := by
        intro s z hz
        have hz_ico := (Finset.mem_inter.mp (hH_sub (s.1 + 1) (by omega) hz)).2
        rw [Finset.mem_Ico] at hz_ico
        have h0 : 0 < Y.card := Finset.card_pos.mpr hYne
        have hs1 : s.1 + 1 < Y.card := by dsimp only [l] at hl_gt ⊢; omega
        exact (hy_strict h0 hs1 (by omega)).trans_le hz_ico.1
      have hHall_large : Finset.IsKSLarge
          ((Ordinal.omega0.{u}) ^ ((j + 1 : ℕ) : Ordinal.{u})) H_all := by
        have hne : H_all.Nonempty := Finset.insert_nonempty _ _
        have hmin : H_all.min' hne = y 0 := by
          apply le_antisymm
          · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
          · exact (Finset.le_min'_iff _ _).mpr fun z hz ↦ by
              simp only [H_all, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
                true_and] at hz
              rcases hz with rfl | ⟨s, hzs⟩
              · exact le_rfl
              · exact (hy₀_lt_Hseq s z hzs).le
        have herase : H_all.erase (y 0) =
            Finset.univ.biUnion fun s : Fin (l - 1) ↦ H_seq (s.1 + 1) (by omega) := by
          refine Finset.erase_insert fun hmem ↦ ?_
          rcases Finset.mem_biUnion.mp hmem with ⟨s, _, hys⟩
          exact (hy₀_lt_Hseq s (y 0) hys).false
        rw [Nat.cast_succ, Finset.isKSLarge_omega0_opow_succ_iff]
        refine ⟨hne, ?_⟩
        rw [hmin, herase]
        have hy₀_le : y 0 ≤ l - 1 := by omega
        exact Finset.isKSLarge_omega0_opow_mul_iff.mpr
          ⟨fun r : Fin (y 0) ↦ H_seq (r.1 + 1) (by omega),
            fun r x hx ↦ Finset.mem_biUnion.mpr ⟨⟨r.1, by omega⟩, Finset.mem_univ _, hx⟩,
            fun r₁ r₂ hr ↦ hH_blk_lt ⟨r₁.1, by omega⟩ ⟨r₂.1, by omega⟩ (Fin.mk_lt_mk.mpr hr),
            fun r ↦ hH_large (r.1 + 1) (by omega)⟩
      have hHall_hom : IsPairHomogeneous f (insert (y l) H_all) := by
        have h0 : 0 < Y.card := Finset.card_pos.mpr hYne
        have hl_lt : l < Y.card := by dsimp only [l]; omega
        have hy_col : ∀ a b : ℕ, a < Y.card → b < Y.card → a < b → f (y a) (y b) = i_col :=
          fun a b ha hb hab ↦
            (hfbar_decomp (y a) (hy_mem ha) (y b) (hy_mem hb) (hy_strict ha hb hab)).2
        have h_to_yr : ∀ (r : ℕ) (hr : r < l) (u : ℕ), u ∈ H_seq r hr →
            f u (y (r + 1)) = i_col := fun r hr u hu ↦
          hH_color r hr u (Finset.mem_insert_of_mem hu) (y (r + 1)) (Finset.mem_insert_self _ _)
            (Finset.mem_Ico.mp (Finset.mem_inter.mp (hH_sub r hr hu)).2).2
        have h_from_yr : ∀ (r : ℕ) (hr : r < l) (v : ℕ), v ∈ H_seq r hr → y r < v →
            f (y r) v = i_col := fun r hr v hv hlt ↦
          hH_color r hr (y r) (Finset.mem_insert_of_mem (hH_ys r hr)) v
            (Finset.mem_insert_of_mem hv) hlt
        have h_to_ym : ∀ (r : ℕ) (hr : r < l) (m : ℕ) (hm : m < Y.card), r + 1 ≤ m →
            ∀ u ∈ H_seq r hr, f u (y m) = i_col := by
          intro r hr m hm hrm u hu
          rcases eq_or_lt_of_le hrm with rfl | hlt
          · exact h_to_yr r hr u hu
          · have huX := (Finset.mem_inter.mp (hH_sub r hr hu)).1
            have hu_lt := (Finset.mem_Ico.mp (Finset.mem_inter.mp (hH_sub r hr hu)).2).2
            have hr1_lt : r + 1 < Y.card := by omega
            have h1 := h_to_yr r hr u hu
            have h2 := hy_col (r + 1) m hr1_lt hm hlt
            exact (hf_trans u huX (y (r + 1)) (hYX (hy_mem hr1_lt)) (y m) (hYX (hy_mem hm))
              hu_lt (hy_strict hr1_lt hm hlt) (h1.trans h2.symm)).symm.trans h1
        have h_from_ym : ∀ (m : ℕ) (hm : m < Y.card) (r : ℕ) (hr : r < l), m ≤ r →
            ∀ v ∈ H_seq r hr, y m < v → f (y m) v = i_col := by
          intro m hm r hr hmr v hv hmv
          have hv_ico := (Finset.mem_Ico.mp (Finset.mem_inter.mp (hH_sub r hr hv)).2)
          rcases eq_or_lt_of_le hmr with rfl | hlt
          · exact h_from_yr m hr v hv hmv
          · have hvX := (Finset.mem_inter.mp (hH_sub r hr hv)).1
            have hr_lt : r < Y.card := by omega
            rcases eq_or_lt_of_le hv_ico.1 with heq | hrv
            · rw [← heq]; exact hy_col m r hm hr_lt hlt
            · have h1 := hy_col m r hm hr_lt hlt
              have h2 := h_from_yr r hr v hv hrv
              exact (hf_trans (y m) (hYX (hy_mem hm)) (y r) (hYX (hy_mem hr_lt)) v hvX
                (hy_strict hm hr_lt hlt) hrv (h1.trans h2.symm)).symm.trans h1
        refine ⟨i_col, fun a ha b hb hab ↦ ?_⟩
        simp only [H_all, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and] at ha hb
        rcases ha with rfl | rfl | ⟨s₁, has₁⟩
        · rcases hb with rfl | rfl | ⟨s₂, hbs₂⟩
          · exact absurd hab (lt_irrefl _)
          · exact absurd hab (not_lt_of_gt (hy_strict h0 hl_lt (by omega)))
          · have hb_ico := (Finset.mem_inter.mp (hHall_sub (Finset.mem_insert_of_mem
              (Finset.mem_biUnion.mpr ⟨s₂, Finset.mem_univ _, hbs₂⟩)))).2
            exact absurd hab (not_lt_of_gt (Finset.mem_Ico.mp hb_ico).2)
        · rcases hb with rfl | rfl | ⟨s₂, hbs₂⟩
          · exact hy_col 0 l h0 hl_lt (by omega)
          · exact absurd hab (lt_irrefl _)
          · exact h_from_ym 0 h0 (s₂.1 + 1) (by omega) (by omega) b hbs₂ hab
        · rcases hb with rfl | rfl | ⟨s₂, hbs₂⟩
          · exact h_to_ym (s₁.1 + 1) (by omega) l hl_lt (by omega) a has₁
          · exact absurd hab (not_lt_of_gt (hy₀_lt_Hseq s₁ a has₁))
          · rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
            · have haX := (Finset.mem_inter.mp (hH_sub (s₁.1 + 1) (by omega) has₁)).1
              have hbX := (Finset.mem_inter.mp (hH_sub (s₂.1 + 1) (by omega) hbs₂)).1
              have ha_lt := (Finset.mem_Ico.mp
                (Finset.mem_inter.mp (hH_sub (s₁.1 + 1) (by omega) has₁)).2).2
              have hb_ge := (Finset.mem_Ico.mp
                (Finset.mem_inter.mp (hH_sub (s₂.1 + 1) (by omega) hbs₂)).2).1
              have hs1_lt : s₁.1 + 1 + 1 < Y.card := by dsimp only [l] at hl_gt ⊢; omega
              have hs2_lt : s₂.1 + 1 < Y.card := by dsimp only [l] at hl_gt ⊢; omega
              rcases eq_or_lt_of_le (by omega : s₁.1 + 1 + 1 ≤ s₂.1 + 1) with heq | hlt2
              · have hy_eq : y (s₁.1 + 1 + 1) = y (s₂.1 + 1) := congrArg y heq
                rcases eq_or_lt_of_le (hy_eq ▸ hb_ge) with rfl | hlt_b
                · exact h_to_yr (s₁.1 + 1) (by omega) a has₁
                · have h1 := h_to_yr (s₁.1 + 1) (by omega) a has₁
                  have h2 := h_from_yr (s₂.1 + 1) (by omega) b hbs₂ (hy_eq ▸ hlt_b)
                  exact (hf_trans a haX (y (s₁.1 + 1 + 1)) (hYX (hy_mem hs1_lt)) b hbX
                    ha_lt (hy_eq ▸ hlt_b) (h1.trans (hy_eq ▸ h2).symm)).symm.trans h1
              · have hy_lt_b : y (s₁.1 + 1 + 1) < b := (hy_strict hs1_lt hs2_lt hlt2).trans_le hb_ge
                have h1 := h_to_yr (s₁.1 + 1) (by omega) a has₁
                have h2 := h_from_ym (s₁.1 + 1 + 1) hs1_lt (s₂.1 + 1) (by omega) (by omega)
                  b hbs₂ hy_lt_b
                exact (hf_trans a haX (y (s₁.1 + 1 + 1)) (hYX (hy_mem hs1_lt)) b hbX
                  ha_lt hy_lt_b (h1.trans h2.symm)).symm.trans h1
            · exact hH_color (s₁.1 + 1) (by omega) a (Finset.mem_insert_of_mem has₁)
                b (Finset.mem_insert_of_mem hbs₂) hab
            · exact absurd hab (not_lt_of_gt (hH_blk_lt s₂ s₁ hgt b hbs₂ a has₁))
      have hgood_j : Good (y 0) (y l) j :=
        ⟨H_all, hHall_sub, Finset.mem_insert_self _ _, hHall_large, hHall_hom⟩
      have h0 : 0 < Y.card := Finset.card_pos.mpr hYne
      have hl_lt : l < Y.card := by dsimp only [l]; omega
      obtain ⟨hidx_0l, _⟩ := hfbar_decomp (y 0) (hy_mem h0) (y l) (hy_mem hl_lt)
        (hy_strict h0 hl_lt (by omega))
      have hj_eq_pred : j = n - 1 := by
        dsimp only [idxJ] at hidx_0l
        split_ifs at hidx_0l with hex
        · exfalso
          exact (Nat.find_spec hex).2 (hidx_0l ▸ hgood_j)
        · exact hidx_0l.symm
      have hj1_eq_n : j + 1 = n := by omega
      rw [hj1_eq_n] at hHall_large
      refine ⟨H_all, fun z hz ↦ (Finset.mem_inter.mp (hHall_sub hz)).1, hHall_large, ?_⟩
      exact hHall_hom.subset (Finset.subset_insert _ _)

/-- **Explicit $\omega^{nk+3}$-largeness bound for transitive Ramsey's theorem for pairs**
(`cor:trRT-explicit`): for every $n \in \mathbb{N}$ and $k \ge 1$, if $X \subseteq_{\mathrm{fin}}
\mathbb{N}$ is $\omega^{nk + 3}$-large and $8 \le \min X$, then $X$ is
$\trRT^2_k$-$\omega^n$-large. -/
theorem trRT_explicit {n k : ℕ} (hk : 1 ≤ k) {X : Finset ℕ}
    (hmin : ∀ hXne : X.Nonempty, 8 ≤ X.min' hXne)
    (hX : Finset.IsKSLarge
      ((Ordinal.omega0.{u}) ^ ((n * k + 3 : ℕ) : Ordinal.{u})) X) :
    IsTrRT2Large k (Ordinal.omega0.{u} ^ (n : Ordinal.{u})) X := by
  obtain ⟨Y, hYX, hY_sparse, hY_large⟩ :=
    sparsity_simplified (l := 2) (m := n * k) (by decide)
      (fun hXne ↦ le_trans (by decide : 3 * 2 + 2 ≤ 8) (hmin hXne)) hX
  rw [Finset.isKSLarge_add_one_iff (omega0_opow_mul_lt_epsilon0 (n * k) 2)] at hY_large
  obtain ⟨hYne, hY'_mul⟩ := hY_large
  obtain ⟨Z, hZY', hZlt, hZlarge⟩ := Finset.isKSLarge_omega0_opow_mul_iff.mp hY'_mul
  have hZ0ne : (Z 0).Nonempty := isKSLarge_omega0_opow_nonempty (hZlarge 0)
  have hZ1ne : (Z 1).Nonempty := isKSLarge_omega0_opow_nonempty (hZlarge 1)
  have hZ0_min : 8 ≤ (Z 0).min' hZ0ne :=
    (hmin (hYne.mono hYX)).trans (Finset.min'_le X _
      (hYX (Finset.mem_of_mem_erase (hZY' 0 (Finset.min'_mem _ hZ0ne)))))
  have hZ0_max : 8 * (n * k) ≤ (Z 0).max' hZ0ne :=
    max_ge_mul_of_isKSLarge_omega0_opow (by decide : 2 ≤ 8) hZ0ne hZ0_min (hZlarge 0)
  have hZ0_lt_Z1 : ∀ z ∈ Z 1, (Z 0).max' hZ0ne < z := fun z hz ↦
    hZlt 0 1 (by decide) _ (Finset.max'_mem _ hZ0ne) z hz
  let W : Finset ℕ := insert ((Z 0).max' hZ0ne) (Z 1)
  have hWY' : W ⊆ Y.erase (Y.min' hYne) :=
    Finset.insert_subset (hZY' 0 (Finset.max'_mem _ hZ0ne)) (hZY' 1)
  have hWX : W ⊆ X := hWY'.trans ((Finset.erase_subset _ _).trans hYX)
  have hWne : W.Nonempty := Finset.insert_nonempty _ _
  have hW_min_eq : W.min' hWne = (Z 0).max' hZ0ne := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    · exact (Finset.le_min'_iff _ _).mpr fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact le_rfl
        · exact (hZ0_lt_Z1 z hz1).le
  have hW_erase : W.erase ((Z 0).max' hZ0ne) = Z 1 :=
    Finset.erase_insert fun hmem ↦ (hZ0_lt_Z1 _ hmem).false
  have hW_min : k * n ≤ W.min' hWne := by
    rw [hW_min_eq]
    nlinarith
  have hW_succ : Finset.IsKSLarge
      ((Ordinal.omega0.{u}) ^ ((k * n : ℕ) : Ordinal.{u}) + 1) W := by
    rw [Finset.isKSLarge_add_one_iff
      (Ordinal.omega0_opow_lt_epsilon0
        ((Ordinal.natCast_lt_omega0 (k * n)).trans (Ordinal.omega0_lt_epsilon 0)))]
    refine ⟨hWne, ?_⟩
    rw [hW_min_eq, hW_erase, Nat.mul_comm k n]
    exact hZlarge 1
  have hW_sparse : IsFunSparse
      (fun x ↦ (k * n) ^ ramseyNumber (k * n) (2 * x + 2)) W := by
    have hsp := omega2_mul_three_sparsity (hY_sparse.subset fun z hz ↦
      Finset.mem_of_mem_erase (hWY' hz))
      (fun hne ↦ le_trans (by decide : 7 ≤ 8)
        ((hmin (hne.mono hWX)).trans (Finset.min'_le X _ (hWX (Finset.min'_mem _ hne)))))
    refine hsp.mono fun x hx ↦ ?_
    have hx_ge8 : 8 ≤ x :=
      (hmin (hYne.mono hYX)).trans (Finset.min'_le X x (hWX hx))
    have hle_x : k * n ≤ x := hW_min.trans (Finset.min'_le _ x hx)
    rcases Nat.eq_zero_or_pos (k * n) with hkn0 | hkn_pos
    · rw [hkn0]
      rcases Nat.eq_zero_or_pos (ramseyNumber 0 (2 * x + 2)) with hr0 | hr_pos
      · rw [hr0, pow_zero]; exact Nat.one_le_pow _ _ (by omega)
      · rw [zero_pow hr_pos.ne']; exact Nat.zero_le _
    · calc (k * n) ^ ramseyNumber (k * n) (2 * x + 2)
          ≤ x ^ ramseyNumber (k * n) (2 * x + 2) := Nat.pow_le_pow_left hle_x _
        _ ≤ x ^ ramseyNumber x (2 * x + 2) :=
            Nat.pow_le_pow_right (by omega : 0 < x)
              (ramseyNumber_mono hkn_pos hle_x le_rfl)
  exact (trRT_nk_large hk hW_sparse hW_succ).mono_subset hWX

/-- **Explicit $\omega^{2n+3}$-largeness bound for the ascending/descending sequence principle**
(`cor:ads-2n+3-large`): for every $n \in \mathbb{N}$, if $X \subseteq_{\mathrm{fin}} \mathbb{N}$
is $\omega^{2n + 3}$-large and $9 \le \min X$, then $X$ is $\ADS$-$\omega^n$-large. -/
theorem ads_2n_add_three_large {n : ℕ} {X : Finset ℕ}
    (hmin : ∀ hXne : X.Nonempty, 9 ≤ X.min' hXne)
    (hX : Finset.IsKSLarge
      ((Ordinal.omega0.{u}) ^ ((2 * n + 3 : ℕ) : Ordinal.{u})) X) :
    IsADSLarge (Ordinal.omega0.{u} ^ (n : Ordinal.{u})) X := by
  rw [Nat.mul_comm 2 n] at hX
  exact trRT_explicit (by decide : 1 ≤ 2)
    (fun hXne ↦ le_trans (by decide : 8 ≤ 9) (hmin hXne)) hX

end TransitiveRamseyBounds

/-! ### 3. Tight Bounds for Ramsey's Theorem for Pairs (`thm:rt22-largeness-revisited` &
`thm:rt22-tight-bound`) -/

section TightPairRamseyBounds

/-- **Hybrid sparsity/largeness bound for Ramsey's theorem for pairs**
(`thm:rt22-largeness-revisited`): for every $n, k \ge 1$, if $X \subseteq_{\mathrm{fin}}
\mathbb{N}$ is $\omega^{kn} \cdot 4$-large and $(x \mapsto x^{R_x(2x + 2)})$-sparse with
$kn \le \min X$, then $X$ is $\RT^2_k$-$\omega^n$-large. -/
theorem rt22_largeness_revisited {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {X : Finset ℕ}
    (hmin : ∀ hXne : X.Nonempty, k * n ≤ X.min' hXne)
    (hsparse : IsFunSparse (fun x ↦ x ^ ramseyNumber x (2 * x + 2)) X)
    (hX : Finset.IsKSLarge
      ((Ordinal.omega0.{u}) ^ ((k * n : ℕ) : Ordinal.{u}) * (Nat.cast 4 : Ordinal.{u})) X) :
    IsRT2Large k (Ordinal.omega0.{u} ^ (n : Ordinal.{u})) X := by
  have hXne : X.Nonempty := isKSLarge_omega0_opow_mul_nonempty (by decide : 1 ≤ 4) hX
  have hmin_kn : k * n ≤ X.min' hXne := hmin hXne
  have hkn_pos : 1 ≤ k * n := Nat.mul_pos hk hn
  have hsparse_em : IsFunSparse (fun x ↦ x ^ ramseyNumber x (2 * x)) X := by
    refine hsparse.mono fun x hx ↦ ?_
    have hx_pos : 1 ≤ x := hkn_pos.trans (hmin_kn.trans (Finset.min'_le X x hx))
    exact Nat.pow_le_pow_right hx_pos
      (ramseyNumber_mono hx_pos le_rfl (by omega : 2 * x ≤ 2 * x + 2))
  intro f
  obtain ⟨Y, hYX, hY_large, hY_fal⟩ :=
    em_k_large_three hsparse_em hX hXne
      (fun x y ↦ Fin.castLE (by nlinarith : k ≤ X.min' hXne) (f x y))
  have hY_fal_f : IsFinsetFallowOn f Y := by
    intro x hx y hy z hz hxy hyz
    rcases hY_fal x hx y hy z hz hxy hyz with h1 | h2
    · exact Or.inl (Fin.castLE_injective (by nlinarith) h1)
    · exact Or.inr (Fin.castLE_injective (by nlinarith) h2)
  have hY_sparse : IsFunSparse
      (fun x ↦ (k * n) ^ ramseyNumber (k * n) (2 * x + 2)) Y := by
    refine (hsparse.subset hYX).mono fun x hx ↦ ?_
    have hx_ge : k * n ≤ x := hmin_kn.trans (Finset.min'_le X x (hYX hx))
    calc (k * n) ^ ramseyNumber (k * n) (2 * x + 2)
        ≤ x ^ ramseyNumber (k * n) (2 * x + 2) := Nat.pow_le_pow_left hx_ge _
      _ ≤ x ^ ramseyNumber x (2 * x + 2) :=
          Nat.pow_le_pow_right (by omega : 1 ≤ x)
            (ramseyNumber_mono (by omega : 1 ≤ k * n) hx_ge le_rfl)
  obtain ⟨Z, hZY, hZ_large, hZ_hom⟩ :=
    trRT_nk_large hk hY_sparse hY_large f hY_fal_f.isFinsetTransitiveOn
  exact ⟨Z, hZY.trans hYX, hZ_large, hZ_hom⟩

/-- **Main Theorem (`thm:rt22-tight-bound`)**:
For every $n, k \ge 1$, if $X \subseteq_{\mathrm{fin}} \mathbb{N}$ is $\omega^{kn + 3}$-large and
$17 \le \min X$, then $X$ is $\RT^2_k$-$\omega^n$-large. -/
theorem rt22_tight_bound {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {X : Finset ℕ}
    (hmin : ∀ hXne : X.Nonempty, 17 ≤ X.min' hXne)
    (hX : Finset.IsKSLarge
      ((Ordinal.omega0.{u}) ^ ((k * n + 3 : ℕ) : Ordinal.{u})) X) :
    IsRT2Large k (Ordinal.omega0.{u} ^ (n : Ordinal.{u})) X := by
  obtain ⟨Y, hYX, hY_sparse, hY_large⟩ :=
    sparsity_simplified (l := 5) (m := k * n) (by decide)
      (fun hXne ↦ le_trans (by decide : 3 * 5 + 2 ≤ 17) (hmin hXne)) hX
  rw [Finset.isKSLarge_add_one_iff (omega0_opow_mul_lt_epsilon0 (k * n) 5)] at hY_large
  obtain ⟨hYne, hY'_mul⟩ := hY_large
  obtain ⟨Z, hZY', hZlt, hZlarge⟩ := Finset.isKSLarge_omega0_opow_mul_iff.mp hY'_mul
  have hZ0ne : (Z 0).Nonempty := isKSLarge_omega0_opow_nonempty (hZlarge 0)
  have hZ0_min : 17 ≤ (Z 0).min' hZ0ne :=
    (hmin (hYne.mono hYX)).trans (Finset.min'_le X _
      (hYX (Finset.mem_of_mem_erase (hZY' 0 (Finset.min'_mem _ hZ0ne)))))
  have hZ0_max : 17 * (k * n) ≤ (Z 0).max' hZ0ne :=
    max_ge_mul_of_isKSLarge_omega0_opow (by decide : 2 ≤ 17) hZ0ne hZ0_min (hZlarge 0)
  let X₁ : Finset ℕ := Finset.univ.biUnion fun s : Fin 4 ↦ Z ⟨s.1 + 1, by omega⟩
  have hX₁_Y' : X₁ ⊆ Y.erase (Y.min' hYne) := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨s, _, hzs⟩
    exact hZY' ⟨s.1 + 1, by omega⟩ hzs
  have hX₁_X : X₁ ⊆ X := fun z hz ↦ hYX (Finset.mem_of_mem_erase (hX₁_Y' hz))
  have hX₁_min : ∀ hX₁ne : X₁.Nonempty, k * n ≤ X₁.min' hX₁ne := by
    intro hX₁ne
    rcases Finset.mem_biUnion.mp (Finset.min'_mem X₁ hX₁ne) with ⟨s, _, hms⟩
    have hlt := hZlt ⟨0, by decide⟩ ⟨s.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      _ (Finset.max'_mem _ hZ0ne) _ hms
    nlinarith
  have hX₁_large : Finset.IsKSLarge
      ((Ordinal.omega0.{u}) ^ ((k * n : ℕ) : Ordinal.{u}) * (Nat.cast 4 : Ordinal.{u})) X₁ := by
    refine Finset.isKSLarge_omega0_opow_mul_iff.mpr
      ⟨fun s : Fin 4 ↦ Z ⟨s.1 + 1, by omega⟩,
        fun s x hx ↦ Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, hx⟩,
        fun s₁ s₂ hs ↦ hZlt _ _ (Fin.mk_lt_mk.mpr (by omega)),
        fun s ↦ hZlarge _⟩
  have hX₁_sparse : IsFunSparse (fun x ↦ x ^ ramseyNumber x (2 * x + 2)) X₁ :=
    omega2_mul_three_sparsity (hY_sparse.subset fun z hz ↦ Finset.mem_of_mem_erase (hX₁_Y' hz))
      (fun hne ↦ le_trans (by decide : 7 ≤ 17)
        ((hmin (hne.mono hX₁_X)).trans (Finset.min'_le X _ (hX₁_X (Finset.min'_mem _ hne)))))
  exact (rt22_largeness_revisited hn hk hX₁_min hX₁_sparse hX₁_large).mono_subset hX₁_X

end TightPairRamseyBounds

end Papers.arxiv_2602_08778
