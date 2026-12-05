module

public import Papers.arxiv_2602_08778.GroupingPrinciple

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
# Fallow Erdős–Moser Largeness Bounds (`arxiv-2602.08778`)

Formalization under standard Lean axioms of the hybrid sparsity/largeness Fallow Erdős–Moser
proposition (`prop:em-k-large`) and the explicit $\omega^{n+3}$-largeness corollary
(`cor:em-n+3-large`) from Subsection 3.6 of
Quentin Le Houérou and Ludovic Patey, *Partition theorems for Ketonen–Solovay largeness:
Hardy-like version* (`arXiv:2602.08778`).
-/

@[expose] public section

namespace Papers.arxiv_2602_08778

universe u

/-! ### 3. Fallow Erdős–Moser Largeness Bounds (`prop:em-k-large` & `cor:em-n+3-large`) -/

section FallowErdosMoserBounds

private lemma omega0_opow_mul_lt_eps (n k : ℕ) :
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

private lemma cnfSeparated_omega0_opow_mul_same (n a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Ordinal.CNFSeparated
      ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast a : Ordinal.{u}))
      ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast b : Ordinal.{u})) := by
  refine Or.inr (Or.inr fun e₁ he₁ e₂ he₂ ↦ ?_)
  rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ (by omega : a ≠ 0),
    Finset.mem_singleton] at he₁
  rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ (by omega : b ≠ 0),
    Finset.mem_singleton] at he₂
  subst he₁; subst he₂; exact le_rfl

private lemma block_of_omega0_opow_mul_split {n a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {X : Finset ℕ} (hX_pos : ∀ x ∈ X, 0 < x)
    (hX : Finset.IsKSLarge
      ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast (a + b) : Ordinal.{u})) X) :
    ∃ A B : Finset ℕ, A ⊆ X ∧ B ⊆ X ∧ Finset.StrictBlockLT A B ∧
      Finset.IsKSLarge
        ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast a : Ordinal.{u})) A ∧
      Finset.IsKSLarge
        ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast b : Ordinal.{u})) B := by
  have hsep := cnfSeparated_omega0_opow_mul_same.{u} n a b ha hb
  rw [Nat.cast_add, mul_add, Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep] at hX
  exact splitting_property (omega0_opow_mul_lt_eps n a) (omega0_opow_mul_lt_eps n b) hX_pos hX

private lemma two_mul_le_two_pow (m : ℕ) : 2 * m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [pow_succ]
    rcases m with _ | m
    · omega
    · have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega

private lemma mul_ramsey_le_pow {x : ℕ} (hx : 2 ≤ x) :
    x * ramseyNumber x (2 * x) ≤ x ^ ramseyNumber x (2 * x) := by
  have hR : 2 ≤ ramseyNumber x (2 * x) := two_le_ramseyNumber (by omega : 2 ≤ 2 * x)
  have hR_eq : ramseyNumber x (2 * x) = 1 + (ramseyNumber x (2 * x) - 1) := by omega
  calc x * ramseyNumber x (2 * x)
      ≤ x * 2 ^ (ramseyNumber x (2 * x) - 1) :=
        Nat.mul_le_mul_left x (by
          have := two_mul_le_two_pow (ramseyNumber x (2 * x) - 1)
          omega)
    _ ≤ x * x ^ (ramseyNumber x (2 * x) - 1) :=
        Nat.mul_le_mul_left x (Nat.pow_le_pow_left hx _)
    _ = x ^ (1 + (ramseyNumber x (2 * x) - 1)) := by rw [pow_add, pow_one]
    _ = x ^ ramseyNumber x (2 * x) := by rw [← hR_eq]

private lemma mul_pow_le_pow_ramsey {k x : ℕ} (hk : 2 ≤ k) (hx : 2 ≤ x) :
    x * k ^ x ≤ k ^ ramseyNumber k (2 * x) := by
  have h2x3 : 3 ≤ 2 * x := by omega
  have hR_gt : 2 * (2 * x - 1) < ramseyNumber k (2 * x) := two_mul_pred_lt_ramseyNumber hk h2x3
  have h2x_le : 2 * x ≤ ramseyNumber k (2 * x) := by omega
  calc x * k ^ x ≤ k ^ x * k ^ x :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hk x))
    _ = k ^ (x + x) := (pow_add k x x).symm
    _ ≤ k ^ ramseyNumber k (2 * x) := Nat.pow_le_pow_right (by omega) (by omega)

private lemma ramseyNumber_two_le (k : ℕ) : ramseyNumber k 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (ramseyNumber_zero_colors 2).le
  · rw [ramseyNumber_le_iff hk]
    intro f
    refine ⟨Finset.range 2, Finset.Subset.rfl, Finset.card_range 2, f 0 1, ?_⟩
    intro x hx y hy hxy
    rw [Finset.mem_range] at hx hy
    have hx0 : x = 0 := by omega
    have hy1 : y = 1 := by omega
    subst hx0; subst hy1; rfl

/-- **Mutual induction for Fallow Erdős–Moser bounds** (`prop:em-k-large`(1) and (2)):
for every $n \ge 0$ and every $(x \mapsto x^{R_x(2x)})$-sparse finite set $X$:
(1) if $X$ is $\omega^n + 1$-large with $2 \le \min X$, then $X$ is $\fEM$-$\omega^n$-large;
(2) if $X$ is $\omega^n \cdot R_k(2d)$-large with $k^{R_k(2d)} \le \min X$, then $X$ is
$\fEM_k$-$(\omega^n \cdot d)$-large. -/
theorem em_k_large_one_and_two (n : ℕ) :
    (∀ {X : Finset ℕ},
      IsFunSparse (fun x ↦ x ^ ramseyNumber x (2 * x)) X →
      (∀ hXne : X.Nonempty, 2 ≤ X.min' hXne) →
      Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) + 1) X →
      IsFEMDiagLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) X) ∧
    (∀ {k d : ℕ} {X : Finset ℕ},
      IsFunSparse (fun x ↦ x ^ ramseyNumber x (2 * x)) X →
      (∀ hXne : X.Nonempty, k ^ ramseyNumber k (2 * d) ≤ X.min' hXne) →
      Finset.IsKSLarge
        ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) *
          (Nat.cast (ramseyNumber k (2 * d)) : Ordinal.{u})) X →
      IsFEMLarge k ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast d : Ordinal.{u})) X) := by
  induction n with
  | zero =>
    constructor
    · intro X _ _ hX hXne f
      refine ⟨{X.min' hXne}, Finset.singleton_subset_iff.mpr (Finset.min'_mem X hXne), ?_, ?_⟩
      · rw [Nat.cast_zero, Ordinal.opow_zero, ← Nat.cast_one, Finset.isKSLarge_natCast_iff]
        simp
      · intro x hx y hy z hz hxy hyz
        rw [Finset.mem_singleton] at hx hy; omega
    · intro k d X _ _ hX f
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have hR0 : ramseyNumber 0 (2 * d) = 2 := ramseyNumber_zero_colors (2 * d)
        rw [Nat.cast_zero, Ordinal.opow_zero, one_mul, hR0, Finset.isKSLarge_natCast_iff] at hX
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
        exact Fin.elim0 (f x x)
      · rcases Nat.eq_zero_or_pos d with rfl | hd
        · exact ⟨∅, Finset.empty_subset X, by simp [Finset.isKSLarge_zero],
            fun x hx ↦ (Finset.notMem_empty x hx).elim⟩
        · rw [Nat.cast_zero, Ordinal.opow_zero, one_mul, Finset.isKSLarge_natCast_iff] at hX
          obtain ⟨H', hH'X, _, hhom⟩ := exists_homogeneous_of_ramseyNumber_le hX f
          obtain ⟨H₀, hH₀sub, hH₀card⟩ :=
            Finset.exists_subset_card_eq (by omega : d ≤ H'.card)
          refine ⟨H₀, hH₀sub.trans hH'X, ?_, (hhom.subset hH₀sub).isFinsetFallowOn⟩
          rw [Nat.cast_zero, Ordinal.opow_zero, one_mul, Finset.isKSLarge_natCast_iff]
          omega
  | succ n ih =>
    have h1_succ : ∀ {X : Finset ℕ},
        IsFunSparse (fun x ↦ x ^ ramseyNumber x (2 * x)) X →
        (∀ hXne : X.Nonempty, 2 ≤ X.min' hXne) →
        Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ ((n + 1 : ℕ) : Ordinal.{u}) + 1) X →
        IsFEMDiagLarge ((Ordinal.omega0.{u}) ^ ((n + 1 : ℕ) : Ordinal.{u})) X := by
      intro X hsparse hmin hX hXne f
      let x₀ : ℕ := X.min' hXne
      have hx₀2 : 2 ≤ x₀ := hmin hXne
      rw [Finset.isKSLarge_add_one_iff
        (Ordinal.omega0_opow_lt_epsilon0
          ((Ordinal.natCast_lt_omega0 (n + 1)).trans (Ordinal.omega0_lt_epsilon 0)))] at hX
      obtain ⟨_, hX'_omega⟩ := hX
      rw [Nat.cast_succ, Finset.isKSLarge_omega0_opow_succ_iff] at hX'_omega
      obtain ⟨hX'ne, hX'_large⟩ := hX'_omega
      let x₁ : ℕ := (X.erase x₀).min' hX'ne
      change Finset.IsKSLarge
        ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast x₁ : Ordinal.{u}))
        ((X.erase x₀).erase x₁) at hX'_large
      have hx₀_lt_x₁ : x₀ < x₁ :=
        lt_of_le_of_ne (Finset.min'_le X x₁ (Finset.mem_of_mem_erase (Finset.min'_mem _ hX'ne)))
          (Ne.symm (Finset.ne_of_mem_erase (Finset.min'_mem _ hX'ne)))
      have hx₁_ge : x₀ ^ ramseyNumber x₀ (2 * x₀) < x₁ :=
        hsparse x₀ (Finset.min'_mem X hXne) x₁ (Finset.mem_of_mem_erase (Finset.min'_mem _ hX'ne))
          hx₀_lt_x₁
      have hX'_pos : ∀ z ∈ X.erase x₀, 0 < z := fun z hz ↦ by
        have hlt : x₀ < z := lt_of_le_of_ne
          (Finset.min'_le X z (Finset.mem_of_mem_erase hz))
          (Ne.symm (Finset.ne_of_mem_erase hz))
        omega
      let R₀ : ℕ := ramseyNumber x₀ (2 * x₀)
      have hx₁_ge_mul : x₀ * R₀ ≤ x₁ :=
        (mul_ramsey_le_pow hx₀2).trans hx₁_ge.le
      have hR₀_pos : 1 ≤ R₀ := le_trans (by omega) (two_le_ramseyNumber (by omega : 2 ≤ 2 * x₀))
      have hX'_split : Finset.IsKSLarge
          ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) *
            (Nat.cast (x₀ * R₀) : Ordinal.{u})) (X.erase x₀) := by
        rcases eq_or_ne (x₁ - x₀ * R₀) 0 with hd0 | hd_pos
        · have heq : x₁ = x₀ * R₀ := by have := hx₁_ge_mul; omega
          rw [← heq]
          exact hX'_large.mono_subset (omega0_opow_mul_lt_eps n x₁) (Finset.erase_subset _ _)
        · have heq : x₁ = x₀ * R₀ + (x₁ - x₀ * R₀) := by have := hx₁_ge_mul; omega
          rw [heq] at hX'_large
          obtain ⟨P₀, _, hP₀_sub, _, _, hP₀_large, _⟩ :=
            block_of_omega0_opow_mul_split (n := n) (Nat.mul_pos (by omega : 0 < x₀) hR₀_pos)
              (by omega : 1 ≤ x₁ - x₀ * R₀) (fun z hz ↦ hX'_pos z (Finset.mem_of_mem_erase hz))
              hX'_large
          exact hP₀_large.mono_subset (omega0_opow_mul_lt_eps n (x₀ * R₀))
            (hP₀_sub.trans (Finset.erase_subset _ _))
      have hx₀R₀ : x₀ * R₀ = R₀ * x₀ := by ring
      rw [hx₀R₀] at hX'_split
      obtain ⟨Y, hYX', c₀, hY_large, hY_col⟩ :=
        pigeonhole_principle_enhanced_one hR₀_pos (by omega : 1 ≤ x₀) hX'_split (fun y ↦ f x₀ y)
      have hY_min : ∀ hYne : Y.Nonempty, x₀ ^ R₀ ≤ Y.min' hYne := by
        intro hYne
        have hmemX' := hYX' (Finset.min'_mem Y hYne)
        exact hx₁_ge.le.trans (Finset.min'_le (X.erase x₀) _ hmemX')
      obtain ⟨Z, hZY, hZ_large, hZ_fal⟩ :=
        ih.2 (hsparse.subset (hYX'.trans (Finset.erase_subset _ _)))
          hY_min hY_large f
      have hx₀_lt_Z : ∀ z ∈ Z, x₀ < z := fun z hz ↦
        lt_of_le_of_ne (Finset.min'_le X z (Finset.mem_of_mem_erase (hYX' (hZY hz))))
          (Ne.symm (Finset.ne_of_mem_erase (hYX' (hZY hz))))
      refine ⟨insert x₀ Z, ?_, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzZ
        · exact Finset.min'_mem X hXne
        · exact Finset.mem_of_mem_erase (hYX' (hZY hzZ))
      · rw [Nat.cast_succ, Finset.isKSLarge_omega0_opow_succ_iff]
        have hWne : (insert x₀ Z).Nonempty := Finset.insert_nonempty _ _
        have hW_min : (insert x₀ Z).min' hWne = x₀ := by
          apply le_antisymm
          · exact Finset.min'_le _ x₀ (Finset.mem_insert_self _ _)
          · exact (Finset.le_min'_iff _ _).mpr fun z hz ↦ by
              rcases Finset.mem_insert.mp hz with rfl | hzZ
              · exact le_rfl
              · exact (hx₀_lt_Z z hzZ).le
        have hW_erase : (insert x₀ Z).erase x₀ = Z :=
          Finset.erase_insert fun hmem ↦ (hx₀_lt_Z x₀ hmem).false
        refine ⟨hWne, ?_⟩
        rw [hW_min, hW_erase]
        exact hZ_large
      · intro x hx y hy z hz hxy hyz
        rcases Finset.mem_insert.mp hx with rfl | hxZ
        · rcases Finset.mem_insert.mp hy with rfl | hyZ
          · exact absurd hxy (lt_irrefl _)
          · rcases Finset.mem_insert.mp hz with rfl | hzZ
            · exact absurd hyz (lt_asymm (hx₀_lt_Z y hyZ))
            · exact Or.inl ((hY_col z (hZY hzZ)).trans (hY_col y (hZY hyZ)).symm)
        · rcases Finset.mem_insert.mp hy with rfl | hyZ
          · exact absurd hxy (not_lt_of_gt (hx₀_lt_Z x hxZ))
          · rcases Finset.mem_insert.mp hz with rfl | hzZ
            · exact absurd hyz (not_lt_of_gt (hx₀_lt_Z y hyZ))
            · exact hZ_fal x hxZ y hyZ z hzZ hxy hyz
    refine ⟨h1_succ, ?_⟩
    intro k d X hsparse hmin hX
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · intro f
      have hR0 : ramseyNumber 0 (2 * d) = 2 := ramseyNumber_zero_colors (2 * d)
      rw [hR0] at hX
      obtain ⟨x, hx⟩ := isKSLarge_omega0_opow_mul_nonempty (by omega : 1 ≤ 2) hX
      exact Fin.elim0 (f x x)
    · rcases eq_or_lt_of_le (by omega : 1 ≤ k) with rfl | hk2
      · intro f
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · exact ⟨∅, Finset.empty_subset X, by simp [Finset.isKSLarge_zero],
            fun x hx ↦ (Finset.notMem_empty x hx).elim⟩
        · rw [ramseyNumber_one_color] at hX
          have hX_pos : ∀ x ∈ X, 0 < x := fun x hx ↦ by
            have hne : X.Nonempty := isKSLarge_omega0_opow_mul_nonempty (by omega : 1 ≤ 2 * d) hX
            have h1 : 1 ≤ X.min' hne := by simpa using hmin hne
            exact lt_of_lt_of_le Nat.zero_lt_one (h1.trans (Finset.min'_le X x hx))
          have heq : 2 * d = d + (2 * d - d) := by omega
          rw [heq] at hX
          obtain ⟨P₀, _, hP₀_sub, _, _, hP₀_large, _⟩ :=
            block_of_omega0_opow_mul_split (n := n + 1) hd (by omega : 1 ≤ 2 * d - d) hX_pos hX
          exact ⟨P₀, hP₀_sub,
            hP₀_large.mono_subset (omega0_opow_mul_lt_eps (n + 1) d) Finset.Subset.rfl,
            fun x _ y _ z _ _ _ ↦ Or.inl (Subsingleton.elim _ _)⟩
      · intro f
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · exact ⟨∅, Finset.empty_subset X, by simp [Finset.isKSLarge_zero],
            fun x hx ↦ (Finset.notMem_empty x hx).elim⟩
        · have hk_ge2 : 2 ≤ k := by omega
          have hmin2 : ∀ hXne : X.Nonempty, 2 ≤ X.min' hXne := fun hXne ↦
            calc 2 ≤ 2 ^ 2 := by norm_num
              _ ≤ k ^ 2 := Nat.pow_le_pow_left hk_ge2 2
              _ ≤ k ^ ramseyNumber k (2 * d) :=
                  Nat.pow_le_pow_right hk (two_le_ramseyNumber (by omega : 2 ≤ 2 * d))
              _ ≤ X.min' hXne := hmin hXne
          have hXne : X.Nonempty :=
            isKSLarge_omega0_opow_mul_nonempty
              (le_trans (by omega : 1 ≤ 2) (two_le_ramseyNumber (k := k) (by omega : 2 ≤ 2 * d)))
              hX
          have hk_le_X : k ≤ X.min' hXne :=
            calc k = k ^ 1 := (pow_one k).symm
              _ ≤ k ^ ramseyNumber k (2 * d) :=
                  Nat.pow_le_pow_right hk (le_trans (by omega)
                    (two_le_ramseyNumber (k := k) (by omega : 2 ≤ 2 * d)))
              _ ≤ X.min' hXne := hmin hXne
          have hxk_sparse : IsFunSparse (fun x ↦ x * k ^ x) X := by
            refine hsparse.mono fun x hx ↦ ?_
            have hx2 : 2 ≤ x := (hmin2 hXne).trans (Finset.min'_le X x hx)
            calc x * k ^ x ≤ k ^ ramseyNumber k (2 * x) := mul_pow_le_pow_ramsey hk2 hx2
              _ ≤ x ^ ramseyNumber k (2 * x) :=
                  Nat.pow_le_pow_left (hk_le_X.trans (Finset.min'_le X x hx)) _
              _ ≤ x ^ ramseyNumber x (2 * x) :=
                  Nat.pow_le_pow_right (by omega : 1 ≤ x)
                    (ramseyNumber_mono (by omega : 1 ≤ k)
                      (hk_le_X.trans (Finset.min'_le X x hx)) (by omega : 2 * x ≤ 2 * x))
          obtain ⟨Z, c, hZ_sub, hZ_lt, hZ_large, hZ_col⟩ :=
            new_stabilize_bounds_optimal hk hmin hxk_sparse hX f
          have hW_ex : ∀ i : Fin d, ∃ W ⊆ Z i,
              Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ ((n + 1 : ℕ) : Ordinal.{u})) W ∧
              IsFinsetFallowOn f W := by
            intro i
            have hZine : (Z i).Nonempty := by
              have hZi_succ := hZ_large i
              rw [Finset.isKSLarge_add_one_iff
                (Ordinal.omega0_opow_lt_epsilon0
                  ((Ordinal.natCast_lt_omega0 (n + 1)).trans (Ordinal.omega0_lt_epsilon 0)))]
                at hZi_succ
              exact hZi_succ.1
            have hZimin : 2 ≤ (Z i).min' hZine :=
              (hmin2 hXne).trans (Finset.min'_le X _ (hZ_sub i (Finset.min'_mem _ _)))
            have hZ_min_ge : k ≤ (Z i).min' hZine :=
              hk_le_X.trans (Finset.min'_le X _ (hZ_sub i (Finset.min'_mem _ _)))
            obtain ⟨W, hWZ, hW_l, hW_f⟩ :=
              h1_succ (hsparse.subset (hZ_sub i)) (fun _ ↦ hZimin) (hZ_large i) hZine
                (fun x y ↦ Fin.castLE hZ_min_ge (f x y))
            refine ⟨W, hWZ, hW_l, fun x hx y hy z hz hxy hyz ↦ ?_⟩
            rcases hW_f x hx y hy z hz hxy hyz with h1 | h2
            · exact Or.inl (Fin.castLE_injective hZ_min_ge h1)
            · exact Or.inr (Fin.castLE_injective hZ_min_ge h2)
          choose W hW_sub hW_large hW_fal using hW_ex
          refine ⟨Finset.univ.biUnion W, ?_, ?_, ?_⟩
          · intro x hx
            rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
            exact hZ_sub i (hW_sub i hxi)
          · refine Finset.isKSLarge_omega0_opow_mul_iff.mpr ⟨W, ?_, ?_, hW_large⟩
            · intro i; exact Finset.subset_biUnion_of_mem W (Finset.mem_univ i)
            · intro i₁ i₂ hi x hx y hy
              exact hZ_lt i₁ i₂ hi x (hW_sub i₁ hx) y (hW_sub i₂ hy)
          · intro x hx y hy z hz hxy hyz
            rcases Finset.mem_biUnion.mp hx with ⟨ix, _, hxW⟩
            rcases Finset.mem_biUnion.mp hy with ⟨iy, _, hyW⟩
            rcases Finset.mem_biUnion.mp hz with ⟨iz, _, hzW⟩
            have hixy : ix ≤ iy := by
              by_contra hlt
              exact lt_asymm hxy (hZ_lt iy ix (not_le.mp hlt) y (hW_sub iy hyW) x (hW_sub ix hxW))
            have hiyz : iy ≤ iz := by
              by_contra hlt
              exact lt_asymm hyz (hZ_lt iz iy (not_le.mp hlt) z (hW_sub iz hzW) y (hW_sub iy hyW))
            rcases eq_or_lt_of_le hixy with rfl | hlt1
            · rcases eq_or_lt_of_le hiyz with rfl | hlt2
              · exact hW_fal ix x hxW y hyW z hzW hxy hyz
              · have h1 := hZ_col ix iz hlt2 x (hW_sub ix hxW) z (hW_sub iz hzW)
                have h2 := hZ_col ix iz hlt2 y (hW_sub ix hyW) z (hW_sub iz hzW)
                exact Or.inr (h1.trans h2.symm)
            · have h1 := hZ_col ix iz (lt_of_lt_of_le hlt1 hiyz) x (hW_sub ix hxW) z (hW_sub iz hzW)
              have h2 := hZ_col ix iy hlt1 x (hW_sub ix hxW) y (hW_sub iy hyW)
              exact Or.inl (h1.trans h2.symm)

/-- **Fallow Erdős–Moser hybrid bound, part (1)** (`prop:em-k-large`(1)):
for $n \ge 0$, if $X$ is $(x \mapsto x^{R_x(2x)})$-sparse and $\omega^n + 1$-large with
$2 \le \min X$, then $X$ is $\fEM$-$\omega^n$-large. -/
theorem em_k_large_one {n : ℕ} {X : Finset ℕ}
    (hsparse : IsFunSparse (fun x ↦ x ^ ramseyNumber x (2 * x)) X)
    (hmin : ∀ hXne : X.Nonempty, 2 ≤ X.min' hXne)
    (hX : Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) + 1) X) :
    IsFEMDiagLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) X :=
  (em_k_large_one_and_two n).1 hsparse hmin hX

/-- **Fallow Erdős–Moser hybrid bound, part (2)** (`prop:em-k-large`(2)):
for $n \ge 0$ and $k, d \in \mathbb{N}$, if $X$ is $(x \mapsto x^{R_x(2x)})$-sparse and
$\omega^n \cdot R_k(2d)$-large with $k^{R_k(2d)} \le \min X$, then $X$ is
$\fEM_k$-$(\omega^n \cdot d)$-large. -/
theorem em_k_large_two {n k d : ℕ} {X : Finset ℕ}
    (hsparse : IsFunSparse (fun x ↦ x ^ ramseyNumber x (2 * x)) X)
    (hmin : ∀ hXne : X.Nonempty, k ^ ramseyNumber k (2 * d) ≤ X.min' hXne)
    (hX : Finset.IsKSLarge
      ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) *
        (Nat.cast (ramseyNumber k (2 * d)) : Ordinal.{u})) X) :
    IsFEMLarge k ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast d : Ordinal.{u})) X :=
  (em_k_large_one_and_two n).2 hsparse hmin hX

/-- **Fallow Erdős–Moser hybrid bound, part (3)** (`prop:em-k-large`(3)):
for $n \ge 0$, if $X$ is $(x \mapsto x^{R_x(2x)})$-sparse and $\omega^n \cdot 4$-large, then $X$
is $\fEM$-$(\omega^n + 1)$-large. -/
theorem em_k_large_three {n : ℕ} {X : Finset ℕ}
    (hsparse : IsFunSparse (fun x ↦ x ^ ramseyNumber x (2 * x)) X)
    (hX : Finset.IsKSLarge
      ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast 4 : Ordinal.{u})) X) :
    IsFEMDiagLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) + 1) X := by
  intro hXne f
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [Nat.cast_zero, Ordinal.opow_zero, one_mul, Finset.isKSLarge_natCast_iff] at hX
    obtain ⟨H, hHX, hHcard⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ X.card)
    refine ⟨H, hHX, ?_, fun x hx y hy z hz hxy hyz ↦ ?_⟩
    · rw [Nat.cast_zero, Ordinal.opow_zero,
        show (1 : Ordinal.{u}) + 1 = (Nat.cast 2 : Ordinal.{u}) by norm_num,
        Finset.isKSLarge_natCast_iff]
      exact le_of_eq hHcard.symm
    · have hsub : ({x, y, z} : Finset ℕ) ⊆ H :=
        Finset.insert_subset hx (Finset.insert_subset hy (Finset.singleton_subset_iff.mpr hz))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_pair hyz.ne, hHcard] at hle
      omega
  · let x₀ : ℕ := X.min' hXne
    rcases Nat.eq_zero_or_pos x₀ with hx₀0 | hx₀_pos
    · exact Fin.elim0 (hx₀0 ▸ f 0 0)
    · rcases eq_or_lt_of_le (by omega : 1 ≤ x₀) with hx₀1 | hx₀2
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hX_pos : ∀ x ∈ X, 0 < x := fun x hx ↦
          lt_of_lt_of_le hx₀_pos (Finset.min'_le X x hx)
        have hX_split : Finset.IsKSLarge
            ((Ordinal.omega0.{u}) ^ ((m + 1 : ℕ) : Ordinal.{u}) *
              (Nat.cast (2 + 2) : Ordinal.{u})) X := by
          simpa using hX
        obtain ⟨A, B, hAX, hBX, hAB, hA_large, hB_large⟩ :=
          block_of_omega0_opow_mul_split (n := m + 1) (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)
            hX_pos hX_split
        have hB_one : Finset.IsKSLarge
            ((Ordinal.omega0.{u}) ^ ((m + 1 : ℕ) : Ordinal.{u})) B := by
          obtain ⟨P₀, _, hP₀_sub, _, _, hP₀_large, _⟩ :=
            block_of_omega0_opow_mul_split (n := m + 1) le_rfl le_rfl
              (fun x hx ↦ hX_pos x (hBX hx)) (by simpa using hB_large)
          simpa using hP₀_large.mono_subset
            (omega0_opow_mul_lt_eps (m + 1) 1) hP₀_sub
        obtain ⟨a, ha⟩ := isKSLarge_omega0_opow_mul_nonempty (by omega : 1 ≤ 2) hA_large
        have ha_lt_B : ∀ b ∈ B, a < b := fun b hb ↦ hAB a ha b hb
        refine ⟨insert a B, ?_, ?_, fun x _ y _ z _ _ _ ↦ Or.inl ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxB
          · exact hAX ha
          · exact hBX hxB
        · rw [Finset.isKSLarge_add_one_iff
            (Ordinal.omega0_opow_lt_epsilon0
              ((Ordinal.natCast_lt_omega0 (m + 1)).trans (Ordinal.omega0_lt_epsilon 0)))]
          have hne : (insert a B).Nonempty := Finset.insert_nonempty _ _
          have hmin_eq : (insert a B).min' hne = a := by
            apply le_antisymm
            · exact Finset.min'_le _ a (Finset.mem_insert_self _ _)
            · exact (Finset.le_min'_iff _ _).mpr fun b hb ↦ by
                rcases Finset.mem_insert.mp hb with rfl | hbB
                · exact le_rfl
                · exact (ha_lt_B b hbB).le
          have herase : (insert a B).erase a = B :=
            Finset.erase_insert fun hmem ↦ (ha_lt_B a hmem).false
          refine ⟨hne, ?_⟩
          rw [hmin_eq, herase]
          exact hB_one
        · apply Fin.ext
          have h1 : (f x z).1 < x₀ := (f x z).2
          have h2 : (f x y).1 < x₀ := (f x y).2
          omega
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hX_pos : ∀ x ∈ X, 0 < x := fun x hx ↦
          lt_of_lt_of_le hx₀_pos (Finset.min'_le X x hx)
        obtain ⟨B, hB_sub, hB_lt, hB_large⟩ := Finset.isKSLarge_omega0_opow_mul_iff.mp hX
        let hBne : ∀ i : Fin 4, (B i).Nonempty :=
          fun i ↦ isKSLarge_omega0_opow_nonempty (hB_large i)
        have hB1_omega := Finset.isKSLarge_omega0_opow_mono (by omega : 1 ≤ m + 1) (hB_large 1)
        rw [Nat.cast_one, Ordinal.opow_one, Finset.isKSLarge_omega0_iff] at hB1_omega
        obtain ⟨_, hcard1⟩ := hB1_omega
        have hmin1 : x₀ ≤ (B 1).min' (hBne 1) :=
          Finset.min'_le X _ (hB_sub 1 (Finset.min'_mem _ _))
        have hcard1_ge : x₀ + 1 ≤ (B 1).card := by omega
        obtain ⟨V, hVB1, hVcard⟩ := Finset.exists_subset_card_eq hcard1_ge
        let embV : Fin (x₀ + 1) ↪o ℕ := V.orderEmbOfFin hVcard
        let v : Fin (x₀ + 1) → ℕ := fun r ↦ embV r
        have hv_strict : StrictMono v := embV.strictMono
        have hv_B1 : ∀ r, v r ∈ B 1 := fun r ↦ hVB1 (Finset.orderEmbOfFin_mem V hVcard r)
        let v_last : ℕ := v ⟨x₀, by omega⟩
        have hv_last_ge_x₀ : x₀ ≤ v_last :=
          hmin1.trans (Finset.min'_le (B 1) v_last (hv_B1 _))
        let b₃ : ℕ := (B 3).min' (hBne 3)
        have hv_last_lt_b₃ : v_last < b₃ :=
          (hB_lt 1 2 (by decide) v_last (hv_B1 _) ((B 2).min' (hBne 2))
            (Finset.min'_mem _ _)).trans
            (hB_lt 2 3 (by decide) ((B 2).min' (hBne 2)) (Finset.min'_mem _ _)
              b₃ (Finset.min'_mem _ _))
        have hb₃_gt : v_last ^ ramseyNumber v_last (2 * v_last) < b₃ :=
          hsparse v_last (hB_sub 1 (hv_B1 _)) b₃ (hB_sub 3 (Finset.min'_mem _ _)) hv_last_lt_b₃
        let colTuple := Fin (x₀ + 1) → Fin x₀
        let C₂ : ℕ := x₀ ^ (x₀ + 1)
        have hC₂_pos : 1 ≤ C₂ := Nat.one_le_pow _ x₀ hx₀_pos
        let equiv₂ : colTuple ≃ Fin C₂ := Fintype.equivFinOfCardEq (by
          dsimp only [C₂, colTuple]
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
        let R_last : ℕ := ramseyNumber v_last (2 * v_last)
        have hR_last_pos : 1 ≤ R_last :=
          le_trans (by omega) (two_le_ramseyNumber (by omega : 2 ≤ 2 * v_last))
        have hb₃_ge_mul : v_last * C₂ * R_last ≤ b₃ := by
          have hv_ge2 : 2 ≤ v_last := (by omega : 2 ≤ x₀).trans hv_last_ge_x₀
          have hR_gt : 2 * (2 * v_last - 1) < R_last :=
            two_mul_pred_lt_ramseyNumber hv_ge2 (by omega : 3 ≤ 2 * v_last)
          have hR_sub : x₀ + 2 ≤ R_last := by
            have : x₀ ≤ v_last := hv_last_ge_x₀
            omega
          have hR_eq : R_last = (x₀ + 1) + (R_last - (x₀ + 1)) := by omega
          have hrem_eq : R_last - (x₀ + 1) = 1 + (R_last - (x₀ + 1) - 1) := by omega
          calc v_last * C₂ * R_last
              = x₀ ^ (x₀ + 1) * (v_last * R_last) := by dsimp only [C₂]; ring
            _ ≤ v_last ^ (x₀ + 1) * (v_last * R_last) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hv_last_ge_x₀ _)
            _ ≤ v_last ^ (x₀ + 1) * (v_last * 2 ^ (R_last - (x₀ + 1) - 1)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left v_last (by
                  have h2pow3 : ∀ m, 3 ≤ m → 2 * m + 2 ≤ 2 ^ m := fun m hm ↦ by
                    induction m with
                    | zero => omega
                    | succ m ih =>
                      rw [pow_succ]
                      rcases eq_or_lt_of_le hm with h3 | hm4
                      · have hm2 : m = 2 := by omega
                        subst hm2
                        decide
                      · have := ih (by omega); omega
                  have hx₀_ge2 : 2 ≤ x₀ := by omega
                  have hv_ge_x₀ : x₀ ≤ v_last := hv_last_ge_x₀
                  have hR_lb : 2 * (2 * v_last - 1) < R_last := hR_gt
                  have h3 : 3 ≤ R_last - (x₀ + 1) - 1 := by omega
                  have := h2pow3 _ h3
                  omega))
            _ ≤ v_last ^ (x₀ + 1) * (v_last * v_last ^ (R_last - (x₀ + 1) - 1)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left v_last
                  (Nat.pow_le_pow_left hv_ge2 _))
            _ = v_last ^ ((x₀ + 1) + (1 + (R_last - (x₀ + 1) - 1))) := by
                rw [pow_add v_last (x₀ + 1), pow_add v_last 1, pow_one]
            _ = v_last ^ R_last := by rw [← hrem_eq, ← hR_eq]
            _ ≤ b₃ := hb₃_gt.le
        have hB3_succ := hB_large 3
        rw [Nat.cast_succ, Finset.isKSLarge_omega0_opow_succ_iff] at hB3_succ
        obtain ⟨_, hB3_erase⟩ := hB3_succ
        change Finset.IsKSLarge
          ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) * (Nat.cast b₃ : Ordinal.{u}))
          ((B 3).erase b₃) at hB3_erase
        let M_tot : ℕ := v_last * C₂ * R_last
        have hB3_split : Finset.IsKSLarge
            ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) *
              (Nat.cast M_tot : Ordinal.{u})) ((B 3).erase b₃) := by
          rcases eq_or_ne (b₃ - M_tot) 0 with hd0 | hd_pos
          · have heq : b₃ = M_tot := by have := hb₃_ge_mul; omega
            rwa [← heq]
          · have heq : b₃ = M_tot + (b₃ - M_tot) := by have := hb₃_ge_mul; omega
            rw [heq] at hB3_erase
            obtain ⟨P₀, _, hP₀_sub, _, _, hP₀_large, _⟩ :=
              block_of_omega0_opow_mul_split (n := m)
                (Nat.mul_pos (Nat.mul_pos (by omega : 0 < v_last) hC₂_pos) hR_last_pos)
                (by omega : 1 ≤ b₃ - M_tot)
                (fun z hz ↦ hX_pos z (hB_sub 3 (Finset.mem_of_mem_erase hz))) hB3_erase
            rw [← heq] at hP₀_sub
            exact hP₀_large.mono_subset (omega0_opow_mul_lt_eps m M_tot) hP₀_sub
        have hM_eq : M_tot = (v_last * R_last) * C₂ := by dsimp only [M_tot]; ring
        rw [hM_eq] at hB3_split
        obtain ⟨U₂, hU₂_sub, c₂, hU₂_large, hU₂_hom⟩ :=
          pigeonhole_principle_enhanced_one (Nat.mul_pos (by omega) hR_last_pos) hC₂_pos hB3_split
            (fun z ↦ equiv₂ (fun r ↦ f (v r) z))
        let c_tuple : colTuple := equiv₂.symm c₂
        have hc_tuple_spec : ∀ z ∈ U₂, ∀ r : Fin (x₀ + 1), f (v r) z = c_tuple r := by
          intro z hz r
          have hgz : (fun r' ↦ f (v r') z) = c_tuple :=
            equiv₂.injective (by simp [c_tuple, hU₂_hom z hz])
          exact congrFun hgz r
        have hnot_inj : ¬ Function.Injective c_tuple := by
          intro hinj
          have hcard := Fintype.card_le_of_injective c_tuple hinj
          rw [Fintype.card_fin, Fintype.card_fin] at hcard
          omega
        simp only [Function.Injective, not_forall] at hnot_inj
        obtain ⟨r₁, r₂, hceq, hrne⟩ := hnot_inj
        let s₁ : Fin (x₀ + 1) := if r₁ < r₂ then r₁ else r₂
        let s₂ : Fin (x₀ + 1) := if r₁ < r₂ then r₂ else r₁
        have hs₁_lt_s₂ : s₁ < s₂ := by dsimp only [s₁, s₂]; split_ifs <;> omega
        have hcs_eq : c_tuple s₁ = c_tuple s₂ := by
          dsimp only [s₁, s₂]
          split_ifs
          · exact hceq
          · exact hceq.symm
        let vi : ℕ := v s₁
        let vj : ℕ := v s₂
        have hvi_lt_vj : vi < vj := hv_strict hs₁_lt_s₂
        have hvj_le_last : vj ≤ v_last :=
          hv_strict.monotone (Fin.mk_le_mk.mpr (by omega))
        have hU₂_X : U₂ ⊆ X := fun z hz ↦ hB_sub 3 (Finset.mem_of_mem_erase (hU₂_sub hz))
        have hv_last_lt_U₂ : ∀ z ∈ U₂, v_last < z := fun z hz ↦
          lt_of_lt_of_le hv_last_lt_b₃
            (Finset.min'_le (B 3) z (Finset.mem_of_mem_erase (hU₂_sub hz)))
        let R_vj : ℕ := ramseyNumber vj (2 * vj)
        have hR_vj_pos : 1 ≤ R_vj :=
          le_trans (by omega) (two_le_ramseyNumber (by omega : 2 ≤ 2 * vj))
        have hR_vj_le : R_vj ≤ R_last :=
          ramseyNumber_mono (by omega : 1 ≤ vj) hvj_le_last (by omega : 2 * vj ≤ 2 * v_last)
        have hU₂_min : ∀ hU₂ne : U₂.Nonempty, vj ^ R_vj ≤ U₂.min' hU₂ne := by
          intro hU₂ne
          have hmemB3 := Finset.mem_of_mem_erase (hU₂_sub (Finset.min'_mem U₂ hU₂ne))
          calc vj ^ R_vj ≤ v_last ^ R_vj := Nat.pow_le_pow_left hvj_le_last _
            _ ≤ v_last ^ R_last := Nat.pow_le_pow_right (by omega : 1 ≤ v_last) hR_vj_le
            _ ≤ b₃ := hb₃_gt.le
            _ ≤ U₂.min' hU₂ne := Finset.min'_le (B 3) _ hmemB3
        have hU₂_ramsey : Finset.IsKSLarge
            ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) *
              (Nat.cast R_vj : Ordinal.{u})) U₂ := by
          obtain ⟨Q, hQU₂, hQlt, hQlarge⟩ := Finset.isKSLarge_omega0_opow_mul_iff.mp hU₂_large
          refine Finset.isKSLarge_omega0_opow_mul_iff.mpr
            ⟨fun i : Fin R_vj ↦ Q ⟨i.1, by have := hR_vj_le; nlinarith [i.2]⟩,
              fun i ↦ hQU₂ _,
              fun i j hij ↦ hQlt _ _ (Fin.mk_lt_mk.mpr hij),
              fun i ↦ hQlarge _⟩
        have hx₀_le_vj : x₀ ≤ vj :=
          hmin1.trans (Finset.min'_le (B 1) vj (hv_B1 _))
        obtain ⟨Z, hZU₂, hZ_large, hZ_fal_cast⟩ :=
          em_k_large_two (hsparse.subset hU₂_X) hU₂_min hU₂_ramsey
            (fun x y ↦ Fin.castLE hx₀_le_vj (f x y))
        have hZ_fal : IsFinsetFallowOn f Z := fun x hx y hy z hz hxy hyz ↦ by
          rcases hZ_fal_cast x hx y hy z hz hxy hyz with h1 | h2
          · exact Or.inl (Fin.castLE_injective hx₀_le_vj h1)
          · exact Or.inr (Fin.castLE_injective hx₀_le_vj h2)
        have hvj_lt_Z : ∀ z ∈ Z, vj < z := fun z hz ↦
          lt_of_le_of_lt hvj_le_last (hv_last_lt_U₂ z (hZU₂ hz))
        have hf_vi_eq_vj : ∀ z ∈ Z, f vi z = f vj z := fun z hz ↦
          (hc_tuple_spec z (hZU₂ hz) s₁).trans
            (hcs_eq.trans (hc_tuple_spec z (hZU₂ hz) s₂).symm)
        refine ⟨insert vi (insert vj Z), ?_, ?_, ?_⟩
        · intro z hz
          simp only [Finset.mem_insert] at hz
          rcases hz with rfl | rfl | hzZ
          · exact hB_sub 1 (hv_B1 _)
          · exact hB_sub 1 (hv_B1 _)
          · exact hU₂_X (hZU₂ hzZ)
        · rw [Finset.isKSLarge_add_one_iff
            (Ordinal.omega0_opow_lt_epsilon0
              ((Ordinal.natCast_lt_omega0 (m + 1)).trans (Ordinal.omega0_lt_epsilon 0)))]
          have hW_ne : (insert vi (insert vj Z)).Nonempty := Finset.insert_nonempty _ _
          have hW_min : (insert vi (insert vj Z)).min' hW_ne = vi := by
            apply le_antisymm
            · exact Finset.min'_le _ vi (Finset.mem_insert_self _ _)
            · exact (Finset.le_min'_iff _ _).mpr fun z hz ↦ by
                simp only [Finset.mem_insert] at hz
                rcases hz with rfl | rfl | hzZ
                · exact le_rfl
                · exact hvi_lt_vj.le
                · exact (hvi_lt_vj.trans (hvj_lt_Z z hzZ)).le
          have hW_erase : (insert vi (insert vj Z)).erase vi = insert vj Z := by
            refine Finset.erase_insert fun hmem ↦ ?_
            simp only [Finset.mem_insert] at hmem
            rcases hmem with h1 | h2
            · exact hvi_lt_vj.ne h1
            · exact (hvi_lt_vj.trans (hvj_lt_Z _ h2)).false
          refine ⟨hW_ne, ?_⟩
          rw [hW_min, hW_erase]
          rw [Nat.cast_succ, Finset.isKSLarge_omega0_opow_succ_iff]
          have hW2_ne : (insert vj Z).Nonempty := Finset.insert_nonempty _ _
          have hW2_min : (insert vj Z).min' hW2_ne = vj := by
            apply le_antisymm
            · exact Finset.min'_le _ vj (Finset.mem_insert_self _ _)
            · exact (Finset.le_min'_iff _ _).mpr fun z hz ↦ by
                simp only [Finset.mem_insert] at hz
                rcases hz with rfl | hzZ
                · exact le_rfl
                · exact (hvj_lt_Z z hzZ).le
          have hW2_erase : (insert vj Z).erase vj = Z :=
            Finset.erase_insert fun hmem ↦ (hvj_lt_Z vj hmem).false
          refine ⟨hW2_ne, ?_⟩
          rw [hW2_min, hW2_erase]
          exact hZ_large
        · intro x hx y hy z hz hxy hyz
          simp only [Finset.mem_insert] at hx hy hz
          rcases hx with rfl | rfl | hxZ <;> rcases hy with rfl | rfl | hyZ <;>
            rcases hz with rfl | rfl | hzZ
          all_goals try (
            have := hvi_lt_vj
            try have := hvj_lt_Z x ‹x ∈ Z›
            try have := hvj_lt_Z y ‹y ∈ Z›
            try have := hvj_lt_Z z ‹z ∈ Z›
            omega)
          · exact Or.inr (hf_vi_eq_vj z hzZ)
          · exact Or.inl ((hc_tuple_spec z (hZU₂ hzZ) s₁).trans
              (hc_tuple_spec y (hZU₂ hyZ) s₁).symm)
          · exact Or.inl ((hc_tuple_spec z (hZU₂ hzZ) s₂).trans
              (hc_tuple_spec y (hZU₂ hyZ) s₂).symm)
          · exact hZ_fal x hxZ y hyZ z hzZ hxy hyz

/-- **Explicit Fallow Erdős–Moser corollary** (`cor:em-n+3-large`):
for $n \ge 0$, if $X$ is $\omega^{n+3}$-large and $7 \le \min X$, then $X$ is
$\fEM$-$\omega^n$-large. -/
theorem em_n_add_three_large {n : ℕ} {X : Finset ℕ}
    (hmin : ∀ hXne : X.Nonempty, 7 ≤ X.min' hXne)
    (hX : Finset.IsKSLarge
      ((Ordinal.omega0.{u}) ^ ((n + 3 : ℕ) : Ordinal.{u})) X) :
    IsFEMDiagLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) X := by
  obtain ⟨Y, hYX, hY_sparse, hY_large⟩ :=
    sparsity_simplified (l := 1) (m := n) le_rfl
      (fun hXne ↦ le_trans (by decide : 3 * 1 + 2 ≤ 7) (hmin hXne)) hX
  have hY_ramsey_sparse : IsFunSparse (fun x ↦ x ^ ramseyNumber x (2 * x)) Y := by
    refine (omega2_mul_three_sparsity hY_sparse fun hYne ↦
      (hmin (hYne.mono hYX)).trans (Finset.min'_le X _ (hYX (Finset.min'_mem Y hYne)))).mono
      fun x hx ↦ ?_
    have hx7 : 7 ≤ x := (hmin ⟨x, hYX hx⟩).trans (Finset.min'_le X x (hYX hx))
    exact Nat.pow_le_pow_right (by omega : 1 ≤ x)
      (ramseyNumber_mono (by omega : 1 ≤ x) le_rfl (by omega : 2 * x ≤ 2 * x + 2))
  have hY_fem : IsFEMDiagLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) Y :=
    em_k_large_one hY_ramsey_sparse
      (fun hYne ↦ le_trans (by decide : 2 ≤ 7)
        ((hmin (hYne.mono hYX)).trans (Finset.min'_le X _ (hYX (Finset.min'_mem Y hYne)))))
      (by simpa using hY_large)
  have hY_ne : Y.Nonempty := by
    have hY_succ : Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) + 1) Y := by
      simpa using hY_large
    rw [Finset.isKSLarge_add_one_iff
      (Ordinal.omega0_opow_lt_epsilon0
        ((Ordinal.natCast_lt_omega0 n).trans (Ordinal.omega0_lt_epsilon 0)))] at hY_succ
    exact hY_succ.1
  exact hY_fem.mono_subset_of_nonempty hY_ne hYX

end FallowErdosMoserBounds

end Papers.arxiv_2602_08778
