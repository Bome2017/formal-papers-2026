module

public import Papers.arxiv_2602_08778.CombinatorialLargeness
public import Papers.arxiv_2602_08778.Deconstruction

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
# Enhanced Pigeonhole Principle and Grouping Stabilization (`arxiv-2602.08778`)

Formalization under standard Lean axioms of the enhanced pigeonhole principle
(`prop:pigeonhole-principle-enhanced`) and the grouping stabilization lemma
(`lem:new-stabilize-bounds-optimal`) from Subsections 3.3 of
Quentin Le Houérou and Ludovic Patey, *Partition theorems for Ketonen–Solovay largeness:
Hardy-like version* (`arXiv:2602.08778`).
-/

@[expose] public section

namespace Papers.arxiv_2602_08778

universe u

/-! ### 1. Enhanced Pigeonhole Principle (`prop:pigeonhole-principle-enhanced`) -/

section EnhancedPigeonhole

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
  have ha0 : (Nat.cast a : Ordinal.{u}) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0 : (Nat.cast b : Ordinal.{u}) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ (by omega : a ≠ 0),
    Finset.mem_singleton] at he₁
  rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ (by omega : b ≠ 0),
    Finset.mem_singleton] at he₂
  subst he₁; subst he₂; exact le_rfl

private lemma isKSLarge_insert_zero_omega0_opow_mul {m a : ℕ} (ha : 2 ≤ a) {S : Finset ℕ}
    (hS_pos : ∀ z ∈ S, 0 < z)
    (hS : Finset.IsKSLarge
      ((Ordinal.omega0.{u}) ^ ((m + 1 : ℕ) : Ordinal.{u}) *
        (Nat.cast (a - 1) : Ordinal.{u})) S) :
    Finset.IsKSLarge
      ((Ordinal.omega0.{u}) ^ ((m + 1 : ℕ) : Ordinal.{u}) * (Nat.cast a : Ordinal.{u}))
      ({0} ∪ S) := by
  have hsep_ins : Ordinal.CNFSeparated
      ((Ordinal.omega0.{u}) ^ ((m + 1 : ℕ) : Ordinal.{u}) *
        (Nat.cast (a - 1) : Ordinal.{u}))
      ((Ordinal.omega0.{u}) ^ ((m + 1 : ℕ) : Ordinal.{u})) := by
    simpa using cnfSeparated_omega0_opow_mul_same.{u} (m + 1) (a - 1) 1 (by omega) le_rfl
  have hblk0 : Finset.StrictBlockLT {0} S := fun x hx y hy ↦ by
    rw [Finset.mem_singleton] at hx; subst hx; exact hS_pos y hy
  have ha_eq : a = (a - 1) + 1 := by omega
  rw [ha_eq, Nat.cast_succ (a - 1), mul_add_one]
  exact (Finset.isKSLarge_add_iff_of_cnfSeparated
    (omega0_opow_mul_lt_eps (m + 1) (a - 1))
    (Ordinal.omega0_opow_lt_epsilon0
      ((Ordinal.natCast_lt_omega0 (m + 1)).trans (Ordinal.omega0_lt_epsilon 0)))
    hsep_ins).mpr
    ⟨{0}, S, Finset.subset_union_left, Finset.subset_union_right, hblk0,
      isKSLarge_omega0_opow_succ_singleton_zero m, hS⟩

/-- **Enhanced pigeonhole principle, part (1)** (`prop:pigeonhole-principle-enhanced`(1)):
for $n \ge 0$ and $a, k \ge 1$, if $X$ is $\omega^n \cdot (ak)$-large, then $X$ is
$\RT^1_k$-$(\omega^n \cdot a)$-large. -/
theorem pigeonhole_principle_enhanced_one {n a k : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k)
    {X : Finset ℕ}
    (hX : Finset.IsKSLarge
      ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast (a * k) : Ordinal.{u})) X) :
    IsRT1Large k
      ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) * (Nat.cast a : Ordinal.{u})) X := by
  intro f
  by_cases hpos : ∀ x ∈ X, 0 < x
  · exact exists_hom_of_isKSLarge_omega0_opow_mul ha hk hpos hX f
  · push Not at hpos
    obtain ⟨z, hzX, hz0⟩ := hpos
    have h0X : 0 ∈ X := Nat.eq_zero_of_le_zero hz0 ▸ hzX
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · clear z hzX hz0 h0X
      rw [Nat.cast_zero, Ordinal.opow_zero, one_mul, Finset.isKSLarge_natCast_iff] at hX
      rw [Nat.cast_zero, Ordinal.opow_zero, one_mul]
      induction k, hk using Nat.le_induction generalizing X with
      | base =>
        rw [Nat.mul_one] at hX
        exact ⟨X, Finset.Subset.rfl, ⟨0, Nat.zero_lt_one⟩, Finset.isKSLarge_natCast_iff.mpr hX,
          fun x _ ↦ Subsingleton.elim _ _⟩
      | succ k hk ih =>
        let Y₀ := X.filter fun x ↦ (f x).1 < k
        let Y₁ := X.filter fun x ↦ (f x).1 = k
        have hpart : Y₀.card + Y₁.card = X.card := by
          have hunion : Y₀ ∪ Y₁ = X := by
            ext x
            simp only [Y₀, Y₁, Finset.mem_union, Finset.mem_filter]
            refine ⟨fun h ↦ by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx, fun hx ↦ ?_⟩
            have hlt := (f x).2
            by_cases hxk : (f x).1 < k
            · exact Or.inl ⟨hx, hxk⟩
            · exact Or.inr ⟨hx, by omega⟩
          have hdisj : Disjoint Y₀ Y₁ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        by_cases hY₁ : a ≤ Y₁.card
        · exact ⟨Y₁, Finset.filter_subset _ _, ⟨k, Nat.lt_succ_self k⟩,
            Finset.isKSLarge_natCast_iff.mpr hY₁, fun x hx ↦ Fin.ext (Finset.mem_filter.mp hx).2⟩
        · have hY₀ : a * k ≤ Y₀.card := by nlinarith
          let f' : ℕ → Fin k := fun x ↦
            if h : (f x).1 < k then ⟨(f x).1, h⟩ else ⟨0, hk⟩
          obtain ⟨H, hHY₀, c', hH_large, hc'⟩ := ih (hX := hY₀) f'
          refine ⟨H, hHY₀.trans (Finset.filter_subset _ _), ⟨c'.1, Nat.lt_succ_of_lt c'.2⟩,
            hH_large, fun x hx ↦ ?_⟩
          have hxk : (f x).1 < k := (Finset.mem_filter.mp (hHY₀ hx)).2
          have hfx := hc' x hx
          dsimp only [f'] at hfx
          split_ifs at hfx
          exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hfx)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hm_eps : (m : Ordinal.{u}) < Ordinal.epsilon.{u} 0 :=
        (Ordinal.natCast_lt_omega0 m).trans (Ordinal.omega0_lt_epsilon 0)
      have h0_singleton : Finset.IsKSLarge
          ((Ordinal.omega0.{u}) ^ ((m + 1 : ℕ) : Ordinal.{u})) {0} :=
        isKSLarge_omega0_opow_succ_singleton_zero m
      rcases eq_or_lt_of_le ha with rfl | ha2
      · refine ⟨{0}, Finset.singleton_subset_iff.mpr h0X, f 0, ?_, fun x hx ↦ ?_⟩
        · simpa using h0_singleton
        · rw [Finset.mem_singleton] at hx; subst hx; rfl
      · have hins : insert 0 (X.erase 0) = X := Finset.insert_erase h0X
        have hX' := hX
        rw [← hins, Finset.isKSLarge_iff,
          Finset.ksEval_insert_of_lt (fun y hy ↦ Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hy))]
          at hX'
        have hak_pos : 1 ≤ a * k := Nat.mul_pos ha hk
        have hak_eq : a * k = (a * k - 1) + 1 := by omega
        have hks0 : Ordinal.ksFundSeq
            ((Ordinal.omega0.{u}) ^ ((m + 1 : ℕ) : Ordinal.{u}) *
              (Nat.cast (a * k) : Ordinal.{u})) 0 =
            (Ordinal.omega0.{u}) ^ ((m + 1 : ℕ) : Ordinal.{u}) *
              (Nat.cast (a * k - 1) : Ordinal.{u}) := by
          have hsep : Ordinal.CNFSeparated
              ((Ordinal.omega0.{u}) ^ ((m + 1 : ℕ) : Ordinal.{u}) *
                (Nat.cast (a * k - 1) : Ordinal.{u}))
              ((Ordinal.omega0.{u}) ^ ((m + 1 : ℕ) : Ordinal.{u})) := by
            simpa using cnfSeparated_omega0_opow_mul_same.{u} (m + 1) (a * k - 1) 1
              (by nlinarith) le_rfl
          conv_lhs => rw [hak_eq, Nat.cast_succ (a * k - 1), mul_add_one]
          rw [Ordinal.ksFundSeq_of_cnfSeparated (omega0_opow_mul_lt_eps (m + 1) (a * k - 1))
              (Ordinal.omega0_opow_lt_epsilon0
                ((Ordinal.natCast_lt_omega0 (m + 1)).trans (Ordinal.omega0_lt_epsilon 0)))
              hsep (Ordinal.opow_pos _ Ordinal.omega0_pos) 0,
            Nat.cast_succ, Ordinal.ksFundSeq_opow_succ hm_eps 0, Nat.cast_zero, mul_zero,
            add_zero]
        rw [hks0] at hX'
        have hX'_pos : ∀ z ∈ X.erase 0, 0 < z :=
          fun z hz ↦ Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hz)
        rcases eq_or_lt_of_le hk with rfl | hk2
        · have hX'_mul : Finset.IsKSLarge
              ((Ordinal.omega0.{u}) ^ ((m + 1 : ℕ) : Ordinal.{u}) *
                (Nat.cast (a - 1) : Ordinal.{u})) (X.erase 0) := by
            rw [Nat.mul_one] at hX'
            exact hX'
          have hunion_large := isKSLarge_insert_zero_omega0_opow_mul ha2 hX'_pos hX'_mul
          refine ⟨{0} ∪ X.erase 0, ?_, ⟨0, Nat.zero_lt_one⟩, hunion_large,
            fun x _ ↦ Subsingleton.elim _ _⟩
          intro x hx
          rcases Finset.mem_union.mp hx with hx0 | hx'
          · rw [Finset.mem_singleton] at hx0; subst hx0; exact h0X
          · exact Finset.mem_of_mem_erase hx'
        · let Y₀ := (X.erase 0).filter fun x ↦ f x = f 0
          let Y₁ := (X.erase 0).filter fun x ↦ f x ≠ f 0
          have hpart : X.erase 0 = Y₀ ∪ Y₁ := by
            ext x
            simp only [Y₀, Y₁, Finset.mem_union, Finset.mem_filter]
            tauto
          have hsep_split : Ordinal.CNFSeparated
              ((Ordinal.omega0.{u}) ^ ((m + 1 : ℕ) : Ordinal.{u}) *
                (Nat.cast (a - 1) : Ordinal.{u}))
              ((Ordinal.omega0.{u}) ^ ((m + 1 : ℕ) : Ordinal.{u}) *
                (Nat.cast (a * (k - 1)) : Ordinal.{u})) :=
            cnfSeparated_omega0_opow_mul_same.{u} (m + 1) (a - 1) (a * (k - 1))
              (by omega) (Nat.mul_pos ha (by omega : 1 ≤ k - 1))
          have hak_split : a * k - 1 = (a - 1) + a * (k - 1) := by
            have hk1 : k = (k - 1) + 1 := by omega
            calc a * k - 1 = a * ((k - 1) + 1) - 1 := by rw [← hk1]
              _ = (a - 1) + a * (k - 1) := by ring_nf; omega
          have hX'_nadd : Finset.IsKSLarge
              (Ordinal.nadd
                ((Ordinal.omega0.{u}) ^ ((m + 1 : ℕ) : Ordinal.{u}) *
                  (Nat.cast (a - 1) : Ordinal.{u}))
                ((Ordinal.omega0.{u}) ^ ((m + 1 : ℕ) : Ordinal.{u}) *
                  (Nat.cast (a * (k - 1)) : Ordinal.{u}))) (X.erase 0) := by
            rw [← Ordinal.cnfSeparated_iff_add_eq_nadd.mp hsep_split, ← mul_add, ← Nat.cast_add,
              ← hak_split]
            exact hX'
          have hor : Finset.IsKSLarge
              ((Ordinal.omega0.{u}) ^ ((m + 1 : ℕ) : Ordinal.{u}) *
                (Nat.cast (a - 1) : Ordinal.{u})) Y₀ ∨
              Finset.IsKSLarge
                ((Ordinal.omega0.{u}) ^ ((m + 1 : ℕ) : Ordinal.{u}) *
                  (Nat.cast (a * (k - 1)) : Ordinal.{u})) Y₁ := by
            rcases pigeonhole_v1 (omega0_opow_mul_lt_eps (m + 1) (a - 1))
              (omega0_opow_mul_lt_eps (m + 1) (a * (k - 1))) hX'_pos hpart hX'_nadd with
              ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
            · exact Or.inl (h1.mono_subset (omega0_opow_mul_lt_eps (m + 1) (a - 1))
                (Finset.erase_subset _ _))
            · exact Or.inr (h2.mono_subset (omega0_opow_mul_lt_eps (m + 1) (a * (k - 1)))
                (Finset.erase_subset _ _))
            · exact Or.inl h1.1
          rcases hor with hY₀ | hY₁
          · have hunion_large := isKSLarge_insert_zero_omega0_opow_mul ha2
              (fun y hy ↦ hX'_pos y (Finset.filter_subset _ _ hy)) hY₀
            refine ⟨{0} ∪ Y₀, ?_, f 0, hunion_large, fun x hx ↦ ?_⟩
            · intro x hx
              rcases Finset.mem_union.mp hx with hx0 | hxY₀
              · rw [Finset.mem_singleton] at hx0; subst hx0; exact h0X
              · exact Finset.mem_of_mem_erase (Finset.filter_subset _ _ hxY₀)
            · rcases Finset.mem_union.mp hx with hx0 | hxY₀
              · rw [Finset.mem_singleton] at hx0; subst hx0; rfl
              · exact (Finset.mem_filter.mp hxY₀).2
          · obtain ⟨H, hHY₁, c, hH_large, hc⟩ :=
              exists_hom_of_isKSLarge_omega0_opow_mul ha (by omega : 1 ≤ k - 1)
                (fun z hz ↦ hX'_pos z (Finset.filter_subset _ _ hz)) hY₁
                (fun x ↦ if h : f x = f 0 then ⟨0, by omega⟩ else
                  ⟨if (f x).1 < (f 0).1 then (f x).1 else (f x).1 - 1, by
                    have hlt := (f x).2
                    have hne : (f x).1 ≠ (f 0).1 := fun heq ↦ h (Fin.ext heq)
                    split_ifs <;> omega⟩)
            let c' : Fin k :=
              if hlt : c.1 < (f 0).1 then ⟨c.1, Nat.lt_of_lt_of_le hlt (by omega)⟩
              else ⟨c.1 + 1, by omega⟩
            refine ⟨H, hHY₁.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)),
              c', hH_large, fun x hx ↦ ?_⟩
            have hne0 : f x ≠ f 0 := (Finset.mem_filter.mp (hHY₁ hx)).2
            have hne_val : (f x).1 ≠ (f 0).1 := fun heq ↦ hne0 (Fin.ext heq)
            have hcx := hc x hx
            rw [dite_eq_right (fun h ↦ absurd h hne0)] at hcx
            have hval : (if (f x).1 < (f 0).1 then (f x).1 else (f x).1 - 1) = c.1 :=
              congrArg (Fin.val : Fin (k - 1) → ℕ) hcx
            apply Fin.ext
            dsimp only [c']
            split_ifs at hval ⊢ <;> dsimp only at * <;> omega

/-- **Enhanced pigeonhole principle, part (2)** (`prop:pigeonhole-principle-enhanced`(2)):
for $n \ge 0$, if $X$ is $\omega^{n+1}$-large, then $X$ is $\RT^1$-$\omega^n$-large. -/
theorem pigeonhole_principle_enhanced_two {n : ℕ} {X : Finset ℕ}
    (hX : Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ ((n + 1 : ℕ) : Ordinal.{u})) X) :
    IsRT1DiagLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u})) X := by
  intro hXne f
  rcases Nat.eq_zero_or_pos (X.min' hXne) with hmin0 | hmin_pos
  · exact Fin.elim0 (hmin0 ▸ f (X.min' hXne))
  · rw [Nat.cast_succ, Finset.isKSLarge_omega0_opow_succ_iff] at hX
    obtain ⟨_, hX'_large⟩ := hX
    obtain ⟨H, hHX', c, hH_large, hc⟩ :=
      pigeonhole_principle_enhanced_one (n := n) (a := 1) le_rfl hmin_pos
        (by simpa using hX'_large) f
    refine ⟨H, hHX'.trans (Finset.erase_subset _ _), c, ?_, hc⟩
    simpa using hH_large

end EnhancedPigeonhole

/-! ### 2. Grouping Stabilization Lemma (`lem:new-stabilize-bounds-optimal`) -/

section GroupingPrinciple

private lemma two_mul_le_two_pow (m : ℕ) : 2 * m ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · rw [pow_succ']
      have h2 : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ m := Nat.pow_le_pow_right Nat.zero_lt_two hm
      omega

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

/-- **Grouping stabilization lemma** (`lem:new-stabilize-bounds-optimal`):
for $k \ge 1$, $d \in \mathbb{N}$, and $n \in \mathbb{N}$, if $X$ is
$\omega^n \cdot R_k(2d)$-large and $(x \mapsto x k^x)$-sparse with $k^{R_k(2d)} \le \min X$,
then every coloring $f : \mathbb{N} \to \mathbb{N} \to \mathrm{Fin}\, k$ admits a strictly
ordered sequence $Y_0 < \dots < Y_{d-1} \subseteq X$ of $(\omega^n + 1)$-large sets and a
color $c : \mathrm{Fin}\, k$ such that $f(x, y) = c$ for all $x \in Y_s, y \in Y_t$ with
$s < t < d$. -/
theorem new_stabilize_bounds_optimal {n k d : ℕ} (hk : 1 ≤ k) {X : Finset ℕ}
    (hmin : ∀ hXne : X.Nonempty, k ^ ramseyNumber k (2 * d) ≤ X.min' hXne)
    (hsparse : IsFunSparse (fun x ↦ x * k ^ x) X)
    (hX : Finset.IsKSLarge
      ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) *
        (Nat.cast (ramseyNumber k (2 * d)) : Ordinal.{u})) X)
    (f : ℕ → ℕ → Fin k) :
    ∃ (Y : Fin d → Finset ℕ) (c : Fin k),
      (∀ j, Y j ⊆ X) ∧
      (∀ j₁ j₂, j₁ < j₂ → Finset.StrictBlockLT (Y j₁) (Y j₂)) ∧
      (∀ j, Finset.IsKSLarge ((Ordinal.omega0.{u}) ^ (n : Ordinal.{u}) + 1) (Y j)) ∧
      (∀ j₁ j₂, j₁ < j₂ → ∀ x ∈ Y j₁, ∀ y ∈ Y j₂, f x y = c) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exact ⟨Fin.elim0, ⟨0, hk⟩, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
      fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  · set R : ℕ := ramseyNumber k (2 * d)
    have hR2 : 2 ≤ R := two_le_ramseyNumber (by omega : 2 ≤ 2 * d)
    have hXne : X.Nonempty := isKSLarge_omega0_opow_mul_nonempty (by omega : 1 ≤ R) hX
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [Nat.cast_zero, Ordinal.opow_zero, one_mul, Finset.isKSLarge_natCast_iff] at hX
      obtain ⟨H, hHX, hHcard, c, hc⟩ := exists_homogeneous_of_ramseyNumber_le hX f
      let emb : Fin (2 * d) ↪o ℕ := H.orderEmbOfFin hHcard
      let Y : Fin d → Finset ℕ := fun j ↦
        {emb ⟨2 * j.1, by omega⟩, emb ⟨2 * j.1 + 1, by omega⟩}
      refine ⟨Y, c, ?_, ?_, ?_, ?_⟩
      · intro j x hx
        simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact hHX (Finset.orderEmbOfFin_mem H hHcard _)
      · intro j₁ j₂ hj x hx y hy
        simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
      · intro j
        rw [Nat.cast_zero, Ordinal.opow_zero,
          show (1 : Ordinal.{u}) + 1 = (Nat.cast 2 : Ordinal.{u}) by norm_num,
          Finset.isKSLarge_natCast_iff]
        have hne_pair : emb ⟨2 * j.1, by omega⟩ ≠ emb ⟨2 * j.1 + 1, by omega⟩ :=
          (emb.strictMono (Fin.mk_lt_mk.mpr (by omega))).ne
        rw [Finset.card_pair hne_pair]
      · intro j₁ j₂ hj x hx y hy
        have hlt : x < y := by
          simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
        have hxH : x ∈ H := by
          simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.orderEmbOfFin_mem H hHcard _
        have hyH : y ∈ H := by
          simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> exact Finset.orderEmbOfFin_mem H hHcard _
        exact hc x hxH y hyH hlt
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      obtain ⟨B, hB_sub, hB_lt, hB_large⟩ := Finset.isKSLarge_omega0_opow_mul_iff.mp hX
      let hBne : ∀ i : Fin R, (B i).Nonempty :=
        fun i ↦ isKSLarge_omega0_opow_nonempty (hB_large i)
      have hX_pos : ∀ x ∈ X, 0 < x := fun x hx ↦ by
        have h1 : 1 ≤ k ^ R := Nat.one_le_pow R k hk
        have hle := (hmin hXne).trans (Finset.min'_le X x hx)
        omega
      rcases eq_or_lt_of_le hk with rfl | hk2
      · have hR_eq : R = 2 * d := ramseyNumber_one_color (2 * d)
        have hB_card2 : ∀ i : Fin R, 2 ≤ (B i).card := by
          intro i
          have hBi_succ := hB_large i
          rw [Nat.cast_succ, Finset.isKSLarge_omega0_opow_succ_iff] at hBi_succ
          obtain ⟨_, hBi_erase⟩ := hBi_succ
          have hmin_pos : 1 ≤ (B i).min' (hBne i) :=
            hX_pos _ (hB_sub i (Finset.min'_mem _ (hBne i)))
          have herase_ne : ((B i).erase ((B i).min' (hBne i))).Nonempty :=
            isKSLarge_omega0_opow_mul_nonempty hmin_pos hBi_erase
          obtain ⟨w, hw⟩ := herase_ne
          have hne_w : w ≠ (B i).min' (hBne i) := Finset.ne_of_mem_erase hw
          have hw_mem : w ∈ B i := Finset.mem_of_mem_erase hw
          have hpair_sub : ({(B i).min' (hBne i), w} : Finset ℕ) ⊆ B i :=
            Finset.insert_subset (Finset.min'_mem _ (hBne i))
              (Finset.singleton_subset_iff.mpr hw_mem)
          have hcard_le := Finset.card_le_card hpair_sub
          rw [Finset.card_pair hne_w.symm] at hcard_le
          exact hcard_le
        let z₁_fn : Fin d → ℕ := fun j ↦ (B ⟨2 * j.1, by omega⟩).max' (hBne _)
        let z₀_fn : Fin d → ℕ := fun j ↦
          ((B ⟨2 * j.1, by omega⟩).erase (z₁_fn j)).max' (by
            refine Finset.card_pos.mp ?_
            rw [Finset.card_erase_of_mem (Finset.max'_mem _ _)]
            have h2 := hB_card2 ⟨2 * j.1, by omega⟩
            omega)
        let Y : Fin d → Finset ℕ := fun j ↦
          insert (z₀_fn j) (insert (z₁_fn j) (B ⟨2 * j.1 + 1, by omega⟩))
        refine ⟨Y, ⟨0, Nat.zero_lt_one⟩, ?_, ?_, ?_,
          fun _ _ _ _ _ _ _ ↦ Subsingleton.elim _ _⟩
        · intro j x hx
          simp only [Y, Finset.mem_insert] at hx
          rcases hx with rfl | rfl | hxB
          · exact hB_sub _ (Finset.mem_of_mem_erase (Finset.max'_mem _ _))
          · exact hB_sub _ (Finset.max'_mem _ _)
          · exact hB_sub _ hxB
        · intro j₁ j₂ hj x hx y hy
          have hmax_le : ∀ w ∈ Y j₁, w ≤ (B ⟨2 * j₁.1 + 1, by omega⟩).max' (hBne _) := by
            intro w hw
            simp only [Y, Finset.mem_insert] at hw
            rcases hw with rfl | rfl | hwB
            · have hz₀_lt : z₀_fn j₁ < z₁_fn j₁ :=
                lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_of_mem_erase (Finset.max'_mem _ _)))
                  (Finset.ne_of_mem_erase (Finset.max'_mem _ _))
              exact (hz₀_lt.trans (hB_lt ⟨2 * j₁.1, by omega⟩ ⟨2 * j₁.1 + 1, by omega⟩
                (Fin.mk_lt_mk.mpr (by omega)) _ (Finset.max'_mem _ _) _
                (Finset.max'_mem _ _))).le
            · exact (hB_lt ⟨2 * j₁.1, by omega⟩ ⟨2 * j₁.1 + 1, by omega⟩
                (Fin.mk_lt_mk.mpr (by omega)) _ (Finset.max'_mem _ _) _
                (Finset.max'_mem _ _)).le
            · exact Finset.le_max' _ w hwB
          have hmin_ge : (B ⟨2 * j₂.1, by omega⟩).min' (hBne _) ≤ y := by
            simp only [Y, Finset.mem_insert] at hy
            rcases hy with rfl | rfl | hyB
            · exact Finset.min'_le _ _ (Finset.mem_of_mem_erase (Finset.max'_mem _ _))
            · exact Finset.min'_le _ _ (Finset.max'_mem _ _)
            · exact (hB_lt ⟨2 * j₂.1, by omega⟩ ⟨2 * j₂.1 + 1, by omega⟩
                (Fin.mk_lt_mk.mpr (by omega)) _ (Finset.min'_mem _ _) y hyB).le
          exact lt_of_le_of_lt (hmax_le x hx) (lt_of_lt_of_le
            (hB_lt ⟨2 * j₁.1 + 1, by omega⟩ ⟨2 * j₂.1, by omega⟩
              (Fin.mk_lt_mk.mpr (by omega)) _ (Finset.max'_mem _ _) _
              (Finset.min'_mem _ _)) hmin_ge)
        · intro j
          have hz₀_lt_z₁ : z₀_fn j < z₁_fn j :=
            lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_of_mem_erase (Finset.max'_mem _ _)))
              (Finset.ne_of_mem_erase (Finset.max'_mem _ _))
          have hz₁_lt_B : ∀ w ∈ B ⟨2 * j.1 + 1, by omega⟩, z₁_fn j < w := fun w hw ↦
            hB_lt ⟨2 * j.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
              _ (Finset.max'_mem _ _) w hw
          have hY_ne : (Y j).Nonempty := Finset.insert_nonempty _ _
          have hY_min : (Y j).min' hY_ne = z₀_fn j := by
            apply le_antisymm
            · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
            · refine (Finset.le_min'_iff _ _).mpr fun w hw ↦ ?_
              simp only [Y, Finset.mem_insert] at hw
              rcases hw with rfl | rfl | hwB
              · exact le_rfl
              · exact hz₀_lt_z₁.le
              · exact (hz₀_lt_z₁.trans (hz₁_lt_B w hwB)).le
          have hY_erase : (Y j).erase (z₀_fn j) =
              insert (z₁_fn j) (B ⟨2 * j.1 + 1, by omega⟩) := by
            refine Finset.erase_insert fun hmem ↦ ?_
            simp only [Finset.mem_insert] at hmem
            rcases hmem with h1 | h2
            · exact hz₀_lt_z₁.ne h1
            · exact (hz₀_lt_z₁.trans (hz₁_lt_B _ h2)).false
          have hB1_succ := hB_large ⟨2 * j.1 + 1, by omega⟩
          rw [Nat.cast_succ, Finset.isKSLarge_omega0_opow_succ_iff] at hB1_succ
          obtain ⟨_, hB1_erase⟩ := hB1_succ
          have hz₁_le_minB1 : z₁_fn j ≤ (B ⟨2 * j.1 + 1, by omega⟩).min' (hBne _) :=
            (hz₁_lt_B _ (Finset.min'_mem _ _)).le
          have hB1_z₁ : Finset.IsKSLarge
              ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) * (Nat.cast (z₁_fn j) : Ordinal.{u}))
              (B ⟨2 * j.1 + 1, by omega⟩) := by
            have h1 : Finset.IsKSLarge
                ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) *
                  (Nat.cast ((B ⟨2 * j.1 + 1, by omega⟩).min' (hBne _)) : Ordinal.{u}))
                (B ⟨2 * j.1 + 1, by omega⟩) :=
              hB1_erase.mono_subset (omega0_opow_mul_lt_eps m _) (Finset.erase_subset _ _)
            rcases Nat.eq_zero_or_pos (z₁_fn j) with hz10 | hz1_pos
            · rw [hz10, Nat.cast_zero, mul_zero]; exact Finset.isKSLarge_zero _
            · set mB := (B ⟨2 * j.1 + 1, by omega⟩).min' (hBne _)
              have hdiff : mB = z₁_fn j + (mB - z₁_fn j) := by omega
              rcases eq_or_ne (mB - z₁_fn j) 0 with hd0 | hd_pos
              · have heq : mB = z₁_fn j := by omega
                rwa [← heq]
              · obtain ⟨P₀, _, hP₀_sub, _, _, hP₀_large, _⟩ :=
                  block_of_omega0_opow_mul_split hz1_pos (by omega : 1 ≤ mB - z₁_fn j)
                    (fun w hw ↦ hX_pos w (hB_sub _ hw)) (hdiff ▸ h1)
                exact hP₀_large.mono_subset (omega0_opow_mul_lt_eps m (z₁_fn j)) hP₀_sub
          have hinner_large : Finset.IsKSLarge
              ((Ordinal.omega0.{u}) ^ ((m + 1 : ℕ) : Ordinal.{u}))
              (insert (z₁_fn j) (B ⟨2 * j.1 + 1, by omega⟩)) := by
            rw [Nat.cast_succ, Finset.isKSLarge_omega0_opow_succ_iff]
            have hne1 : (insert (z₁_fn j) (B ⟨2 * j.1 + 1, by omega⟩)).Nonempty :=
              Finset.insert_nonempty _ _
            have hmin1 : (insert (z₁_fn j) (B ⟨2 * j.1 + 1, by omega⟩)).min' hne1 = z₁_fn j := by
              apply le_antisymm
              · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
              · exact (Finset.le_min'_iff _ _).mpr fun w hw ↦ by
                  rcases Finset.mem_insert.mp hw with rfl | hwB
                  · exact le_rfl
                  · exact (hz₁_lt_B w hwB).le
            have herase1 : (insert (z₁_fn j) (B ⟨2 * j.1 + 1, by omega⟩)).erase (z₁_fn j) =
                B ⟨2 * j.1 + 1, by omega⟩ :=
              Finset.erase_insert fun hmem ↦ (hz₁_lt_B _ hmem).false
            refine ⟨hne1, ?_⟩
            rw [hmin1, herase1]
            exact hB1_z₁
          rw [Finset.isKSLarge_add_one_iff
            (Ordinal.omega0_opow_lt_epsilon0
              ((Ordinal.natCast_lt_omega0 (m + 1)).trans (Ordinal.omega0_lt_epsilon 0)))]
          refine ⟨hY_ne, ?_⟩
          rw [hY_min, hY_erase]
          exact hinner_large
      · have hXmin_ge : k ^ R ≤ X.min' hXne := hmin hXne
        have hR_le_Xmin : R ≤ X.min' hXne := by
          calc R ≤ 2 * R := by omega
            _ ≤ 2 ^ R := two_mul_le_two_pow R
            _ ≤ k ^ R := Nat.pow_le_pow_left hk2 R
            _ ≤ X.min' hXne := hXmin_ge
        let z₀R : Fin R := ⟨0, by omega⟩
        let reqCount : Fin R → ℕ := fun i ↦
          if h0 : i.1 = 0 then 2 else (B ⟨i.1 - 1, by omega⟩).max' (hBne _)
        have hreq_ge2 : ∀ i : Fin R, 2 ≤ reqCount i := by
          intro i
          dsimp only [reqCount]
          split_ifs with h0
          · exact le_rfl
          · have hlt : (B z₀R).min' (hBne z₀R) ≤ (B ⟨i.1 - 1, by omega⟩).max' (hBne _) := by
              rcases eq_or_lt_of_le (Nat.zero_le (i.1 - 1)) with heq | hpos
              · have h0_eq : (⟨i.1 - 1, by omega⟩ : Fin R) = z₀R := Fin.ext heq.symm
                rw [h0_eq]; exact Finset.min'_le_max' _ _
              · exact (hB_lt z₀R ⟨i.1 - 1, by omega⟩ (Fin.mk_lt_mk.mpr hpos)
                  _ (Finset.min'_mem _ _) _ (Finset.max'_mem _ _)).le
            have hB0_ge : 4 ≤ (B z₀R).min' (hBne z₀R) := by
              calc 4 = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ R := Nat.pow_le_pow_right Nat.zero_lt_two hR2
                _ ≤ k ^ R := Nat.pow_le_pow_left hk2 R
                _ ≤ X.min' hXne := hXmin_ge
                _ ≤ (B z₀R).min' (hBne z₀R) :=
                    Finset.min'_le X _ (hB_sub z₀R (Finset.min'_mem _ _))
            omega
        have hbuild : ∀ t (ht : t ≤ R),
            ∃ Z_tail : ∀ i : Fin R, R - t ≤ i.1 → Finset ℕ,
              (∀ i hi, Z_tail i hi ⊆ B i) ∧
              (∀ i hi, Finset.IsKSLarge
                ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) *
                  (Nat.cast (reqCount i) : Ordinal.{u})) (Z_tail i hi)) ∧
              (∀ i hi (hZne : (Z_tail i hi).Nonempty) j hj (hZjne : (Z_tail j hj).Nonempty),
                i < j → ∀ x ∈ Z_tail i hi, ∀ y ∈ Z_tail j hj,
                  f x y = f ((Z_tail i hi).min' hZne) ((Z_tail j hj).min' hZjne)) ∧
              (∀ i hi (hZne : (Z_tail i hi).Nonempty) (r : Fin R),
                r < i → ∀ u ∈ B r, ∀ x ∈ Z_tail i hi,
                  f u x = f u ((Z_tail i hi).min' hZne)) := by
          intro t
          induction t with
          | zero =>
            intro _
            exact ⟨fun (i : Fin R) hi ↦ absurd hi (by have := i.2; omega),
              fun (i : Fin R) hi ↦ absurd hi (by have := i.2; omega),
              fun (i : Fin R) hi ↦ absurd hi (by have := i.2; omega),
              fun (i : Fin R) hi _ _ _ _ ↦ absurd hi (by have := i.2; omega),
              fun (i : Fin R) hi _ _ _ _ _ _ ↦ absurd hi (by have := i.2; omega)⟩
          | succ t iht =>
            intro ht
            obtain ⟨Z_prev, hZp_sub, hZp_large, hZp_right, hZp_left⟩ := iht (by omega)
            let i₀ : Fin R := ⟨R - (t + 1), by omega⟩
            have hj_bound : ∀ j : {j : Fin R // i₀ < j}, R - t ≤ j.1.1 := fun j ↦ by
              have hlt : i₀.1 < j.1.1 := j.2
              have hjR : j.1.1 < R := j.1.2
              change R - (t + 1) < j.1.1 at hlt
              omega
            let hZp_ne : ∀ j : {j : Fin R // i₀ < j}, (Z_prev j.1 (hj_bound j)).Nonempty :=
              fun j ↦ isKSLarge_omega0_opow_mul_nonempty (by have := hreq_ge2 j.1; omega)
                (hZp_large j.1 (hj_bound j))
            let prefix_B : Finset ℕ :=
              Finset.univ.biUnion fun r : Fin i₀.1 ↦ B ⟨r.1, by omega⟩
            let colType := ({u : ℕ // u ∈ prefix_B} → Fin k) ×
              ({j : Fin R // i₀ < j} → Fin k)
            let g_i : ℕ → colType := fun x ↦
              (fun u ↦ f u.1 x,
               fun j ↦ f x ((Z_prev j.1 (hj_bound j)).min' (hZp_ne j)))
            let C_exp : ℕ := prefix_B.card + (R - (i₀.1 + 1))
            let C_card : ℕ := k ^ C_exp
            have hC_card_eq : Fintype.card colType = C_card := by
              dsimp only [colType, C_card, C_exp]
              rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
                Fintype.card_coe, Fintype.card_subtype, ← pow_add]
              congr 2
              have heq : (Finset.univ.filter fun j : Fin R ↦ i₀ < j) =
                  (Finset.Ico (i₀.1 + 1) R).attachFin (fun a ha ↦ (Finset.mem_Ico.mp ha).2) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
                  Finset.mem_Ico, Fin.lt_def]
                omega
              rw [heq, Finset.card_attachFin, Nat.card_Ico]
            have hC_pos : 1 ≤ C_card := Nat.one_le_pow C_exp k hk
            have hBi₀_succ := hB_large i₀
            rw [Nat.cast_succ, Finset.isKSLarge_omega0_opow_succ_iff] at hBi₀_succ
            obtain ⟨_, hBi₀_erase⟩ := hBi₀_succ
            have hreq_mul_le : reqCount i₀ * C_card ≤ (B i₀).min' (hBne i₀) := by
              dsimp only [reqCount]
              split_ifs with hi₀0
              · have hpref0 : prefix_B.card = 0 := by
                  rw [Finset.card_eq_zero]
                  ext u
                  simp only [prefix_B, Finset.mem_biUnion, Finset.mem_univ, true_and,
                    Finset.notMem_empty, iff_false, not_exists]
                  intro r
                  have hr := r.2
                  omega
                have hcexp : C_exp = R - 1 := by dsimp [C_exp]; omega
                dsimp only [C_card]
                rw [hcexp]
                calc 2 * k ^ (R - 1) ≤ k * k ^ (R - 1) :=
                      Nat.mul_le_mul_right _ hk2
                  _ = k ^ (R - 1 + 1) := (pow_succ' k (R - 1)).symm
                  _ = k ^ R := by congr 1; omega
                  _ ≤ X.min' hXne := hXmin_ge
                  _ ≤ (B i₀).min' (hBne i₀) :=
                      Finset.min'_le X _ (hB_sub i₀ (Finset.min'_mem _ _))
              · let prev : Fin R := ⟨i₀.1 - 1, by omega⟩
                set M : ℕ := (B prev).max' (hBne prev)
                have hpref_sub : prefix_B ⊆ Finset.Icc (X.min' hXne) M := by
                  intro u hu
                  rcases Finset.mem_biUnion.mp hu with ⟨r, _, hur⟩
                  rw [Finset.mem_Icc]
                  refine ⟨Finset.min'_le X u (hB_sub _ hur), ?_⟩
                  have hr_le : r.1 ≤ prev.1 := by have := r.2; change r.1 ≤ i₀.1 - 1; omega
                  rcases eq_or_lt_of_le hr_le with heq | hlt
                  · have hr_eq : (⟨r.1, by omega⟩ : Fin R) = prev := Fin.ext heq
                    rw [hr_eq] at hur
                    exact Finset.le_max' (B prev) u hur
                  · exact (hB_lt ⟨r.1, by omega⟩ prev (Fin.mk_lt_mk.mpr hlt) u hur M
                      (Finset.max'_mem _ _)).le
                have hpref_card : C_exp ≤ M := by
                  have hc1 := Finset.card_le_card hpref_sub
                  rw [Nat.card_Icc] at hc1
                  have hM_mem : M ∈ X := hB_sub prev (Finset.max'_mem _ _)
                  have hXmin_le_M : X.min' hXne ≤ M := Finset.min'_le X M hM_mem
                  have hi₀_lt : i₀.1 < R := i₀.2
                  dsimp [C_exp]
                  omega
                have hM_mem : M ∈ X := hB_sub prev (Finset.max'_mem _ _)
                have hBi₀_mem : (B i₀).min' (hBne i₀) ∈ X := hB_sub i₀ (Finset.min'_mem _ _)
                have hprev_lt_i₀ : prev < i₀ :=
                  Fin.mk_lt_mk.mpr (by change i₀.1 - 1 < i₀.1; omega)
                have hM_lt : M < (B i₀).min' (hBne i₀) :=
                  hB_lt prev i₀ hprev_lt_i₀ M (Finset.max'_mem _ _) _ (Finset.min'_mem _ _)
                calc M * C_card = M * k ^ C_exp := rfl
                  _ ≤ M * k ^ M :=
                      Nat.mul_le_mul_left M (Nat.pow_le_pow_right hk hpref_card)
                  _ ≤ (B i₀).min' (hBne i₀) :=
                      (hsparse M hM_mem _ hBi₀_mem hM_lt).le
            have herase_large : Finset.IsKSLarge
                ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) *
                  (Nat.cast (reqCount i₀ * C_card) : Ordinal.{u}))
                ((B i₀).erase ((B i₀).min' (hBne i₀))) := by
              set bmin := (B i₀).min' (hBne i₀)
              rcases eq_or_ne (bmin - reqCount i₀ * C_card) 0 with hd0 | hd_pos
              · have heq : bmin = reqCount i₀ * C_card := by omega
                rwa [← heq]
              · have heq : bmin = reqCount i₀ * C_card + (bmin - reqCount i₀ * C_card) := by omega
                have hEr := hBi₀_erase
                conv_lhs at hEr => rw [heq]
                obtain ⟨P₀, _, hP₀_sub, _, _, hP₀_large, _⟩ :=
                  block_of_omega0_opow_mul_split
                    (Nat.mul_pos (by have := hreq_ge2 i₀; omega) hC_pos)
                    (by omega : 1 ≤ bmin - reqCount i₀ * C_card)
                    (fun w hw ↦ hX_pos w (hB_sub i₀ (Finset.mem_of_mem_erase hw))) hEr
                exact hP₀_large.mono_subset
                  (omega0_opow_mul_lt_eps m (reqCount i₀ * C_card)) hP₀_sub
            let equivC : colType ≃ Fin C_card := Fintype.equivFinOfCardEq hC_card_eq
            obtain ⟨Z₀, hZ₀_sub, c_col, hZ₀_large, hZ₀_hom⟩ :=
              pigeonhole_principle_enhanced_one (by have := hreq_ge2 i₀; omega) hC_pos
                herase_large (fun x ↦ equivC (g_i x))
            have hZ₀_B : Z₀ ⊆ B i₀ := hZ₀_sub.trans (Finset.erase_subset _ _)
            have hZ₀_hom' : ∀ x ∈ Z₀, g_i x = equivC.symm c_col := fun x hx ↦
              equivC.injective (by simp [hZ₀_hom x hx])
            let Z_new : ∀ i : Fin R, R - (t + 1) ≤ i.1 → Finset ℕ := fun i hi ↦
              if heq : i.1 = R - (t + 1) then Z₀
              else Z_prev i (by omega)
            have hZ_new_i₀ : ∀ hi, Z_new i₀ hi = Z₀ := by
              intro hi
              dsimp only [Z_new]
              split_ifs with h
              · rfl
              · exact absurd rfl h
            have hZ_new_ne : ∀ i hi (hne : i.1 ≠ R - (t + 1)),
                Z_new i hi = Z_prev i (by omega) :=
              fun i hi hne ↦ by dsimp only [Z_new]; exact dite_eq_right (fun h ↦ absurd h hne)
            refine ⟨Z_new, ?_, ?_, ?_, ?_⟩
            · intro i hi
              by_cases heq : i.1 = R - (t + 1)
              · have hi_eq : i = i₀ := Fin.ext heq
                subst hi_eq; rw [hZ_new_i₀ hi]; exact hZ₀_B
              · rw [hZ_new_ne i hi heq]; exact hZp_sub i (by omega)
            · intro i hi
              by_cases heq : i.1 = R - (t + 1)
              · have hi_eq : i = i₀ := Fin.ext heq
                subst hi_eq; rw [hZ_new_i₀ hi]; exact hZ₀_large
              · rw [hZ_new_ne i hi heq]; exact hZp_large i (by omega)
            · intro i hi hZne j hj hZjne hij x hx y hy
              by_cases heqi : i.1 = R - (t + 1)
              · have hi_eq : i = i₀ := Fin.ext heqi
                subst hi_eq
                have heqj : j.1 ≠ R - (t + 1) := by
                  have hlt : i₀.1 < j.1 := hij
                  change R - (t + 1) < j.1 at hlt
                  omega
                have hj_gt : i₀ < j := hij
                have hj' : R - t ≤ j.1 := by omega
                have hZne0 : Z₀.Nonempty := hZ_new_i₀ hi ▸ hZne
                have hZjne' : (Z_prev j hj').Nonempty := hZ_new_ne j hj heqj ▸ hZjne
                have hx0 : x ∈ Z₀ := hZ_new_i₀ hi ▸ hx
                have hy' : y ∈ Z_prev j hj' := hZ_new_ne j hj heqj ▸ hy
                have hmin_eq_i : (Z_new i₀ hi).min' hZne = Z₀.min' hZne0 := by
                  congr 1; exact hZ_new_i₀ hi
                have hmin_eq_j : (Z_new j hj).min' hZjne = (Z_prev j hj').min' hZjne' := by
                  congr 1; exact hZ_new_ne j hj heqj
                rw [hmin_eq_i, hmin_eq_j]
                have hgx := hZ₀_hom' x hx0
                have hgm := hZ₀_hom' (Z₀.min' hZne0) (Finset.min'_mem _ hZne0)
                have hfx_min : f x ((Z_prev j hj').min' hZjne') =
                    f (Z₀.min' hZne0) ((Z_prev j hj').min' hZjne') :=
                  congrFun (congrArg Prod.snd (hgx.trans hgm.symm)) ⟨j, hj_gt⟩
                have hfy_min : f x y = f x ((Z_prev j hj').min' hZjne') :=
                  hZp_left j hj' hZjne' i₀ hj_gt x (hZ₀_B hx0) y hy'
                exact hfy_min.trans hfx_min
              · have heqj : j.1 ≠ R - (t + 1) := by
                  have hlt : i.1 < j.1 := hij
                  omega
                have hi' : R - t ≤ i.1 := by omega
                have hj' : R - t ≤ j.1 := by omega
                have hZne' : (Z_prev i hi').Nonempty := hZ_new_ne i hi heqi ▸ hZne
                have hZjne' : (Z_prev j hj').Nonempty := hZ_new_ne j hj heqj ▸ hZjne
                have hx' : x ∈ Z_prev i hi' := hZ_new_ne i hi heqi ▸ hx
                have hy' : y ∈ Z_prev j hj' := hZ_new_ne j hj heqj ▸ hy
                have hmin_eq_i : (Z_new i hi).min' hZne = (Z_prev i hi').min' hZne' := by
                  congr 1; exact hZ_new_ne i hi heqi
                have hmin_eq_j : (Z_new j hj).min' hZjne = (Z_prev j hj').min' hZjne' := by
                  congr 1; exact hZ_new_ne j hj heqj
                rw [hmin_eq_i, hmin_eq_j]
                exact hZp_right i hi' hZne' j hj' hZjne' hij x hx' y hy'
            · intro i hi hZne r hri u hu x hx
              by_cases heqi : i.1 = R - (t + 1)
              · have hi_eq : i = i₀ := Fin.ext heqi
                subst hi_eq
                have hZne0 : Z₀.Nonempty := hZ_new_i₀ hi ▸ hZne
                have hx0 : x ∈ Z₀ := hZ_new_i₀ hi ▸ hx
                have hmin_eq_i : (Z_new i₀ hi).min' hZne = Z₀.min' hZne0 := by
                  congr 1; exact hZ_new_i₀ hi
                rw [hmin_eq_i]
                have hu_pref : u ∈ prefix_B :=
                  Finset.mem_biUnion.mpr ⟨⟨r.1, hri⟩, Finset.mem_univ _, hu⟩
                have hgx := hZ₀_hom' x hx0
                have hgm := hZ₀_hom' (Z₀.min' hZne0) (Finset.min'_mem _ hZne0)
                exact congrFun (congrArg Prod.fst (hgx.trans hgm.symm)) ⟨u, hu_pref⟩
              · have hi' : R - t ≤ i.1 := by omega
                have hZne' : (Z_prev i hi').Nonempty := hZ_new_ne i hi heqi ▸ hZne
                have hx' : x ∈ Z_prev i hi' := hZ_new_ne i hi heqi ▸ hx
                have hmin_eq_i : (Z_new i hi).min' hZne = (Z_prev i hi').min' hZne' := by
                  congr 1; exact hZ_new_ne i hi heqi
                rw [hmin_eq_i]
                exact hZp_left i hi' hZne' r hri u hu x hx'
        obtain ⟨Z_all, hZ_sub, hZ_large, hZ_right, _⟩ := hbuild R le_rfl
        let Z : Fin R → Finset ℕ := fun i ↦ Z_all i (by omega)
        have hZne : ∀ i : Fin R, (Z i).Nonempty := fun i ↦
          isKSLarge_omega0_opow_mul_nonempty (by have := hreq_ge2 i; omega) (hZ_large i (by omega))
        let f_blk : ℕ → ℕ → Fin k := fun a b ↦
          if ha : a < R then
            if hb : b < R then f ((Z ⟨a, ha⟩).min' (hZne _)) ((Z ⟨b, hb⟩).min' (hZne _))
            else ⟨0, hk⟩
          else ⟨0, hk⟩
        have hR_card : (Finset.range R).card = R := Finset.card_range R
        obtain ⟨I, hIsub, hIcard, c, hc⟩ :=
          exists_homogeneous_of_ramseyNumber_le (le_of_eq hR_card.symm) f_blk
        let embI : Fin (2 * d) ↪o ℕ := I.orderEmbOfFin hIcard
        let idx : Fin (2 * d) → Fin R := fun s ↦
          ⟨embI s, Finset.mem_range.mp (hIsub (Finset.orderEmbOfFin_mem I hIcard s))⟩
        have hidx_mono : StrictMono idx := fun s₁ s₂ hs ↦
          Fin.mk_lt_mk.mpr (embI.strictMono hs)
        have hZ_card2 : ∀ i : Fin R, 2 ≤ (Z i).card := by
          intro i
          have hreq2 := hreq_ge2 i
          obtain ⟨Q, hQ_sub, hQ_lt, hQ_large⟩ :=
            Finset.isKSLarge_omega0_opow_mul_iff.mp (hZ_large i (by omega))
          obtain ⟨u, hu⟩ := isKSLarge_omega0_opow_nonempty (hQ_large ⟨0, by omega⟩)
          obtain ⟨v, hv⟩ := isKSLarge_omega0_opow_nonempty (hQ_large ⟨1, by omega⟩)
          have huv : u < v :=
            hQ_lt ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by decide)) u hu v hv
          have hpair_sub : ({u, v} : Finset ℕ) ⊆ Z i :=
            Finset.insert_subset (hQ_sub _ hu) (Finset.singleton_subset_iff.mpr (hQ_sub _ hv))
          have hcard := Finset.card_le_card hpair_sub
          rw [Finset.card_pair huv.ne] at hcard
          exact hcard
        let z₁_fn : Fin d → ℕ := fun j ↦ (Z (idx ⟨2 * j.1, by omega⟩)).max' (hZne _)
        let z₀_fn : Fin d → ℕ := fun j ↦
          ((Z (idx ⟨2 * j.1, by omega⟩)).erase (z₁_fn j)).max' (by
            refine Finset.card_pos.mp ?_
            rw [Finset.card_erase_of_mem (Finset.max'_mem _ _)]
            have h2 := hZ_card2 (idx ⟨2 * j.1, by omega⟩)
            omega)
        let Y : Fin d → Finset ℕ := fun j ↦
          insert (z₀_fn j) (insert (z₁_fn j) (Z (idx ⟨2 * j.1 + 1, by omega⟩)))
        refine ⟨Y, c, ?_, ?_, ?_, ?_⟩
        · intro j x hx
          simp only [Y, Finset.mem_insert] at hx
          rcases hx with rfl | rfl | hxZ
          · exact hB_sub _ (hZ_sub _ _ (Finset.mem_of_mem_erase (Finset.max'_mem _ _)))
          · exact hB_sub _ (hZ_sub _ _ (Finset.max'_mem _ _))
          · exact hB_sub _ (hZ_sub _ _ hxZ)
        · intro j₁ j₂ hj x hx y hy
          have hZ_lt : ∀ i₁ i₂ : Fin R, i₁ < i₂ → Finset.StrictBlockLT (Z i₁) (Z i₂) :=
            fun i₁ i₂ hi a ha b hb ↦
              hB_lt i₁ i₂ hi a (hZ_sub i₁ _ ha) b (hZ_sub i₂ _ hb)
          have hmax_le : ∀ w ∈ Y j₁,
              w ≤ (Z (idx ⟨2 * j₁.1 + 1, by omega⟩)).max' (hZne _) := by
            intro w hw
            simp only [Y, Finset.mem_insert] at hw
            rcases hw with rfl | rfl | hwZ
            · have hz₀_lt : z₀_fn j₁ < z₁_fn j₁ :=
                lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_of_mem_erase (Finset.max'_mem _ _)))
                  (Finset.ne_of_mem_erase (Finset.max'_mem _ _))
              exact (hz₀_lt.trans (hZ_lt _ _ (hidx_mono (Fin.mk_lt_mk.mpr (by omega)))
                _ (Finset.max'_mem _ _) _ (Finset.max'_mem _ _))).le
            · exact (hZ_lt _ _ (hidx_mono (Fin.mk_lt_mk.mpr (by omega)))
                _ (Finset.max'_mem _ _) _ (Finset.max'_mem _ _)).le
            · exact Finset.le_max' _ w hwZ
          have hmin_ge : (Z (idx ⟨2 * j₂.1, by omega⟩)).min' (hZne _) ≤ y := by
            simp only [Y, Finset.mem_insert] at hy
            rcases hy with rfl | rfl | hyZ
            · exact Finset.min'_le _ _ (Finset.mem_of_mem_erase (Finset.max'_mem _ _))
            · exact Finset.min'_le _ _ (Finset.max'_mem _ _)
            · exact (hZ_lt _ _ (hidx_mono (Fin.mk_lt_mk.mpr (by omega)))
                _ (Finset.min'_mem _ _) y hyZ).le
          exact lt_of_le_of_lt (hmax_le x hx) (lt_of_lt_of_le
            (hZ_lt _ _ (hidx_mono (Fin.mk_lt_mk.mpr (by omega)))
              _ (Finset.max'_mem _ _) _ (Finset.min'_mem _ _)) hmin_ge)
        · intro j
          have hz₀_lt_z₁ : z₀_fn j < z₁_fn j :=
            lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_of_mem_erase (Finset.max'_mem _ _)))
              (Finset.ne_of_mem_erase (Finset.max'_mem _ _))
          have hz₁_lt_Z : ∀ w ∈ Z (idx ⟨2 * j.1 + 1, by omega⟩), z₁_fn j < w := fun w hw ↦
            hB_lt _ _ (hidx_mono (Fin.mk_lt_mk.mpr (by omega)))
              _ (hZ_sub _ _ (Finset.max'_mem _ _)) w (hZ_sub _ _ hw)
          have hY_ne : (Y j).Nonempty := Finset.insert_nonempty _ _
          have hY_min : (Y j).min' hY_ne = z₀_fn j := by
            apply le_antisymm
            · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
            · refine (Finset.le_min'_iff _ _).mpr fun w hw ↦ ?_
              simp only [Y, Finset.mem_insert] at hw
              rcases hw with rfl | rfl | hwZ
              · exact le_rfl
              · exact hz₀_lt_z₁.le
              · exact (hz₀_lt_z₁.trans (hz₁_lt_Z w hwZ)).le
          have hY_erase : (Y j).erase (z₀_fn j) =
              insert (z₁_fn j) (Z (idx ⟨2 * j.1 + 1, by omega⟩)) := by
            refine Finset.erase_insert fun hmem ↦ ?_
            simp only [Finset.mem_insert] at hmem
            rcases hmem with h1 | h2
            · exact hz₀_lt_z₁.ne h1
            · exact (hz₀_lt_z₁.trans (hz₁_lt_Z _ h2)).false
          let i_next := idx ⟨2 * j.1 + 1, by omega⟩
          have hi_next_pos : i_next.1 ≠ 0 := by
            have hlt : (⟨2 * j.1, by omega⟩ : Fin (2 * d)) < ⟨2 * j.1 + 1, by omega⟩ :=
              Fin.mk_lt_mk.mpr (by omega)
            have hlt' := hidx_mono hlt
            omega
          have hreq_eq : reqCount i_next =
              (B ⟨i_next.1 - 1, by omega⟩).max' (hBne _) := by
            dsimp only [reqCount]
            split_ifs with h0
            · exact absurd h0 hi_next_pos
            · rfl
          have hz₁_le_req : z₁_fn j ≤ reqCount i_next := by
            rw [hreq_eq]
            have hle_idx : (idx ⟨2 * j.1, by omega⟩).1 ≤ i_next.1 - 1 := by
              have hlt : (⟨2 * j.1, by omega⟩ : Fin (2 * d)) < ⟨2 * j.1 + 1, by omega⟩ :=
                Fin.mk_lt_mk.mpr (by omega)
              have hlt' := hidx_mono hlt
              omega
            rcases eq_or_lt_of_le hle_idx with heq | hlt
            · have hfin_eq : idx ⟨2 * j.1, by omega⟩ = ⟨i_next.1 - 1, by omega⟩ := Fin.ext heq
              have hmem_B : z₁_fn j ∈ B ⟨i_next.1 - 1, by omega⟩ :=
                hfin_eq ▸ hZ_sub _ _ (Finset.max'_mem _ _)
              exact Finset.le_max' _ _ hmem_B
            · exact (hB_lt _ _ (Fin.mk_lt_mk.mpr hlt)
                _ (hZ_sub _ _ (Finset.max'_mem _ _)) _ (Finset.max'_mem _ _)).le
          have hZ_z₁ : Finset.IsKSLarge
              ((Ordinal.omega0.{u}) ^ (m : Ordinal.{u}) * (Nat.cast (z₁_fn j) : Ordinal.{u}))
              (Z i_next) := by
            have h1 := hZ_large i_next (by omega)
            rcases Nat.eq_zero_or_pos (z₁_fn j) with hz10 | hz1_pos
            · rw [hz10, Nat.cast_zero, mul_zero]; exact Finset.isKSLarge_zero _
            · rcases eq_or_ne (reqCount i_next - z₁_fn j) 0 with hd0 | hd_pos
              · have heq : reqCount i_next = z₁_fn j := by omega
                rwa [← heq]
              · have heq : reqCount i_next = z₁_fn j + (reqCount i_next - z₁_fn j) := by omega
                rw [heq] at h1
                obtain ⟨P₀, _, hP₀_sub, _, _, hP₀_large, _⟩ :=
                  block_of_omega0_opow_mul_split hz1_pos (by omega : 1 ≤ reqCount i_next - z₁_fn j)
                    (fun w hw ↦ hX_pos w (hB_sub i_next (hZ_sub i_next _ hw))) h1
                exact hP₀_large.mono_subset (omega0_opow_mul_lt_eps m (z₁_fn j)) hP₀_sub
          have hinner_large : Finset.IsKSLarge
              ((Ordinal.omega0.{u}) ^ ((m + 1 : ℕ) : Ordinal.{u}))
              (insert (z₁_fn j) (Z i_next)) := by
            rw [Nat.cast_succ, Finset.isKSLarge_omega0_opow_succ_iff]
            have hne1 : (insert (z₁_fn j) (Z i_next)).Nonempty := Finset.insert_nonempty _ _
            have hmin1 : (insert (z₁_fn j) (Z i_next)).min' hne1 = z₁_fn j := by
              apply le_antisymm
              · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
              · exact (Finset.le_min'_iff _ _).mpr fun w hw ↦ by
                  rcases Finset.mem_insert.mp hw with rfl | hwZ
                  · exact le_rfl
                  · exact (hz₁_lt_Z w hwZ).le
            have herase1 : (insert (z₁_fn j) (Z i_next)).erase (z₁_fn j) = Z i_next :=
              Finset.erase_insert fun hmem ↦ (hz₁_lt_Z _ hmem).false
            refine ⟨hne1, ?_⟩
            rw [hmin1, herase1]
            exact hZ_z₁
          rw [Finset.isKSLarge_add_one_iff
            (Ordinal.omega0_opow_lt_epsilon0
              ((Ordinal.natCast_lt_omega0 (m + 1)).trans (Ordinal.omega0_lt_epsilon 0)))]
          refine ⟨hY_ne, ?_⟩
          rw [hY_min, hY_erase]
          exact hinner_large
        · intro j₁ j₂ hj x hx y hy
          have hmem_pair : ∀ (j : Fin d) (w : ℕ), w ∈ Y j →
              ∃ s : Fin (2 * d), (s.1 = 2 * j.1 ∨ s.1 = 2 * j.1 + 1) ∧ w ∈ Z (idx s) := by
            intro j w hw
            simp only [Y, Finset.mem_insert] at hw
            rcases hw with rfl | rfl | hwZ
            · exact ⟨⟨2 * j.1, by omega⟩, Or.inl rfl,
                Finset.mem_of_mem_erase (Finset.max'_mem _ _)⟩
            · exact ⟨⟨2 * j.1, by omega⟩, Or.inl rfl, Finset.max'_mem _ _⟩
            · exact ⟨⟨2 * j.1 + 1, by omega⟩, Or.inr rfl, hwZ⟩
          obtain ⟨s₁, hs₁, hxZ⟩ := hmem_pair j₁ x hx
          obtain ⟨s₂, hs₂, hyZ⟩ := hmem_pair j₂ y hy
          have hs_lt : s₁ < s₂ := Fin.mk_lt_mk.mpr (by omega)
          have hidx_lt : idx s₁ < idx s₂ := hidx_mono hs_lt
          have h_eq1 := hZ_right (idx s₁) (by omega) (hZne _) (idx s₂) (by omega) (hZne _)
            hidx_lt x hxZ y hyZ
          have h_eq2 := hc (embI s₁) (Finset.orderEmbOfFin_mem I hIcard s₁)
            (embI s₂) (Finset.orderEmbOfFin_mem I hIcard s₂) (embI.strictMono hs_lt)
          have hs₁_lt : embI s₁ < R := (idx s₁).2
          have hs₂_lt : embI s₂ < R := (idx s₂).2
          simp only [f_blk, hs₁_lt, hs₂_lt, ↓reduceDIte] at h_eq2
          exact h_eq1.trans h_eq2

end GroupingPrinciple

end Papers.arxiv_2602_08778
