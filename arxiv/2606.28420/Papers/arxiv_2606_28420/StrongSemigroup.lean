module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. García-Marco, R. Tapia-Ramos, A.
   Vigneron-Tenorio, "A note on strong affine semigroups", arXiv:2606.28420,
   https://arxiv.org/abs/2606.28420. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.MonomialOrder
public import Papers.arxiv_2606_28420.Preliminaries

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# $\mathcal{C}$-Semigroups, Strong Semigroups, $R(E)$, and Frobenius Elements

This module formalizes finite-complement submonoid generation, gap sets $\mathcal{H}(S)$,
$\mathcal{C}$-semigroups, genus $\mathrm{g}(S)$, the maximal semigroup $R(E)$, strong affine
semigroups, the family $\mathcal{ST}(E)$, monomial orders on $\mathbb{N}^p$, and the Frobenius
element $\mathrm{Fb}_E(S)$ from Section 2 (`sec:Preli`) of *A note on strong affine semigroups*
(`arXiv:2606.28420`).

## Main declarations

- `coordSum`, `fg_of_le_of_finite_sdiff`: coordinate sum and finite-generation inheritance for
  finite-complement submonoids of finitely generated submonoids of $\mathbb{N}^p$.
- `gaps`, `IsCSemigroup`, `genus`: gap set $\mathcal{H}(S)$, $\mathcal{C}$-semigroup predicate,
  and genus $\mathrm{g}(S)$.
- `bigSemigroup`: the maximal semigroup $R(E) = \{0\} \cup (E + \mathcal{C}(E))$.
- `IsStrong`, `ST`: strong affine semigroup predicate and the family $\mathcal{ST}(E)$.
- `monoLT`, `monoLE`, `withBotMonoLT`, `fbVal`, `fbElem`: monomial orders on $\mathbb{N}^p$
  and the Frobenius element $\mathrm{Fb}_E(S)$.

## Source correspondence

- `Strong_arXiv.tex`, Section 2, lines 107–113.

## Formalization Notes

None for this module.
-/

public section

namespace Papers.arxiv_2606_28420

open Algebra Function

/-! ### Coordinate Sums and Finite-Complement Submonoids -/

section FiniteComplement

/-- Sum of coordinates `|x| = ∑ i, x i` on `Fin p → ℕ`. -/
def coordSum {p : ℕ} (x : Fin p → ℕ) : ℕ := ∑ i : Fin p, x i

theorem coordSum_def {p : ℕ} (x : Fin p → ℕ) : coordSum x = ∑ i : Fin p, x i := by rw [coordSum]

@[simp]
lemma coordSum_zero (p : ℕ) : coordSum (0 : Fin p → ℕ) = 0 := by simp [coordSum]

@[simp]
lemma coordSum_add {p : ℕ} (x y : Fin p → ℕ) : coordSum (x + y) = coordSum x + coordSum y := by
  simp [coordSum, Finset.sum_add_distrib]

lemma coordSum_nsmul {p : ℕ} (n : ℕ) (x : Fin p → ℕ) : coordSum (n • x) = n * coordSum x := by
  simp [coordSum, Finset.mul_sum]

theorem coordSum_eq_zero_iff {p : ℕ} {x : Fin p → ℕ} : coordSum x = 0 ↔ x = 0 := by
  simp only [coordSum, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left]
  exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩

theorem coordSum_pos_iff {p : ℕ} {x : Fin p → ℕ} : 0 < coordSum x ↔ x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, coordSum_eq_zero_iff]

theorem finite_coordSum_le (p N : ℕ) : {x : Fin p → ℕ | coordSum x ≤ N}.Finite := by
  have hsub : {x : Fin p → ℕ | coordSum x ≤ N} ⊆
      Set.range (fun f : Fin p → Fin (N + 1) ↦ fun i ↦ (f i).1) := by
    intro x hx
    refine ⟨fun i ↦ ⟨x i, Nat.lt_succ_of_le ?_⟩, rfl⟩
    exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hx
  exact (Set.finite_range _).subset hsub

/-- Any submonoid `S ≤ C` with finite complement in a finitely generated submonoid
`C ≤ Fin p → ℕ` is finitely generated. -/
theorem fg_of_le_of_finite_sdiff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hle : S ≤ C) (hC : C.FG)
    (hfin : ((C : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))).Finite) :
    S.FG := by
  classical
  obtain ⟨G0, hG0⟩ := AddSubmonoid.isAddFG_iff.mp hC
  let G : Finset (Fin p → ℕ) := G0.erase 0
  have hG_gen : AddSubmonoid.closure (G : Set (Fin p → ℕ)) = C := by
    refine le_antisymm
      (hG0 ▸ AddSubmonoid.closure_mono (Finset.coe_subset.mpr (Finset.erase_subset 0 G0))) ?_
    rw [← hG0, AddSubmonoid.closure_le]
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; exact AddSubmonoid.zero_mem _
    · exact AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx0, hx⟩))
  have hG_ne : ∀ g : G, g.1 ≠ 0 := fun g ↦ (Finset.mem_erase.mp g.2).1
  let H : Set (Fin p → ℕ) := (C : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))
  have hD : ∀ g : G, ∃ d : ℕ, 0 < d ∧ d • g.1 ∈ S := by
    intro g
    have hinj : Injective (fun n : ℕ ↦ n • g.1) := by
      intro m n hmn
      have hsum : m * coordSum g.1 = n * coordSum g.1 := by
        simpa only [coordSum_nsmul] using congrArg coordSum hmn
      exact mul_right_cancel₀ (coordSum_pos_iff.mpr (hG_ne g)).ne' hsum
    have hpre : {n : ℕ | 0 < n ∧ n • g.1 ∈ H}.Finite :=
      (hfin.preimage hinj.injOn).subset fun _ h ↦ h.2
    let bound := 1 + hpre.toFinset.sup (fun k : ℕ ↦ k)
    have hbound_pos : 0 < bound := Nat.add_pos_left one_pos _
    refine ⟨bound, hbound_pos, ?_⟩
    have hnot : bound ∉ hpre.toFinset := by
      intro hm
      have hle_sup := Finset.le_sup (f := fun k : ℕ ↦ k) hm
      dsimp only [bound] at hle_sup
      omega
    rw [Set.Finite.mem_toFinset] at hnot
    have hCmem : bound • g.1 ∈ C := C.nsmul_mem (hG_gen ▸ AddSubmonoid.subset_closure g.2) bound
    by_contra hnotS
    exact hnot ⟨hbound_pos, hCmem, hnotS⟩
  choose D hD_pos hD_mem using hD
  let M_H : ℕ := hfin.toFinset.sup coordSum
  let M_D : ℕ := Finset.univ.sup (fun g : G ↦ coordSum (D g • g.1))
  let B₁ : Set (Fin p → ℕ) :=
    Set.range (fun c : (∀ g : G, Fin (D g)) ↦ ∑ g : G, (c g).1 • g.1)
  let B₀ : Set (Fin p → ℕ) :=
    ((S : Set (Fin p → ℕ)) ∩ (B₁ ∪ {x | coordSum x ≤ M_D + M_H})) ∪
      Set.range (fun g : G ↦ D g • g.1)
  have hB₀_fin : B₀.Finite := by
    refine ((Set.finite_range _ |>.union (finite_coordSum_le p (M_D + M_H))).inter_of_right _).union
      (Set.finite_range _)
  have hB₀_sub : B₀ ⊆ (S : Set (Fin p → ℕ)) := by
    rintro x (⟨hxS, _⟩ | ⟨g, rfl⟩)
    · exact hxS
    · exact hD_mem g
  have h_gen : AddSubmonoid.closure (hB₀_fin.toFinset : Set (Fin p → ℕ)) = S := by
    refine le_antisymm (AddSubmonoid.closure_le.mpr (by simpa using hB₀_sub)) ?_
    have aux : ∀ n : ℕ, ∀ y : Fin p → ℕ, coordSum y = n → y ∈ S →
        y ∈ AddSubmonoid.closure (hB₀_fin.toFinset : Set (Fin p → ℕ)) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro y hyn hyS
        have hyC : y ∈ AddSubmonoid.closure (G : Set (Fin p → ℕ)) := hG_gen.symm ▸ hle hyS
        obtain ⟨c, -, hcy⟩ := AddSubmonoid.mem_closure_finset.mp hyC
        by_cases hsmall : ∀ g : G, c g.1 < D g
        · have hyB₁ : y ∈ B₁ := ⟨fun g ↦ ⟨c g.1, hsmall g⟩, by
            rw [← hcy, ← Finset.sum_coe_sort G]⟩
          exact AddSubmonoid.subset_closure (by simp [B₀, hyS, hyB₁])
        · push Not at hsmall
          obtain ⟨g, hcg⟩ := hsmall
          let y' : Fin p → ℕ := (c g.1 - D g) • g.1 + ∑ x ∈ G.erase g.1, c x • x
          have hy'_C : y' ∈ C := by
            rw [← hG_gen]
            refine AddSubmonoid.add_mem _
              (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure g.2) _) ?_
            exact AddSubmonoid.sum_mem _ fun x hx ↦
              AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Finset.mem_of_mem_erase hx)) _
          have hy_eq : D g • g.1 + y' = y := by
            dsimp only [y']
            rw [← add_assoc, ← add_nsmul, Nat.add_sub_of_le hcg]
            exact (Finset.add_sum_erase G (fun x ↦ c x • x) g.2).trans hcy
          by_cases hy'_S : y' ∈ S
          · have hdg_mem :
                D g • g.1 ∈ AddSubmonoid.closure (hB₀_fin.toFinset : Set (Fin p → ℕ)) :=
              AddSubmonoid.subset_closure (by simp [B₀])
            have hdg_pos : 0 < coordSum (D g • g.1) := by
              rw [coordSum_nsmul]
              exact Nat.mul_pos (hD_pos g) (coordSum_pos_iff.mpr (hG_ne g))
            have hy'_lt : coordSum y' < n := by
              have hsum := congrArg coordSum hy_eq
              rw [coordSum_add, hyn] at hsum
              omega
            rw [← hy_eq]
            exact AddSubmonoid.add_mem _ hdg_mem (ih (coordSum y') hy'_lt y' rfl hy'_S)
          · have hy'_H : y' ∈ H := ⟨hy'_C, hy'_S⟩
            have hy'_wt : coordSum y' ≤ M_H :=
              Finset.le_sup (f := coordSum) (hfin.mem_toFinset.mpr hy'_H)
            have hdg_wt : coordSum (D g • g.1) ≤ M_D :=
              Finset.le_sup (f := fun x : G ↦ coordSum (D x • x.1)) (Finset.mem_univ g)
            have hy_wt : coordSum y ≤ M_D + M_H := by
              have hsum := congrArg coordSum hy_eq
              rw [coordSum_add] at hsum
              omega
            exact AddSubmonoid.subset_closure (by simpa [B₀] using Or.inl ⟨hyS, Or.inr hy_wt⟩)
    exact fun y hy ↦ aux (coordSum y) y rfl hy
  exact AddSubmonoid.isAddFG_iff.mpr ⟨hB₀_fin.toFinset, h_gen⟩

end FiniteComplement

/-! ### $\mathcal{C}$-Semigroups, Gaps, Genus, $R(E)$, and $\mathcal{ST}(E)$ -/

section CSemigroupsAndST

/-- The gap set $\mathcal{H}(S) = \mathcal{C}(S) \setminus S$. -/
noncomputable def gaps {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  (intCone (S : Set (Fin p → ℕ)) : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))

theorem gaps_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    gaps S = (intCone (S : Set (Fin p → ℕ)) : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ)) := by
  rw [gaps]

lemma mem_gaps_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {x : Fin p → ℕ} :
    x ∈ gaps S ↔ x ∈ intCone (S : Set (Fin p → ℕ)) ∧ x ∉ S := by
  rw [gaps_def]
  exact Set.mem_sdiff _

/-- An affine semigroup `S` is a $\mathcal{C}$-semigroup if it is finitely generated and has finite
complement in $\mathcal{C}(S)$. -/
def IsCSemigroup {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) : Prop :=
  S.FG ∧ (gaps S).Finite

theorem isCSemigroup_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    IsCSemigroup S = (S.FG ∧ (gaps S).Finite) := by rw [IsCSemigroup]

lemma isCSemigroup_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} :
    IsCSemigroup S ↔ S.FG ∧ (gaps S).Finite := by rw [isCSemigroup_def]

/-- The genus $\mathrm{g}(S) = |\mathcal{H}(S)|$. -/
noncomputable def genus {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) : ℕ :=
  (gaps S).ncard

theorem genus_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    genus S = (gaps S).ncard := by rw [genus]

/-- The semigroup $R(E) = \{0\} \cup (E + \mathcal{C}(E))$. -/
noncomputable def bigSemigroup {p : ℕ} (E : Set (Fin p → ℕ)) : AddSubmonoid (Fin p → ℕ) where
  carrier := {x : Fin p → ℕ | x = 0 ∨ ∃ e ∈ E, ∃ c ∈ intCone E, x = e + c}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro x y (rfl | ⟨e₁, he₁, c₁, hc₁, rfl⟩) (rfl | ⟨e₂, he₂, c₂, hc₂, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨e₂, he₂, c₂, hc₂, zero_add _⟩
    · exact Or.inr ⟨e₁, he₁, c₁, hc₁, add_zero _⟩
    · exact Or.inr ⟨e₁, he₁, c₁ + (e₂ + c₂),
        (intCone E).add_mem hc₁ ((intCone E).add_mem (subset_intCone he₂) hc₂),
        add_assoc _ _ _⟩

theorem bigSemigroup_def {p : ℕ} (E : Set (Fin p → ℕ)) :
    (bigSemigroup E : Set (Fin p → ℕ)) =
      {x : Fin p → ℕ | x = 0 ∨ ∃ e ∈ E, ∃ c ∈ intCone E, x = e + c} := by
  rw [bigSemigroup]
  rfl

lemma mem_bigSemigroup_iff {p : ℕ} {E : Set (Fin p → ℕ)} {x : Fin p → ℕ} :
    x ∈ bigSemigroup E ↔ x = 0 ∨ ∃ e ∈ E, ∃ c ∈ intCone E, x = e + c := by
  change x ∈ (bigSemigroup E : Set (Fin p → ℕ)) ↔ _
  rw [bigSemigroup_def]
  rfl

theorem mem_bigSemigroup_iff_exists_le {p : ℕ} {E : Set (Fin p → ℕ)} {x : Fin p → ℕ} :
    x ∈ bigSemigroup E ↔ x = 0 ∨ ∃ e ∈ E, leMonoid (intCone E) e x := by
  simp [mem_bigSemigroup_iff, leMonoid_iff, eq_comm]

theorem bigSemigroup_le_intCone {p : ℕ} (E : Set (Fin p → ℕ)) :
    bigSemigroup E ≤ intCone E := by
  intro x hx
  rw [mem_bigSemigroup_iff] at hx
  rcases hx with rfl | ⟨e, he, c, hc, rfl⟩
  · exact (intCone E).zero_mem
  · exact (intCone E).add_mem (subset_intCone he) hc

theorem closure_le_bigSemigroup {p : ℕ} (E : Set (Fin p → ℕ)) :
    AddSubmonoid.closure E ≤ bigSemigroup E := by
  rw [AddSubmonoid.closure_le]
  intro e he
  change e ∈ bigSemigroup E
  rw [mem_bigSemigroup_iff]
  exact Or.inr ⟨e, he, 0, (intCone E).zero_mem, (add_zero e).symm⟩

theorem le_bigSemigroup_of_multSet_eq {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    {E : Set (Fin p → ℕ)} (hE : multSet S = E) : S ≤ bigSemigroup E := by
  intro s hs
  by_cases hs0 : s = 0
  · subst hs0; exact (bigSemigroup E).zero_mem
  · obtain ⟨e, he_mult, hey⟩ := exists_mult_le_of_mem hs hs0
    rw [mem_bigSemigroup_iff, ← hE]
    refine Or.inr ⟨e, he_mult, ?_⟩
    obtain ⟨c, hc, hce⟩ := leMonoid_iff.mp hey
    rw [← intCone_multSet_eq hS] at hc
    exact ⟨c, hc, hce.symm⟩

theorem intCone_bigSemigroup {p : ℕ} {E : Set (Fin p → ℕ)} :
    intCone (bigSemigroup E : Set (Fin p → ℕ)) = intCone E := by
  refine le_antisymm ?_ (intCone_mono (Set.Subset.trans AddSubmonoid.subset_closure
    (SetLike.coe_subset_coe.mpr (closure_le_bigSemigroup E))))
  exact intCone_le_of_subset_intCone (SetLike.coe_subset_coe.mpr (bigSemigroup_le_intCone E))

private lemma exists_mem_add_closure_of_ne_zero {p : ℕ} {L : Set (Fin p → ℕ)}
    {x : Fin p → ℕ} (hx : x ∈ AddSubmonoid.closure L) (hx0 : x ≠ 0) :
    ∃ l ∈ L, ∃ c ∈ AddSubmonoid.closure L, l + c = x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy => exact ⟨y, hy, 0, AddSubmonoid.zero_mem _, add_zero y⟩
  | zero => exact (hx0 rfl).elim
  | add a b ha hb iha ihb =>
    by_cases ha0 : a = 0
    · subst ha0
      rw [zero_add] at hx0 ⊢
      exact ihb hx0
    · obtain ⟨l, hlL, c, hc, hlc⟩ := iha ha0
      exact ⟨l, hlL, c + b, AddSubmonoid.add_mem _ hc hb, by rw [← add_assoc, hlc]⟩

theorem finite_intCone_sdiff_bigSemigroup {p : ℕ} {E : Set (Fin p → ℕ)} (hE : E.Finite) :
    ((intCone E : Set (Fin p → ℕ)) \ (bigSemigroup E : Set (Fin p → ℕ))).Finite := by
  classical
  have hC_fg : (intCone E).FG := fg_intCone hE
  obtain ⟨G0, hG0⟩ := AddSubmonoid.isAddFG_iff.mp hC_fg
  let G : Finset (Fin p → ℕ) := G0.erase 0
  have hG_gen : AddSubmonoid.closure (G : Set (Fin p → ℕ)) = intCone E := by
    refine le_antisymm
      (hG0 ▸ AddSubmonoid.closure_mono (Finset.coe_subset.mpr (Finset.erase_subset 0 G0))) ?_
    rw [← hG0, AddSubmonoid.closure_le]
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; exact AddSubmonoid.zero_mem _
    · exact AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx0, hx⟩))
  have hD : ∀ g : G, ∃ D : ℕ, 0 < D ∧ ∃ e ∈ E, ∃ c ∈ intCone E, D • g.1 = e + c := by
    intro g
    have hgC : g.1 ∈ intCone E := hG_gen ▸ AddSubmonoid.subset_closure g.2
    obtain ⟨D, hD_pos, hDg⟩ := mem_intCone_iff_exists_pos_nsmul.mp hgC
    have hg0 : g.1 ≠ 0 := (Finset.mem_erase.mp g.2).1
    have hDg0 : D • g.1 ≠ 0 := fun h0 ↦ hg0 (funext fun i ↦
      (Nat.mul_eq_zero.mp (congrFun h0 i)).resolve_left (Nat.ne_of_gt hD_pos))
    obtain ⟨e, heE, c, hc_cl, hec⟩ := exists_mem_add_closure_of_ne_zero hDg hDg0
    exact ⟨D, hD_pos, e, heE, c, closure_le_intCone E hc_cl, hec.symm⟩
  choose D _ e heE c hcC hDec using hD
  have hB_fin : (Set.range (fun a : (∀ g : G, Fin (D g)) ↦ ∑ g : G, (a g).1 • g.1)).Finite :=
    Set.finite_range _
  refine hB_fin.subset fun x ⟨hxC, hxR⟩ ↦ ?_
  have hx_cl : x ∈ AddSubmonoid.closure (G : Set (Fin p → ℕ)) := hG_gen.symm ▸ hxC
  obtain ⟨a, -, hax⟩ := AddSubmonoid.mem_closure_finset.mp hx_cl
  have ha_lt : ∀ g : G, a g.1 < D g := by
    intro g
    by_contra hge
    push Not at hge
    let rest : Fin p → ℕ := (a g.1 - D g) • g.1 + ∑ y ∈ G.erase g.1, a y • y
    have hrestC : rest ∈ intCone E := by
      refine (intCone E).add_mem ((intCone E).nsmul_mem
        (hG_gen ▸ AddSubmonoid.subset_closure g.2) _) ?_
      exact (intCone E).sum_mem fun y hy ↦ (intCone E).nsmul_mem
        (hG_gen ▸ AddSubmonoid.subset_closure (Finset.mem_of_mem_erase hy)) _
    have hx_eq : x = e g + (c g + rest) := by
      calc
        x = ∑ y ∈ G, a y • y := hax.symm
        _ = a g.1 • g.1 + ∑ y ∈ G.erase g.1, a y • y :=
          (Finset.add_sum_erase G (fun y ↦ a y • y) g.2).symm
        _ = (D g + (a g.1 - D g)) • g.1 + ∑ y ∈ G.erase g.1, a y • y := by
          rw [Nat.add_sub_of_le hge]
        _ = D g • g.1 + rest := by
          rw [add_nsmul, add_assoc]
        _ = e g + (c g + rest) := by
          rw [hDec g, add_assoc]
    apply hxR
    change x ∈ bigSemigroup E
    rw [mem_bigSemigroup_iff]
    exact Or.inr ⟨e g, heE g, c g + rest, (intCone E).add_mem (hcC g) hrestC, hx_eq⟩
  refine ⟨fun g ↦ ⟨a g.1, ha_lt g⟩, ?_⟩
  rw [← hax, ← Finset.sum_coe_sort G]

theorem fg_bigSemigroup {p : ℕ} {E : Set (Fin p → ℕ)} (hE : E.Finite) :
    (bigSemigroup E).FG :=
  fg_of_le_of_finite_sdiff (bigSemigroup_le_intCone E) (fg_intCone hE)
    (finite_intCone_sdiff_bigSemigroup hE)

theorem isCSemigroup_bigSemigroup {p : ℕ} {E : Set (Fin p → ℕ)} (hE : E.Finite) :
    IsCSemigroup (bigSemigroup E) := by
  rw [isCSemigroup_iff]
  refine ⟨fg_bigSemigroup hE, ?_⟩
  rw [gaps_def, intCone_bigSemigroup]
  exact finite_intCone_sdiff_bigSemigroup hE

theorem multSet_bigSemigroup {p : ℕ} {E : Set (Fin p → ℕ)} (hE : IsIncomparable E) :
    multSet (bigSemigroup E) = E := by
  rw [isIncomparable_iff] at hE
  ext x
  rw [mem_multSet_iff, intCone_bigSemigroup]
  constructor
  · rintro ⟨hxR, hx0, hmin⟩
    rw [mem_bigSemigroup_iff] at hxR
    rcases hxR with rfl | ⟨e, he, c, hc, rfl⟩
    · exact (hx0 rfl).elim
    · have he_mem : e ∈ bigSemigroup E := by
        rw [mem_bigSemigroup_iff]
        exact Or.inr ⟨e, he, 0, (intCone E).zero_mem, (add_zero e).symm⟩
      have he0 : e ≠ 0 := hE.2.1 e he
      have heq : e = e + c := hmin e he_mem he0 (leMonoid_iff.mpr ⟨c, hc, rfl⟩)
      have hc0 : c = 0 := add_left_cancel (a := e) (by simpa using heq.symm)
      simpa [hc0] using he
  · intro hxE
    have hx_mem : x ∈ bigSemigroup E := by
      rw [mem_bigSemigroup_iff]
      exact Or.inr ⟨x, hxE, 0, (intCone E).zero_mem, (add_zero x).symm⟩
    refine ⟨hx_mem, hE.2.1 x hxE, fun y hy hy0 hyx ↦ ?_⟩
    rw [mem_bigSemigroup_iff] at hy
    rcases hy with rfl | ⟨e, he, c, hc, rfl⟩
    · exact (hy0 rfl).elim
    · obtain ⟨d, hd, hsum⟩ := leMonoid_iff.mp hyx
      have hle_ex : leMonoid (intCone E) e x :=
        leMonoid_iff.mpr ⟨c + d, (intCone E).add_mem hc hd, by rw [← add_assoc]; exact hsum⟩
      have hex : e = x := hE.2.2 e he x hxE hle_ex
      subst hex
      have hcd0 : c + d = 0 := add_left_cancel (a := e) (by rw [← add_assoc, hsum, add_zero])
      have hc0 : c = 0 := funext fun i ↦ (Nat.add_eq_zero_iff.mp (congrFun hcd0 i)).1
      simp [hc0]

/-- An affine semigroup `S ≤ Fin p → ℕ` is strong if for all distinct nonzero `x, y ∈ S`, there
exists `e ∈ Mult(S)` such that `x + y - e ∈ S` (written `leMonoid S e (x + y)`). -/
def IsStrong {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) : Prop :=
  ∀ x ∈ S, x ≠ 0 → ∀ y ∈ S, y ≠ 0 → x ≠ y → ∃ e ∈ multSet S, leMonoid S e (x + y)

theorem isStrong_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    IsStrong S =
      (∀ x ∈ S, x ≠ 0 → ∀ y ∈ S, y ≠ 0 → x ≠ y → ∃ e ∈ multSet S, leMonoid S e (x + y)) := by
  rw [IsStrong]

lemma isStrong_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} :
    IsStrong S ↔
      ∀ x ∈ S, x ≠ 0 → ∀ y ∈ S, y ≠ 0 → x ≠ y → ∃ e ∈ multSet S, leMonoid S e (x + y) := by
  rw [isStrong_def]

theorem isStrong_bigSemigroup {p : ℕ} {E : Set (Fin p → ℕ)} (hE : IsIncomparable E) :
    IsStrong (bigSemigroup E) := by
  rw [isStrong_iff]
  intro x hx hx0 y hy hy0 _
  rw [multSet_bigSemigroup hE]
  rw [mem_bigSemigroup_iff] at hx hy
  rcases hx with rfl | ⟨e₁, he₁, c₁, hc₁, rfl⟩
  · exact (hx0 rfl).elim
  rcases hy with rfl | ⟨e₂, he₂, c₂, hc₂, rfl⟩
  · exact (hy0 rfl).elim
  refine ⟨e₁, he₁, leMonoid_iff.mpr ⟨e₂ + (c₁ + c₂), ?_, ?_⟩⟩
  · rw [mem_bigSemigroup_iff]
    exact Or.inr ⟨e₂, he₂, c₁ + c₂, (intCone E).add_mem hc₁ hc₂, rfl⟩
  · abel

/-- The family $\mathcal{ST}(E)$ of all strong $\mathcal{C}$-semigroups with set of multiplicities
`E`. -/
def ST {p : ℕ} (E : Set (Fin p → ℕ)) : Set (AddSubmonoid (Fin p → ℕ)) :=
  {S | IsCSemigroup S ∧ IsStrong S ∧ multSet S = E}

theorem ST_def {p : ℕ} (E : Set (Fin p → ℕ)) :
    ST E = {S | IsCSemigroup S ∧ IsStrong S ∧ multSet S = E} := by rw [ST]

lemma mem_ST_iff {p : ℕ} {E : Set (Fin p → ℕ)} {S : AddSubmonoid (Fin p → ℕ)} :
    S ∈ ST E ↔ IsCSemigroup S ∧ IsStrong S ∧ multSet S = E := by
  rw [ST_def]
  rfl

theorem bigSemigroup_mem_ST {p : ℕ} {E : Set (Fin p → ℕ)} (hE : IsIncomparable E) :
    bigSemigroup E ∈ ST E := by
  have hE_fin : E.Finite := (isIncomparable_iff.mp hE).1
  exact (mem_ST_iff).mpr
    ⟨isCSemigroup_bigSemigroup hE_fin, isStrong_bigSemigroup hE, multSet_bigSemigroup hE⟩

theorem le_bigSemigroup_of_mem_ST {p : ℕ} {E : Set (Fin p → ℕ)} {S : AddSubmonoid (Fin p → ℕ)}
    (hS : S ∈ ST E) : S ≤ bigSemigroup E := by
  rw [mem_ST_iff, isCSemigroup_iff] at hS
  exact le_bigSemigroup_of_multSet_eq hS.1.1 hS.2.2

theorem isIncomparable_of_ST_nonempty {p : ℕ} {E : Set (Fin p → ℕ)} {S : AddSubmonoid (Fin p → ℕ)}
    (hS : S ∈ ST E) : IsIncomparable E := by
  rw [mem_ST_iff, isCSemigroup_iff] at hS
  exact hS.2.2 ▸ isIncomparable_multSet hS.1.1

end CSemigroupsAndST

/-! ### Monomial Orders and Frobenius Elements -/

section MonomialOrdersAndFrobenius

/-- Strict monomial order relation `x ≺_m y` transferred from `MonomialOrder (Fin p)` to
`Fin p → ℕ`. -/
def monoLT {p : ℕ} (m : MonomialOrder (Fin p)) (x y : Fin p → ℕ) : Prop :=
  m.toSyn (Finsupp.equivFunOnFinite.symm x) < m.toSyn (Finsupp.equivFunOnFinite.symm y)

/-- Non-strict monomial order relation `x ≼_m y` transferred from `MonomialOrder (Fin p)` to
`Fin p → ℕ`. -/
def monoLE {p : ℕ} (m : MonomialOrder (Fin p)) (x y : Fin p → ℕ) : Prop :=
  m.toSyn (Finsupp.equivFunOnFinite.symm x) ≤ m.toSyn (Finsupp.equivFunOnFinite.symm y)

theorem monoLT_def {p : ℕ} (m : MonomialOrder (Fin p)) (x y : Fin p → ℕ) :
    monoLT m x y =
      (m.toSyn (Finsupp.equivFunOnFinite.symm x) < m.toSyn (Finsupp.equivFunOnFinite.symm y)) := by
  rw [monoLT]

theorem monoLE_def {p : ℕ} (m : MonomialOrder (Fin p)) (x y : Fin p → ℕ) :
    monoLE m x y =
      (m.toSyn (Finsupp.equivFunOnFinite.symm x) ≤ m.toSyn (Finsupp.equivFunOnFinite.symm y)) := by
  rw [monoLE]

lemma monoLE_refl {p : ℕ} (m : MonomialOrder (Fin p)) (x : Fin p → ℕ) : monoLE m x x := by
  rw [monoLE_def]

theorem monoLT_irrefl {p : ℕ} (m : MonomialOrder (Fin p)) (x : Fin p → ℕ) : ¬ monoLT m x x := by
  rw [monoLT_def]
  exact lt_irrefl _

theorem monoLT_trans {p : ℕ} (m : MonomialOrder (Fin p)) {x y z : Fin p → ℕ}
    (hxy : monoLT m x y) (hyz : monoLT m y z) : monoLT m x z := by
  rw [monoLT_def] at hxy hyz ⊢
  exact lt_trans hxy hyz

theorem monoLE_total {p : ℕ} (m : MonomialOrder (Fin p)) (x y : Fin p → ℕ) :
    monoLE m x y ∨ monoLE m y x := by
  rw [monoLE_def, monoLE_def]
  exact le_total _ _

theorem monoLT_iff_not_monoLE {p : ℕ} (m : MonomialOrder (Fin p)) {x y : Fin p → ℕ} :
    monoLT m x y ↔ ¬ monoLE m y x := by
  rw [monoLT_def, monoLE_def]
  exact lt_iff_not_ge

private lemma equivFunOnFinite_symm_add {p : ℕ} (x y : Fin p → ℕ) :
    Finsupp.equivFunOnFinite.symm (x + y) =
      Finsupp.equivFunOnFinite.symm x + Finsupp.equivFunOnFinite.symm y := by
  ext i
  simp

private lemma equivFunOnFinite_symm_zero (p : ℕ) :
    Finsupp.equivFunOnFinite.symm (0 : Fin p → ℕ) = 0 := by
  ext i
  simp

theorem monoLT_add_left {p : ℕ} (m : MonomialOrder (Fin p)) {x y : Fin p → ℕ} (z : Fin p → ℕ)
    (h : monoLT m x y) : monoLT m (z + x) (z + y) := by
  rw [monoLT_def] at h ⊢
  rw [equivFunOnFinite_symm_add, equivFunOnFinite_symm_add, map_add, map_add]
  exact add_lt_add_right h _

theorem monoLT_add_right {p : ℕ} (m : MonomialOrder (Fin p)) {x y : Fin p → ℕ} (z : Fin p → ℕ)
    (h : monoLT m x y) : monoLT m (x + z) (y + z) := by
  rw [monoLT_def] at h ⊢
  rw [equivFunOnFinite_symm_add, equivFunOnFinite_symm_add, map_add, map_add]
  exact add_lt_add_left h _

theorem monoLT_zero_of_ne_zero {p : ℕ} (m : MonomialOrder (Fin p)) {x : Fin p → ℕ} (hx : x ≠ 0) :
    monoLT m 0 x := by
  rw [monoLT_def, equivFunOnFinite_symm_zero, map_zero, m.toSyn_lt_iff_ne_zero, ne_eq,
    m.toSyn_eq_zero_iff]
  intro h
  exact hx (Finsupp.equivFunOnFinite.symm.injective (h.trans (equivFunOnFinite_symm_zero p).symm))

theorem monoLT_add_of_ne_zero {p : ℕ} (m : MonomialOrder (Fin p)) (x : Fin p → ℕ)
    {y : Fin p → ℕ} (hy : y ≠ 0) : monoLT m x (x + y) := by
  simpa using monoLT_add_left m x (monoLT_zero_of_ne_zero m hy)

/-- `WithBot`-lifted strict monomial order relation for comparing $\mathrm{Fb}_E(S)$ with elements
of `Fin p → ℕ` (with `⊥ ≺ x` for every `x`). -/
def withBotMonoLT {p : ℕ} (m : MonomialOrder (Fin p)) (a b : WithBot (Fin p → ℕ)) : Prop :=
  WithBot.map (fun x ↦ m.toSyn (Finsupp.equivFunOnFinite.symm x)) a <
    WithBot.map (fun x ↦ m.toSyn (Finsupp.equivFunOnFinite.symm x)) b

theorem withBotMonoLT_def {p : ℕ} (m : MonomialOrder (Fin p)) (a b : WithBot (Fin p → ℕ)) :
    withBotMonoLT m a b =
      (WithBot.map (fun x ↦ m.toSyn (Finsupp.equivFunOnFinite.symm x)) a <
        WithBot.map (fun x ↦ m.toSyn (Finsupp.equivFunOnFinite.symm x)) b) := by
  rw [withBotMonoLT]

@[simp]
lemma withBotMonoLT_bot_coe {p : ℕ} (m : MonomialOrder (Fin p)) (x : Fin p → ℕ) :
    withBotMonoLT m ⊥ (x : WithBot (Fin p → ℕ)) := by
  rw [withBotMonoLT_def]
  exact WithBot.bot_lt_coe _

@[simp]
lemma withBotMonoLT_coe_coe {p : ℕ} (m : MonomialOrder (Fin p)) (x y : Fin p → ℕ) :
    withBotMonoLT m (x : WithBot (Fin p → ℕ)) (y : WithBot (Fin p → ℕ)) ↔ monoLT m x y := by
  rw [withBotMonoLT_def, monoLT_def]
  exact WithBot.coe_lt_coe

/-- The maximum element in `(bigSemigroup E : Set _) \ S` with respect to `m`, when finite and
nonempty. -/
noncomputable def fbVal {p : ℕ} (m : MonomialOrder (Fin p)) (E : Set (Fin p → ℕ))
    (S : AddSubmonoid (Fin p → ℕ)) : Fin p → ℕ := by
  classical
  exact if h : ((bigSemigroup E : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))).Finite ∧
      ((bigSemigroup E : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))).Nonempty then
    Finsupp.equivFunOnFinite (m.toSyn.symm
      ((h.1.toFinset.image (fun x ↦ m.toSyn (Finsupp.equivFunOnFinite.symm x))).max'
        ((h.1.toFinset_nonempty.mpr h.2).image _)))
  else 0

theorem fbVal_def {p : ℕ} (m : MonomialOrder (Fin p)) (E : Set (Fin p → ℕ))
    (S : AddSubmonoid (Fin p → ℕ)) :
    fbVal m E S = (by
      classical
      exact if h : ((bigSemigroup E : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))).Finite ∧
          ((bigSemigroup E : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))).Nonempty then
        Finsupp.equivFunOnFinite (m.toSyn.symm
          ((h.1.toFinset.image (fun x ↦ m.toSyn (Finsupp.equivFunOnFinite.symm x))).max'
            ((h.1.toFinset_nonempty.mpr h.2).image _)))
      else 0) := by rw [fbVal]

private lemma sdiff_bigSemigroup_finite_of_mem_ST {p : ℕ} {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E) :
    ((bigSemigroup E : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))).Finite := by
  rw [mem_ST_iff, isCSemigroup_iff] at hS
  have hcone : intCone (S : Set (Fin p → ℕ)) = intCone E := by
    rw [← intCone_multSet_eq hS.1.1, hS.2.2]
  refine hS.1.2.subset fun x ⟨hxR, hxS⟩ ↦ ?_
  rw [mem_gaps_iff, hcone]
  exact ⟨bigSemigroup_le_intCone E hxR, hxS⟩

private lemma sdiff_bigSemigroup_nonempty_of_ne {p : ℕ} {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E) (hne : S ≠ bigSemigroup E) :
    ((bigSemigroup E : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
  exact hne (le_antisymm (le_bigSemigroup_of_mem_ST hS) h)

theorem fbVal_mem_sdiff {p : ℕ} (m : MonomialOrder (Fin p)) {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)}
    (hfin : ((bigSemigroup E : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))).Finite)
    (hne : ((bigSemigroup E : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))).Nonempty) :
    fbVal m E S ∈ (bigSemigroup E : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ)) := by
  classical
  rw [fbVal_def, dite_eq_left (⟨hfin, hne⟩)]
  set s := hfin.toFinset
  have hsne : (s.image (fun x ↦ m.toSyn (Finsupp.equivFunOnFinite.symm x))).Nonempty :=
    (hfin.toFinset_nonempty.mpr hne).image _
  obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp (Finset.max'_mem _ hsne)
  have hback : Finsupp.equivFunOnFinite (m.toSyn.symm
      ((s.image (fun y ↦ m.toSyn (Finsupp.equivFunOnFinite.symm y))).max' hsne)) = x := by
    rw [← hxeq, AddEquiv.symm_apply_apply, Equiv.apply_symm_apply]
  rw [hback]
  exact hfin.mem_toFinset.mp hx

theorem monoLE_fbVal_of_mem_sdiff {p : ℕ} (m : MonomialOrder (Fin p)) {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)}
    (hfin : ((bigSemigroup E : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))).Finite)
    {x : Fin p → ℕ}
    (hx : x ∈ (bigSemigroup E : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))) :
    monoLE m x (fbVal m E S) := by
  classical
  have hne : ((bigSemigroup E : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))).Nonempty := ⟨x, hx⟩
  rw [monoLE_def, fbVal_def, dite_eq_left (⟨hfin, hne⟩)]
  rw [Equiv.symm_apply_apply, AddEquiv.apply_symm_apply]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem
    (fun y ↦ m.toSyn (Finsupp.equivFunOnFinite.symm y)) (hfin.mem_toFinset.mpr hx))

theorem mem_of_monoLT_fbVal {p : ℕ} (m : MonomialOrder (Fin p)) {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E)
    {z : Fin p → ℕ} (hzR : z ∈ bigSemigroup E) (hlt : monoLT m (fbVal m E S) z) : z ∈ S := by
  by_contra hzS
  have hle := monoLE_fbVal_of_mem_sdiff m (sdiff_bigSemigroup_finite_of_mem_ST hS) ⟨hzR, hzS⟩
  exact (monoLT_iff_not_monoLE m).mp hlt hle

theorem fbVal_mem_bigSemigroup_of_mem_ST {p : ℕ} (m : MonomialOrder (Fin p))
    {E : Set (Fin p → ℕ)} {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E)
    (hne : S ≠ bigSemigroup E) : fbVal m E S ∈ bigSemigroup E :=
  (fbVal_mem_sdiff m (sdiff_bigSemigroup_finite_of_mem_ST hS)
    (sdiff_bigSemigroup_nonempty_of_ne hS hne)).1

theorem fbVal_notMem_of_mem_ST {p : ℕ} (m : MonomialOrder (Fin p))
    {E : Set (Fin p → ℕ)} {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E)
    (hne : S ≠ bigSemigroup E) : fbVal m E S ∉ S :=
  (fbVal_mem_sdiff m (sdiff_bigSemigroup_finite_of_mem_ST hS)
    (sdiff_bigSemigroup_nonempty_of_ne hS hne)).2

theorem fbVal_ne_zero_of_mem_ST {p : ℕ} (m : MonomialOrder (Fin p))
    {E : Set (Fin p → ℕ)} {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E)
    (hne : S ≠ bigSemigroup E) : fbVal m E S ≠ 0 := fun h0 ↦
  fbVal_notMem_of_mem_ST m hS hne (h0 ▸ S.zero_mem)

/-- The Frobenius element $\mathrm{Fb}_E(S) \in \mathrm{WithBot}(\mathbb{N}^p)$ relative to a
monomial order `m`, taking value `⊥` when `S = R(E)`. -/
noncomputable def fbElem {p : ℕ} (m : MonomialOrder (Fin p)) (E : Set (Fin p → ℕ))
    (S : AddSubmonoid (Fin p → ℕ)) : WithBot (Fin p → ℕ) := by
  classical
  exact if ((bigSemigroup E : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))).Finite ∧
      ((bigSemigroup E : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))).Nonempty then
    (fbVal m E S : WithBot (Fin p → ℕ))
  else ⊥

theorem fbElem_def {p : ℕ} (m : MonomialOrder (Fin p)) (E : Set (Fin p → ℕ))
    (S : AddSubmonoid (Fin p → ℕ)) :
    fbElem m E S = (by
      classical
      exact if ((bigSemigroup E : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))).Finite ∧
          ((bigSemigroup E : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))).Nonempty then
        (fbVal m E S : WithBot (Fin p → ℕ))
      else ⊥) := by rw [fbElem]

@[simp]
theorem fbElem_bigSemigroup {p : ℕ} (m : MonomialOrder (Fin p)) (E : Set (Fin p → ℕ)) :
    fbElem m E (bigSemigroup E) = ⊥ := by
  classical
  rw [fbElem_def, ite_eq_right_iff]
  rintro ⟨_, hne⟩
  simp at hne

theorem fbElem_eq_coe_of_ne {p : ℕ} (m : MonomialOrder (Fin p)) {E : Set (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S ∈ ST E) (hne : S ≠ bigSemigroup E) :
    fbElem m E S = (fbVal m E S : WithBot (Fin p → ℕ)) := by
  classical
  rw [fbElem_def, ite_eq_left_iff]
  intro hnot
  exact (hnot ⟨sdiff_bigSemigroup_finite_of_mem_ST hS,
    sdiff_bigSemigroup_nonempty_of_ne hS hne⟩).elim

end MonomialOrdersAndFrobenius

end Papers.arxiv_2606_28420
