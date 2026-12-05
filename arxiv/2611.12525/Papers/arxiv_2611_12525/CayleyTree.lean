module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan and Alexis Metz-Donnadieu,
   "Probabilistic counting of labelled trees with prescribed vertical edge profile",
   arXiv:2611.12525 (v1), https://arxiv.org/abs/2611.12525v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12525.EnumerationSetup

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Rooted Cayley Trees, Directed Children, and S-Embedded Cayley Profiles

This module develops the directed parent-child structure on rooted Cayley trees
`RootedCayleyTree n` (`SimpleGraph.IsTree`), together with `HasCayleyStepIncrements`,
`HasCayleyEdgeProfile`, and the finite class `SEmbeddedCayleyTrees S n x` from Section 2.4
of `arXiv:2611.12525v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2611_12525

open Finset
open scoped BigOperators

/-- Unique simple path in a rooted Cayley tree `C` from the root `C.1.1` to `v`. -/
noncomputable def cayleyPath {n : ℕ} (C : RootedCayleyTree n) (v : Fin n) :
    C.1.2.Walk C.1.1 v :=
  (C.2.existsUnique_path C.1.1 v).choose

theorem cayleyPath_def {n : ℕ} (C : RootedCayleyTree n) (v : Fin n) :
    cayleyPath C v = (C.2.existsUnique_path C.1.1 v).choose := by
  rw [cayleyPath]

theorem cayleyPath_isPath {n : ℕ} (C : RootedCayleyTree n) (v : Fin n) :
    (cayleyPath C v).IsPath :=
  (C.2.existsUnique_path C.1.1 v).choose_spec.1

theorem cayleyPath_unique {n : ℕ} (C : RootedCayleyTree n) {v : Fin n}
    {p : C.1.2.Walk C.1.1 v} (hp : p.IsPath) : p = cayleyPath C v :=
  (C.2.existsUnique_path C.1.1 v).choose_spec.2 p hp

/-- Depth of a vertex `v` in a rooted Cayley tree `C : RootedCayleyTree n`, defined as the
length of the unique simple path from the root `C.1.1` to `v`. -/
noncomputable def cayleyDepth {n : ℕ} (C : RootedCayleyTree n) (v : Fin n) : ℕ :=
  (cayleyPath C v).length

theorem cayleyDepth_def {n : ℕ} (C : RootedCayleyTree n) (v : Fin n) :
    cayleyDepth C v = (C.2.existsUnique_path C.1.1 v).choose.length := by
  rw [cayleyDepth, cayleyPath]

theorem cayleyDepth_eq_length_of_isPath {n : ℕ} (C : RootedCayleyTree n) {v : Fin n}
    {p : C.1.2.Walk C.1.1 v} (hp : p.IsPath) : cayleyDepth C v = p.length := by
  rw [cayleyDepth, cayleyPath_unique C hp]

@[simp]
theorem cayleyDepth_root {n : ℕ} (C : RootedCayleyTree n) : cayleyDepth C C.1.1 = 0 :=
  (cayleyDepth_eq_length_of_isPath C SimpleGraph.Walk.IsPath.nil).trans rfl

theorem cayleyDepth_eq_zero_iff {n : ℕ} (C : RootedCayleyTree n) (v : Fin n) :
    cayleyDepth C v = 0 ↔ v = C.1.1 :=
  ⟨fun h ↦ (SimpleGraph.Walk.eq_of_length_eq_zero h).symm, fun h ↦ h ▸ cayleyDepth_root C⟩

theorem cayleyDepth_lt_card {n : ℕ} (C : RootedCayleyTree n) (v : Fin n) :
    cayleyDepth C v < n := by
  have hle : (cayleyPath C v).support.length ≤ Fintype.card (Fin n) :=
    (cayleyPath_isPath C v).support_nodup.length_le_card
  rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hle
  rw [cayleyDepth]; omega

theorem cayleyDepth_adj {n : ℕ} (C : RootedCayleyTree n) {u v : Fin n} (hadj : C.1.2.Adj u v) :
    cayleyDepth C v = cayleyDepth C u + 1 ∨ cayleyDepth C u = cayleyDepth C v + 1 := by
  let p := cayleyPath C u
  let q := cayleyPath C v
  have hp := cayleyPath_isPath C u
  have hq := cayleyPath_isPath C v
  by_cases hv : v ∈ p.support
  · by_cases hu : u ∈ q.support
    · have hq_eq : q = p.takeUntil v hv := (cayleyPath_unique C (hp.takeUntil hv)).symm
      have hp_eq : p = q.takeUntil u hu := (cayleyPath_unique C (hq.takeUntil hu)).symm
      have hlen_q := hq_eq ▸ SimpleGraph.Walk.length_takeUntil_le_length p hv
      have hlen_p := hp_eq ▸ SimpleGraph.Walk.length_takeUntil_le_length q hu
      have hdrop_pos : 0 < (p.dropUntil v hv).length := by
        by_contra h0
        have hlen0 : (p.dropUntil v hv).length = 0 := by omega
        exact hadj.ne (SimpleGraph.Walk.eq_of_length_eq_zero hlen0).symm
      have hsum : (p.takeUntil v hv).length + (p.dropUntil v hv).length = p.length := by
        rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec p hv]
      rw [← hq_eq] at hsum; omega
    · right
      rw [cayleyDepth_eq_length_of_isPath C (hq.concat hu hadj.symm),
        SimpleGraph.Walk.length_concat]
      rfl
  · left
    rw [cayleyDepth_eq_length_of_isPath C (hp.concat hv hadj), SimpleGraph.Walk.length_concat]
    rfl

/-- Directed set of children of `u` in a rooted Cayley tree `C`. -/
noncomputable def cayleyChildren {n : ℕ} (C : RootedCayleyTree n) (u : Fin n) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun v ↦ C.1.2.Adj u v ∧ cayleyDepth C v = cayleyDepth C u + 1)
    (Classical.decPred _) Finset.univ

theorem cayleyChildren_def {n : ℕ} (C : RootedCayleyTree n) (u : Fin n) :
    cayleyChildren C u =
      @Finset.filter (Fin n) (fun v ↦ C.1.2.Adj u v ∧ cayleyDepth C v = cayleyDepth C u + 1)
        (Classical.decPred _) Finset.univ := by
  rw [cayleyChildren]

@[simp]
theorem mem_cayleyChildren_iff {n : ℕ} (C : RootedCayleyTree n) (u v : Fin n) :
    v ∈ cayleyChildren C u ↔ C.1.2.Adj u v ∧ cayleyDepth C v = cayleyDepth C u + 1 := by
  classical
  simp [cayleyChildren]

theorem cayleyPath_concat_of_mem_cayleyChildren {n : ℕ} (C : RootedCayleyTree n)
    {u v : Fin n} (hv : v ∈ cayleyChildren C u) :
    ∃ hadj : C.1.2.Adj u v, cayleyPath C v = (cayleyPath C u).concat hadj := by
  rcases (mem_cayleyChildren_iff C u v).mp hv with ⟨hadj, hdepth⟩
  have hnot : v ∉ (cayleyPath C u).support := fun hmem ↦ by
    have hle : cayleyDepth C v ≤ cayleyDepth C u := by
      rw [cayleyDepth_eq_length_of_isPath C ((cayleyPath_isPath C u).takeUntil hmem)]
      exact SimpleGraph.Walk.length_takeUntil_le_length _ hmem
    omega
  exact ⟨hadj, (cayleyPath_unique C ((cayleyPath_isPath C u).concat hnot hadj)).symm⟩

theorem existsUnique_parent_of_ne_root {n : ℕ} (C : RootedCayleyTree n) {v : Fin n}
    (hv : v ≠ C.1.1) : ∃! u : Fin n, v ∈ cayleyChildren C u := by
  let p := cayleyPath C v
  have hnotNil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hv.symm
  let u := p.penultimate
  have hdrop_path : p.dropLast.IsPath :=
    SimpleGraph.Walk.isPath_of_isSubwalk (p.isSubwalk_take (p.length - 1))
      (cayleyPath_isPath C v)
  have hmem : v ∈ cayleyChildren C u := (mem_cayleyChildren_iff C u v).mpr
    ⟨p.adj_penultimate hnotNil, by
      rw [cayleyDepth, cayleyDepth_eq_length_of_isPath C hdrop_path,
        SimpleGraph.Walk.length_dropLast_add_one hnotNil]⟩
  refine ⟨u, hmem, fun u' hu' ↦ ?_⟩
  obtain ⟨_, hcat1⟩ := cayleyPath_concat_of_mem_cayleyChildren C hu'
  obtain ⟨_, hcat2⟩ := cayleyPath_concat_of_mem_cayleyChildren C hmem
  simpa using congrArg SimpleGraph.Walk.penultimate (hcat1.symm.trans hcat2)

theorem cayleyChildren_disjoint {n : ℕ} (C : RootedCayleyTree n) {u₁ u₂ : Fin n}
    (h : u₁ ≠ u₂) : Disjoint (cayleyChildren C u₁) (cayleyChildren C u₂) := by
  rw [Finset.disjoint_left]; intro v hv₁ hv₂
  have hne : v ≠ C.1.1 := fun hr ↦ by
    have hd := ((mem_cayleyChildren_iff C u₁ v).mp hv₁).2
    rw [hr, cayleyDepth_root] at hd; omega
  obtain ⟨_, _, huniq⟩ := existsUnique_parent_of_ne_root C hne
  exact h ((huniq u₁ hv₁).trans (huniq u₂ hv₂).symm)

theorem biUnion_cayleyChildren {n : ℕ} (C : RootedCayleyTree n) :
    Finset.univ.biUnion (cayleyChildren C) = Finset.univ.erase C.1.1 := by
  ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨fun hr ↦ ?_, trivial⟩, fun ⟨hne, _⟩ ↦ ?_⟩
  · have hd := ((mem_cayleyChildren_iff C u v).mp hu).2
    rw [hr, cayleyDepth_root] at hd; omega
  · obtain ⟨u, hu, _⟩ := existsUnique_parent_of_ne_root C hne; exact ⟨u, hu⟩

theorem sum_card_cayleyChildren_add_one {n : ℕ} (C : RootedCayleyTree n) :
    (∑ u : Fin n, (cayleyChildren C u).card) + 1 = n := by
  rw [← Finset.card_biUnion (fun u₁ _ u₂ _ h ↦ cayleyChildren_disjoint C h),
    biUnion_cayleyChildren, Finset.card_erase_of_mem (Finset.mem_univ C.1.1), Finset.card_fin]
  have hpos : 0 < n := Fin.pos C.1.1; omega

/-- Predicate asserting that every directed parent-to-child increment in `(C, ℓ)` lies in `S`. -/
def HasCayleyStepIncrements (S : Set Step) {n : ℕ} (C : RootedCayleyTree n)
    (ℓ : Fin n → ℤ) : Prop :=
  ∀ u v : Fin n, v ∈ cayleyChildren C u →
    ∃ h : ℓ v - ℓ u = -1 ∨ ℓ v - ℓ u = 0 ∨ ℓ v - ℓ u = 1,
      (⟨ℓ v - ℓ u, h⟩ : Step) ∈ S

theorem hasCayleyStepIncrements_def (S : Set Step) {n : ℕ} (C : RootedCayleyTree n)
    (ℓ : Fin n → ℤ) :
    HasCayleyStepIncrements S C ℓ ↔
      ∀ u v : Fin n, v ∈ cayleyChildren C u →
        ∃ h : ℓ v - ℓ u = -1 ∨ ℓ v - ℓ u = 0 ∨ ℓ v - ℓ u = 1,
          (⟨ℓ v - ℓ u, h⟩ : Step) ∈ S := by
  rw [HasCayleyStepIncrements]

/-- Predicate asserting that `(C, ℓ)` has vertical edge profile `x`. -/
def HasCayleyEdgeProfile (x : ℤ → ℤ → ℕ) {n : ℕ} (C : RootedCayleyTree n)
    (ℓ : Fin n → ℤ) : Prop :=
  ∀ i j : ℤ,
    Nat.card {p : Fin n × Fin n //
      p.2 ∈ cayleyChildren C p.1 ∧ ℓ p.1 = i ∧ ℓ p.2 = j} = x i j

theorem hasCayleyEdgeProfile_def (x : ℤ → ℤ → ℕ) {n : ℕ} (C : RootedCayleyTree n)
    (ℓ : Fin n → ℤ) :
    HasCayleyEdgeProfile x C ℓ ↔
      ∀ i j : ℤ,
        Nat.card {p : Fin n × Fin n //
          p.2 ∈ cayleyChildren C p.1 ∧ ℓ p.1 = i ∧ ℓ p.2 = j} = x i j := by
  rw [HasCayleyEdgeProfile]

/-- The class of $\mathcal{S}$-embedded rooted Cayley trees on `Fin n` with vertical edge
profile `x`. -/
@[expose] def SEmbeddedCayleyTrees (S : Set Step) (n : ℕ) (x : ℤ → ℤ → ℕ) : Type :=
  {p : RootedCayleyTree n × (Fin n → ℤ) //
    p.2 p.1.1.1 = 0 ∧ HasCayleyStepIncrements S p.1 p.2 ∧ HasCayleyEdgeProfile x p.1 p.2}

private theorem abs_label_le_depth_of_hasCayleyStepIncrements {S : Set Step} {n : ℕ}
    {C : RootedCayleyTree n} {ℓ : Fin n → ℤ} (hroot : ℓ C.1.1 = 0)
    (hstep : HasCayleyStepIncrements S C ℓ) :
    ∀ d : ℕ, ∀ v : Fin n, cayleyDepth C v = d → |ℓ v| ≤ (d : ℤ) := by
  intro d; induction d with
  | zero => intro v hv; rw [(cayleyDepth_eq_zero_iff C v).mp hv]; simp [hroot]
  | succ d ih =>
    intro v hv; have hne : v ≠ C.1.1 := fun hr ↦ by rw [hr, cayleyDepth_root] at hv; omega
    obtain ⟨u, hu, _⟩ := existsUnique_parent_of_ne_root C hne
    have hdu : cayleyDepth C u = d := by have hd := ((mem_cayleyChildren_iff C u v).mp hu).2; omega
    obtain ⟨hinc, _⟩ := (hasCayleyStepIncrements_def S C ℓ).mp hstep u v hu
    have hstep_abs : |ℓ v - ℓ u| ≤ 1 := (step_mem_iff _).mp hinc
    have htri : |ℓ v| ≤ |ℓ v - ℓ u| + |ℓ u| := by
      simpa [sub_add_cancel] using abs_add_le (ℓ v - ℓ u) (ℓ u)
    push_cast; linarith [ih u hdu]

theorem finite_sEmbeddedCayleyTrees (S : Set Step) (n : ℕ) (x : ℤ → ℤ → ℕ) :
    Finite (SEmbeddedCayleyTrees S n x) := by
  let _ : Finite (SimpleGraph (Fin n)) :=
    Finite.of_injective (fun G : SimpleGraph (Fin n) ↦ G.Adj) fun G₁ G₂ h ↦ by
      ext u v; exact eq_iff_iff.mp (congrFun (congrFun h u) v)
  let B := RootedCayleyTree n × (Fin n → Finset.Icc (-(n : ℤ)) (n : ℤ))
  let f : SEmbeddedCayleyTrees S n x → B := fun ⟨⟨C, ℓ⟩, hroot, hstep, _⟩ ↦
    ⟨C, fun v ↦ ⟨ℓ v, Finset.mem_Icc.mpr (abs_le.mp (by
      have h1 := abs_label_le_depth_of_hasCayleyStepIncrements hroot hstep (cayleyDepth C v) v rfl
      have h2 : (cayleyDepth C v : ℤ) ≤ n := by exact_mod_cast (cayleyDepth_lt_card C v).le
      exact h1.trans h2))⟩⟩
  refine Finite.of_injective f ?_
  rintro ⟨⟨C₁, ℓ₁⟩, _⟩ ⟨⟨C₂, ℓ₂⟩, _⟩ heq
  have hC : C₁ = C₂ := congrArg Prod.fst heq
  have hℓ : ℓ₁ = ℓ₂ :=
    funext fun v ↦ congrArg Subtype.val (congrFun (congrArg Prod.snd heq) v)
  subst hC hℓ; rfl

end Papers.arxiv_2611_12525
