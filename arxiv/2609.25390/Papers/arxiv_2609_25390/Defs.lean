/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Bourneuf, Raphael Steiner, Stéphan
   Thomassé, Yuval Wigderson, "Asymmetric Homomorphism Thresholds for Graphs of Large Odd
   Girth", arXiv:2609.25390v1, https://arxiv.org/abs/2609.25390v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MinDegreeThreshold.Basic
public import PaperLib.Combinatorics.MinDegreeThreshold.Conjectures
public import PaperLib.Combinatorics.MinDegreeThreshold.NeighborhoodVC
public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import PaperLib.Topology.BorsukUlam.AntipodalSphere
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Core Definitions for Asymmetric Homomorphism Thresholds of Large-Odd-Girth Graphs

This module defines the paper-specific graph constructions from Bourneuf, Steiner, Thomassé, and
Wigderson (*Asymmetric Homomorphism Thresholds for Graphs of Large Odd Girth*, `arXiv:2609.25390`)
on top of canonical `SimpleGraph`, `SimpleGraph.FamilyFree`, `SimpleGraph.oddCycleFamily`,
`SimpleGraph.IsAsymHomAdmissible`, `SimpleGraph.asymHomThreshold`, and `AntipodalSphere` carriers:

1. **Pattern packing and threshold bounds**: `toFinPattern` (packing a finite simple graph on
   `Fintype.card V` vertices as `Σ n : ℕ, SimpleGraph (Fin n)`), `familyFree_insert_iff`, and the
   infimum characterization lemmas `asymHomThreshold_le_of_forall_gt` and
   `le_asymHomThreshold_of_forall_lt` for `SimpleGraph.asymHomThreshold`.
2. **Generalized Mycielskians**: `genMycielskian` ($M_k(\Gamma)$) and `iteratedGenMycielski`
   ($\Gamma_k^t$), together with the base isomorphisms $\Gamma_0^t \simeqg K_t$.
3. **Borsuk graphs**: `borsukGraph` ($Bor(d, \theta)$) on the unit sphere $S^d$ equipped with
   angular distance.
-/

@[expose] public section

namespace Papers.arxiv_2609_25390

open SimpleGraph

/-! ### 1. Finite Pattern Packing and Asymmetric Threshold Infimum Helpers -/

/-- Pack a finite simple graph `G` on `V` into `Σ n : ℕ, SimpleGraph (Fin n)` via
`Fintype.equivFin V`. -/
noncomputable def toFinPattern {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Σ n : ℕ, SimpleGraph (Fin n) :=
  ⟨Fintype.card V, G.comap (Fintype.equivFin V).symm⟩

@[simp]
lemma toFinPattern_fst {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (toFinPattern G).1 = Fintype.card V :=
  rfl

@[simp]
lemma toFinPattern_snd {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (toFinPattern G).2 = G.comap (Fintype.equivFin V).symm :=
  rfl

/-- Canonical graph isomorphism between `(toFinPattern G).2` and `G`. -/
noncomputable def isoToFinPattern {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (toFinPattern G).2 ≃g G where
  toEquiv := (Fintype.equivFin V).symm
  map_rel_iff' := Iff.rfl

lemma familyFree_insert_iff {V : Type*} (P : Σ n : ℕ, SimpleGraph (Fin n))
    (ℱ : Set (Σ n : ℕ, SimpleGraph (Fin n))) (G : SimpleGraph V) :
    FamilyFree (insert P ℱ) G ↔ P.2.Free G ∧ FamilyFree ℱ G := by
  simp only [familyFree_iff, Set.mem_insert_iff, forall_eq_or_imp]

lemma asymHomThreshold_le_of_forall_gt
    {ℱ₁ ℱ₂ : Set (Σ k : ℕ, SimpleGraph (Fin k))} {b : ℝ} (hb0 : 0 ≤ b)
    (h : ∀ ε : ℝ, 0 < ε → IsAsymHomAdmissible ℱ₁ ℱ₂ (b + ε)) :
    asymHomThreshold ℱ₁ ℱ₂ ≤ b := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hmem : b + ε ∈ {α : ℝ | 0 ≤ α ∧ IsAsymHomAdmissible ℱ₁ ℱ₂ α} :=
    ⟨by linarith, h ε hε⟩
  exact csInf_le (bddBelow_asymHomAdmissibleSet ℱ₁ ℱ₂) hmem

lemma le_asymHomThreshold_of_forall_lt
    {ℱ₁ ℱ₂ : Set (Σ k : ℕ, SimpleGraph (Fin k))} {b : ℝ}
    (hnonempty : ∀ H ∈ ℱ₂, 0 < H.1)
    (hb : ∀ c : ℝ, 0 ≤ c → c < b → ¬ IsAsymHomAdmissible ℱ₁ ℱ₂ c) :
    b ≤ asymHomThreshold ℱ₁ ℱ₂ := by
  have hset : {α : ℝ | 0 ≤ α ∧ IsAsymHomAdmissible ℱ₁ ℱ₂ α}.Nonempty :=
    ⟨1, zero_le_one, isAsymHomAdmissible_one hnonempty⟩
  refine le_csInf hset ?_
  intro c hc
  by_contra hlt
  push Not at hlt
  exact hb c hc.1 hlt hc.2

/-! ### 2. Generalized Mycielskians $M_k(\Gamma)$ and $\Gamma_k^t$ -/

/-- The vertex type `(V × Fin (k + 1)) ⊕ Unit` of the `k`-fold Mycielskian $M_k(\Gamma)$, where
`Sum.inl (v, i)` represents $(v, i+1) \in V(\Gamma) \times [k+1]$ and `Sum.inr ()` is the apex
vertex $r$. -/
abbrev GenMycielskianVert (V : Type*) (k : ℕ) : Type _ :=
  (V × Fin (k + 1)) ⊕ Unit

/-- The `k`-fold Mycielskian $M_k(\Gamma)$ (Stiebitz 1985) of a simple graph $\Gamma$:
- `Sum.inl (v, Fin.last k)` induces a copy of $\Gamma$;
- for $0 \le i < k$, `Sum.inl (v, i)` is adjacent to `Sum.inl (w, i + 1)` iff
  $\Gamma.\mathrm{Adj}\ v\ w$;
- `Sum.inr ()` is adjacent to `Sum.inl (v, 0)` for every $v \in V(\Gamma)$. -/
def genMycielskian {V : Type*} (k : ℕ) (Γ : SimpleGraph V) :
    SimpleGraph (GenMycielskianVert V k) where
  Adj x y := match x, y with
    | Sum.inl (v, i), Sum.inl (w, j) =>
        Γ.Adj v w ∧ ((i = Fin.last k ∧ j = Fin.last k) ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val)
    | Sum.inl (_, i), Sum.inr () => i.val = 0
    | Sum.inr (), Sum.inl (_, j) => j.val = 0
    | Sum.inr (), Sum.inr () => False
  symm := ⟨fun x y ↦ by
    rcases x with ⟨v, i⟩ | ⟨⟩ <;> rcases y with ⟨w, j⟩ | ⟨⟩ <;> simp only [or_comm]
    · rintro ⟨hadj, h⟩
      exact ⟨(Γ.adj_comm v w).mp hadj, by tauto⟩
    · exact id
    · exact id
    · exact id⟩
  loopless := ⟨fun x ↦ by
    rcases x with ⟨v, i⟩ | ⟨⟩
    · simp
    · simp⟩

/-- The vertex type of the `t`-th iterated `k`-fold Mycielskian $\Gamma_k^t$ ($t \ge 2$), with
$\Gamma_k^t = K_2$ for $t \le 2$ and $\Gamma_k^{t+1} = M_k(\Gamma_k^t)$. -/
def IteratedGenMycielskiVert (k : ℕ) : ℕ → Type
  | 0 => Fin 2
  | 1 => Fin 2
  | 2 => Fin 2
  | t + 3 => GenMycielskianVert (IteratedGenMycielskiVert k (t + 2)) k

instance instFintypeIteratedGenMycielskiVert (k t : ℕ) :
    Fintype (IteratedGenMycielskiVert k t) := by
  induction t with
  | zero => exact inferInstanceAs (Fintype (Fin 2))
  | succ t ih =>
    cases t with
    | zero => exact inferInstanceAs (Fintype (Fin 2))
    | succ t =>
      cases t with
      | zero => exact inferInstanceAs (Fintype (Fin 2))
      | succ t => exact inferInstanceAs (Fintype (GenMycielskianVert _ k))

/-- The sequence of `k`-fold Mycielskians $(\Gamma_k^t)_{t \ge 2}$, with $\Gamma_k^2 = K_2$ and
$\Gamma_k^{t+1} = M_k(\Gamma_k^t)$. -/
def iteratedGenMycielski (k : ℕ) : (t : ℕ) → SimpleGraph (IteratedGenMycielskiVert k t)
  | 0 => ⊤
  | 1 => ⊤
  | 2 => ⊤
  | t + 3 => genMycielskian k (iteratedGenMycielski k (t + 2))

@[simp]
lemma card_iteratedGenMycielskiVert_two (k : ℕ) :
    Fintype.card (IteratedGenMycielskiVert k 2) = 2 := rfl

@[simp]
lemma card_iteratedGenMycielskiVert_succ_of_two_le (k t : ℕ) (ht : 2 ≤ t) :
    Fintype.card (IteratedGenMycielskiVert k (t + 1)) =
      Fintype.card (IteratedGenMycielskiVert k t) * (k + 1) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  have heq : 2 + m + 1 = m + 3 := by omega
  have heq2 : 2 + m = m + 2 := by omega
  rw [heq, heq2]
  change Fintype.card ((IteratedGenMycielskiVert k (m + 2) × Fin (k + 1)) ⊕ Unit) =
    Fintype.card (IteratedGenMycielskiVert k (m + 2)) * (k + 1) + 1
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]

/-- For $k = 0$, the `0`-fold Mycielskian $M_0(\Gamma)$ adds a universal apex vertex to $\Gamma$,
so $M_0(K_m) \simeqg K_{m+1}$. -/
def genMycielskianZeroTopIso (m : ℕ) :
    genMycielskian 0 (⊤ : SimpleGraph (Fin m)) ≃g (⊤ : SimpleGraph (Fin (m + 1))) where
  toEquiv :=
    { toFun := fun x ↦ match x with
        | Sum.inl (v, _) => v.castSucc
        | Sum.inr () => Fin.last m
      invFun := Fin.lastCases (Sum.inr ()) (fun v ↦ Sum.inl (v, 0))
      left_inv := fun x ↦ by
        rcases x with ⟨v, i⟩ | ⟨⟩
        · fin_cases i
          simp
        · simp
      right_inv := fun i ↦ by
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j
          simp }
  map_rel_iff' := by
    intro a b
    rcases a with ⟨v, i⟩ | ⟨⟩ <;> rcases b with ⟨w, j⟩ | ⟨⟩
    · fin_cases i; fin_cases j
      simp [genMycielskian, Fin.castSucc_inj]
    · fin_cases i
      simp [genMycielskian, Fin.castSucc_ne_last]
    · fin_cases j
      simp [genMycielskian, Ne.symm (Fin.castSucc_ne_last w)]
    · simp [genMycielskian]

/-- For $k = 0$ and every $t \ge 2$, $\Gamma_0^t$ is isomorphic to the complete graph $K_t$. -/
def iteratedGenMycielskiZeroIsoTop :
    ∀ t : ℕ, 2 ≤ t → iteratedGenMycielski 0 t ≃g (⊤ : SimpleGraph (Fin t))
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => RelIso.refl (⊤ : SimpleGraph (Fin 2)).Adj
  | t + 3, _ =>
      let ih := iteratedGenMycielskiZeroIsoTop (t + 2) (by omega)
      let lift : genMycielskian 0 (iteratedGenMycielski 0 (t + 2)) ≃g
          genMycielskian 0 (⊤ : SimpleGraph (Fin (t + 2))) :=
        { toEquiv := Equiv.sumCongr (Equiv.prodCongr ih.toEquiv (Equiv.refl _)) (Equiv.refl _)
          map_rel_iff' := by
            intro a b
            rcases a with ⟨v, i⟩ | ⟨⟩ <;> rcases b with ⟨w, j⟩ | ⟨⟩
            · fin_cases i; fin_cases j
              simp only [genMycielskian, Equiv.sumCongr_apply, Sum.map_inl, Equiv.prodCongr_apply,
                Prod.map_apply, Equiv.coe_refl, id_eq, Fin.zero_eta, Fin.isValue, Fin.last_zero,
                and_self, Fin.val_zero, Nat.zero_add, one_ne_zero, or_self, or_false, and_true]
              exact ih.map_rel_iff
            · fin_cases i
              simp [genMycielskian]
            · fin_cases j
              simp [genMycielskian]
            · simp [genMycielskian] }
      lift.trans (genMycielskianZeroTopIso (t + 2))

lemma card_iteratedGenMycielskiVert_zero {t : ℕ} (ht : 2 ≤ t) :
    Fintype.card (IteratedGenMycielskiVert 0 t) = t := by
  simpa using Fintype.card_congr (iteratedGenMycielskiZeroIsoTop t ht).toEquiv

/-! ### 4. Borsuk Graphs $Bor(d, \theta)$ -/

/-- The angular distance $\mathrm{dist}(u, v) \in [0, \pi]$ between two points on the $d$-sphere
$S^d = \mathrm{AntipodalSphere}\ (d + 1)$. -/
noncomputable def sphereAngularDist {d : ℕ} (u v : AntipodalSphere (d + 1)) : ℝ :=
  InnerProductGeometry.angle
    (u : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin (d + 1)))

lemma sphereAngularDist_def {d : ℕ} (u v : AntipodalSphere (d + 1)) :
    sphereAngularDist u v =
      InnerProductGeometry.angle
        (u : EuclideanSpace ℝ (Fin (d + 1))) (v : EuclideanSpace ℝ (Fin (d + 1))) :=
  rfl

/-- The $d$-dimensional $\theta$-Borsuk graph $Bor(d, \theta)$ on
$S^d = \mathrm{AntipodalSphere}\ (d + 1)$, joining distinct points $u, v \in S^d$ whose angular
distance is at least $\pi - \theta$. -/
def borsukGraph (d : ℕ) (θ : ℝ) : SimpleGraph (AntipodalSphere (d + 1)) where
  Adj u v := u ≠ v ∧ Real.pi - θ ≤ sphereAngularDist u v
  symm := ⟨fun u v h ↦
    ⟨h.1.symm, by simpa [sphereAngularDist, InnerProductGeometry.angle_comm] using h.2⟩⟩
  loopless := ⟨fun u h ↦ h.1 rfl⟩

end Papers.arxiv_2609_25390
