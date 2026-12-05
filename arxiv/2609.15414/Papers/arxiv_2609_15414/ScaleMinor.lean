module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengli Li, Leyou Xu, Bo Zhou, "Large
   Complete Minors from a Cheeger Condition", arXiv:2609.15414,
   https://arxiv.org/abs/2609.15414. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_15414.ConnectedBranches
public import Papers.arxiv_2609_15414.ScaleHitting

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Scale-Dependent Complete and Dense Minors

Formalization of the recursive partition claim and the
scale minor lemma from Section 4 of:
Chengli Li, Leyou Xu, and Bo Zhou, *"Large Complete Minors from a Cheeger Condition"*,
`arXiv:2609.15414v1` (`large-complete-minors.tex`).

## Main declarations

- `Papers.arxiv_2609_15414.prefixUnion`: prefix union `⋃_{r < s} T r` of the first `s` finsets
  in a tuple `T : Fin j → Finset V`, with `prefixUnion_def`, `prefixUnion_zero_right`, and
  `prefixUnion_last`.
- `Papers.arxiv_2609_15414.scale_recursive_partition`:
  existence of pairwise disjoint small connected hitting sets `T₀, ..., T_{k-1}` disjoint from
  `⋃ i, A i` together with nested remainder partitions `(⋃ i, A i ∪ F_s) ⊔ D_s ⊔ U_s = univ`
  satisfying both part (i) (full active hitting under `n * log d ≤ d * ℓ ^ 2`) and part (ii)
  (`3 / 4` active hitting under `n ≤ d * ℓ ^ 2`).
- `Papers.arxiv_2609_15414.minor_at_scale`: scale-dependent minor lemma
  producing either a `K_k` minor of order `Ω(n / ℓ)` when `d * ℓ^2 ≥ n * log d` or a minor of
  average degree `Ω(n / ℓ)` when `d * ℓ^2 ≥ n`.

## Source correspondence

- `\label{eq:scale-recursive-partition}`: `Papers.arxiv_2609_15414.prefixUnion`,
  `Papers.arxiv_2609_15414.scale_recursive_partition`
- `\label{lem:scale}`: `Papers.arxiv_2609_15414.minor_at_scale`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_15414

open Finset

private lemma fin_antitone_subset {α : Type*} {n : ℕ} (U : Fin (n + 1) → Finset α)
    (hstep : ∀ r : Fin n, U r.succ ⊆ U r.castSucc) :
    ∀ r s : Fin (n + 1), r ≤ s → U s ⊆ U r := by
  intro r s hrs
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hrs)
  induction d generalizing s with
  | zero =>
    have hrs_eq : r = s := Fin.ext (by omega)
    subst hrs_eq
    exact Subset.rfl
  | succ d ih =>
    have hs_pos : 0 < s.1 := by omega
    let s₀ : Fin n := ⟨s.1 - 1, by omega⟩
    rw [show s = s₀.succ from Fin.ext (by simp [s₀]; omega)]
    exact (hstep s₀).trans
      (ih s₀.castSucc (Fin.le_iff_val_le_val.mpr (by simp [s₀]; omega)) (by simp [s₀]; omega))

/-- Prefix union `⋃_{r < s} T r` of the first `s` finsets in `T`. -/
def prefixUnion {V : Type*} [DecidableEq V] (j : ℕ) (T : Fin j → Finset V)
    (s : Fin (j + 1)) : Finset V :=
  (Finset.univ.filter fun r : Fin j ↦ r.1 < s.1).biUnion T

/-- Definitional expansion of `Papers.arxiv_2609_15414.prefixUnion`. -/
lemma prefixUnion_def {V : Type*} [DecidableEq V] (j : ℕ) (T : Fin j → Finset V)
    (s : Fin (j + 1)) :
    prefixUnion j T s = (Finset.univ.filter fun r : Fin j ↦ r.1 < s.1).biUnion T :=
  rfl

/-- At stage `0`, the prefix union `prefixUnion j T 0` is empty (`F_0 = ∅`). -/
@[simp, grind =]
theorem prefixUnion_zero_right {V : Type*} [DecidableEq V] (j : ℕ) (T : Fin j → Finset V) :
    prefixUnion j T 0 = ∅ := by
  ext v
  simp [prefixUnion]

/-- At the final stage `Fin.last j`, `prefixUnion j T (Fin.last j)` is the full union
`⋃ r, T r`. -/
theorem prefixUnion_last {V : Type*} [DecidableEq V] (j : ℕ) (T : Fin j → Finset V) :
    prefixUnion j T (Fin.last j) = Finset.univ.biUnion T := by
  ext v
  simp [prefixUnion]

private lemma prefixUnion_zero {V : Type*} [DecidableEq V] (T : Fin 0 → Finset V) (s : Fin 1) :
    prefixUnion 0 T s = ∅ := by ext v; simp [prefixUnion]

private lemma prefixUnion_snoc_castSucc {V : Type*} [DecidableEq V] (j : ℕ)
    (T : Fin j → Finset V) (T_new : Finset V) (s : Fin (j + 1)) :
    prefixUnion (j + 1) (Fin.snoc T T_new) s.castSucc = prefixUnion j T s := by
  ext v
  simp only [prefixUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.val_castSucc]
  constructor
  · rintro ⟨r, hrs, hvr⟩
    induction r using Fin.lastCases with
    | last => simp only [Fin.val_last] at hrs; omega
    | cast r₀ => rw [Fin.snoc_castSucc] at hvr; exact ⟨r₀, hrs, hvr⟩
  · rintro ⟨r₀, hrs, hvr⟩
    exact ⟨r₀.castSucc, hrs, by simpa only [Fin.snoc_castSucc] using hvr⟩

private lemma prefixUnion_snoc_last {V : Type*} [DecidableEq V] (j : ℕ)
    (T : Fin j → Finset V) (T_new : Finset V) :
    prefixUnion (j + 1) (Fin.snoc T T_new) (Fin.last (j + 1)) =
      prefixUnion j T (Fin.last j) ∪ T_new := by
  rw [prefixUnion_last, prefixUnion_last]
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨r, hvr⟩
    induction r using Fin.lastCases with
    | last => rw [Fin.snoc_last] at hvr; exact Or.inr hvr
    | cast r₀ => rw [Fin.snoc_castSucc] at hvr; exact Or.inl ⟨r₀, hvr⟩
  · rintro (⟨r₀, hvr⟩ | hv)
    · exact ⟨r₀.castSucc, by simpa only [Fin.snoc_castSucc] using hvr⟩
    · exact ⟨Fin.last j, by simpa only [Fin.snoc_last] using hv⟩

private lemma induce_map_subtype_connected {V : Type*}
    (G : SimpleGraph V) (U : Finset V) (T₀ : Finset (U : Set V))
    (hT₀ : ((G.induce (U : Set V)).induce (T₀ : Set (U : Set V))).Connected) :
    (G.induce ((T₀.map (Function.Embedding.subtype _) : Finset V) : Set V)).Connected := by
  classical
  let T : Finset V := T₀.map (Function.Embedding.subtype _)
  have hT_sub : T ⊆ U := fun v hv ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv; exact u.2
  let e : (T₀ : Set (U : Set V)) ≃ (T : Set V) :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun v ↦ ⟨⟨v.1, hT_sub v.2⟩, by
        obtain ⟨u, hu, huv⟩ := Finset.mem_map.mp v.2
        exact (Subtype.ext huv : u = ⟨v.1, hT_sub v.2⟩) ▸ hu⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let φ : (G.induce (U : Set V)).induce (T₀ : Set (U : Set V)) ≃g G.induce (T : Set V) :=
    { toEquiv := e, map_rel_iff' := Iff.rfl }
  obtain ⟨x₀⟩ := hT₀.nonempty
  refine { preconnected := fun x y ↦ ?_, nonempty := ⟨φ x₀⟩ }
  obtain ⟨p⟩ := hT₀.preconnected (φ.symm x) (φ.symm y)
  change (G.induce (T : Set V)).Reachable x y
  rw [← φ.apply_symm_apply x, ← φ.apply_symm_apply y]
  exact p.reachable.map φ.toHom

private lemma maxDegree_induce_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    (G.induce (U : Set V)).maxDegree ≤ G.maxDegree := by
  classical
  let H := G.induce (U : Set V)
  refine H.maxDegree_le_of_forall_degree_le _ fun u ↦ ?_
  rw [← H.card_neighborFinset_eq_degree u]
  calc
    #(H.neighborFinset u) ≤ #(G.neighborFinset u.1) :=
      Finset.card_le_card_of_injOn Subtype.val
        (fun w hw ↦ (G.mem_neighborFinset u.1 w.1).mpr ((H.mem_neighborFinset u w).mp hw))
        (fun _ _ _ _ h ↦ Subtype.ext h)
    _ = G.degree u.1 := G.card_neighborFinset_eq_degree u.1
    _ ≤ G.maxDegree := G.degree_le_maxDegree u.1

private lemma active_count_ge_of_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {ε d c ζ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hζ0 : 0 < ζ) {ℓ m : ℕ} {A Q : Fin m → Finset V} {X F D U : Finset V}
    (hAQ : ∀ i, Q i ⊆ G.vertexBoundaryFinset (A i) \ X)
    (hXFU : Disjoint (X ∪ F) U) (hDU : Disjoint D U) (hpart : (X ∪ F) ∪ D ∪ U = Finset.univ)
    (hX : (X.card : ℝ) ≤ ε * ζ * (Fintype.card V : ℝ) / 32)
    (hF : (F.card : ℝ) ≤ ε * ζ * (Fintype.card V : ℝ) / 32)
    (hD : (D.card : ℝ) ≤ 4 * ((X ∪ F).card : ℝ) / (3 * ε))
    (hZ_stab : ∀ Z : Finset V, (Z.card : ℝ) ≤ ζ * (Fintype.card V : ℝ) →
      (((Finset.univ : Finset (Fin m)).filter fun i ↦
        (((Q i \ Z).card : ℝ) < c * d * (ℓ : ℝ))).card : ℝ) < (m : ℝ) / 16) :
    15 * (m : ℝ) / 16 ≤
      (((Finset.univ : Finset (Fin m)).filter fun i ↦
        c * d * (ℓ : ℝ) ≤ ((Q i ∩ U).card : ℝ)).card : ℝ) := by
  let n : ℕ := Fintype.card V
  have hXF_bound : ((X ∪ F).card : ℝ) ≤ ε * ζ * (n : ℝ) / 16 := by
    have h1 : ((X ∪ F).card : ℝ) ≤ (X.card : ℝ) + (F.card : ℝ) := by
      exact_mod_cast Finset.card_union_le X F
    linarith
  have hD_zeta : (D.card : ℝ) ≤ ζ * (n : ℝ) / 12 := by
    refine hD.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr ?_)
    have h1 : 4 * ((X ∪ F).card : ℝ) * 12 ≤ 4 * (ε * ζ * (n : ℝ) / 16) * 12 := by gcongr
    linarith [show 4 * (ε * ζ * (n : ℝ) / 16) * 12 = ζ * (n : ℝ) * (3 * ε) by ring]
  have hDF_zeta : ((D ∪ F).card : ℝ) ≤ ζ * (n : ℝ) := by
    have h1 : ((D ∪ F).card : ℝ) ≤ (D.card : ℝ) + (F.card : ℝ) := by
      exact_mod_cast Finset.card_union_le D F
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h2 : ε * ζ * (n : ℝ) / 32 ≤ 1 * ζ * (n : ℝ) / 32 := by gcongr
    linarith
  have hQ_eq : ∀ i : Fin m, Q i ∩ U = Q i \ (D ∪ F) := fun i ↦ by
    ext v
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union, not_or]
    refine ⟨fun ⟨hvQ, hvU⟩ ↦ ⟨hvQ, Finset.disjoint_right.mp hDU hvU,
      fun hvF ↦ Finset.disjoint_right.mp hXFU hvU (Finset.mem_union_right X hvF)⟩,
      fun ⟨hvQ, hvD, hvF⟩ ↦ ⟨hvQ, ?_⟩⟩
    have hvX : v ∉ X := (Finset.mem_sdiff.mp (hAQ i hvQ)).2
    have hv_univ : v ∈ (X ∪ F) ∪ D ∪ U := hpart ▸ Finset.mem_univ v
    simp only [Finset.mem_union] at hv_univ
    rcases hv_univ with ((hvX' | hvF') | hvD') | hvU
    · exact absurd hvX' hvX
    · exact absurd hvF' hvF
    · exact absurd hvD' hvD
    · exact hvU
  let I_act := Finset.univ.filter fun i : Fin m ↦ c * d * (ℓ : ℝ) ≤ ((Q i ∩ U).card : ℝ)
  let I_bad := Finset.univ.filter fun i : Fin m ↦ ((Q i \ (D ∪ F)).card : ℝ) < c * d * (ℓ : ℝ)
  have hbad_lt : (I_bad.card : ℝ) < (m : ℝ) / 16 := hZ_stab (D ∪ F) hDF_zeta
  have hact_bad_disj : Disjoint I_act I_bad := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by
    rw [hQ_eq i] at h1; linarith
  have hact_bad_union : I_act ∪ I_bad = Finset.univ := by
    ext i
    simp only [I_act, I_bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hQ_eq i]
    by_cases h : c * d * (ℓ : ℝ) ≤ ((Q i \ (D ∪ F)).card : ℝ)
    · simp [h]
    · simp [h, not_le.mp h]
  have hcard_real : (I_act.card : ℝ) + (I_bad.card : ℝ) = (m : ℝ) := by
    exact_mod_cast (by
      rw [← Finset.card_union_of_disjoint hact_bad_disj, hact_bad_union, Finset.card_univ,
        Fintype.card_fin] : I_act.card + I_bad.card = m)
  linarith

private lemma scale_recursive_partition_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε d c C ξ ζ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hd_pos : 0 < d)
    (hC0 : 0 < C) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ ε)
    (hmax : (G.maxDegree : ℝ) ≤ d) (hcheeg : ε * d ≤ G.edgeIsoperimetric)
    {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓn : (ℓ : ℝ) ≤ (Fintype.card V : ℝ) / (2 * d))
    {m : ℕ} (hm1 : 1 ≤ m) (A Q : Fin m → Finset V)
    (hAQ : ∀ i, Q i ⊆ G.vertexBoundaryFinset (A i) \ (Finset.univ.biUnion A))
    (hX : ((Finset.univ.biUnion A).card : ℝ) ≤ ε * ζ * (Fintype.card V : ℝ) / 32)
    (hm_lower : ξ * (Fintype.card V : ℝ) / (ℓ : ℝ) ≤ (m : ℝ))
    (hm_upper : (m : ℝ) ≤ 4 * ξ * (Fintype.card V : ℝ) / (ℓ : ℝ))
    (hZ_stab : ∀ Z : Finset V, (Z.card : ℝ) ≤ ζ * (Fintype.card V : ℝ) →
      (((Finset.univ : Finset (Fin m)).filter fun i ↦
        (((Q i \ Z).card : ℝ) < c * d * (ℓ : ℝ))).card : ℝ) < (m : ℝ) / 16)
    (fullHit : Bool)
    (hHitStep : ∀ (U : Finset V), (Fintype.card V : ℝ) / 2 ≤ (U.card : ℝ) →
      ε * d / 4 ≤ (G.induce (U : Set V)).edgeIsoperimetric →
      ∀ {q : ℕ}, 1 ≤ q →
      15 * ξ * (Fintype.card V : ℝ) / (16 * (ℓ : ℝ)) ≤ (q : ℝ) →
      (q : ℝ) ≤ 4 * ξ * (Fintype.card V : ℝ) / (ℓ : ℝ) →
      ∀ (W : Fin q → Finset (U : Set V)),
      (∀ r, c * d * (ℓ : ℝ) ≤ ((W r).card : ℝ)) →
      ∃ T₀ : Finset (U : Set V),
        T₀.Nonempty ∧ ((G.induce (U : Set V)).induce (T₀ : Set (U : Set V))).Connected ∧
        (T₀.card : ℝ) ≤ C * (ℓ : ℝ) ∧
        ((fullHit = true → ∀ r, ¬ Disjoint T₀ (W r)) ∧
        (fullHit = false → (3 : ℝ) / 4 * (q : ℝ) ≤
          (((Finset.univ : Finset (Fin q)).filter fun r ↦ ¬ Disjoint T₀ (W r)).card : ℝ))))
    {k : ℕ} (hk_bound : (k : ℝ) * C * (ℓ : ℝ) ≤ ε * ζ * (Fintype.card V : ℝ) / 32) :
    ∀ j : ℕ, j ≤ k →
      ∃ (T : Fin j → Finset V) (D U : Fin (j + 1) → Finset V),
        Pairwise (fun r s ↦ Disjoint (T r) (T s)) ∧
        (∀ r : Fin j, (T r).Nonempty ∧ (G.induce (T r : Set V)).Connected ∧
          Disjoint (T r) (Finset.univ.biUnion A) ∧ ((T r).card : ℝ) ≤ C * (ℓ : ℝ)) ∧
        (∀ s : Fin (j + 1),
          let F := prefixUnion j T s
          Disjoint (Finset.univ.biUnion A ∪ F) (D s) ∧
          Disjoint (Finset.univ.biUnion A ∪ F) (U s) ∧
          Disjoint (D s) (U s) ∧
          (Finset.univ.biUnion A ∪ F) ∪ D s ∪ U s = Finset.univ ∧
          (G.cutEdgeCount (D s) (U s) : ℝ) ≤ (ε * d / 4) * ((D s).card : ℝ) ∧
          ((D s).card : ℝ) ≤ 4 * ((Finset.univ.biUnion A ∪ F).card : ℝ) / (3 * ε) ∧
          (Fintype.card V : ℝ) / 2 ≤ ((U s).card : ℝ) ∧
          ε * d / 4 ≤ (G.induce (U s : Set V)).edgeIsoperimetric ∧
          15 * (m : ℝ) / 16 ≤
            (((Finset.univ : Finset (Fin m)).filter fun i ↦
              c * d * (ℓ : ℝ) ≤ ((Q i ∩ U s).card : ℝ)).card : ℝ)) ∧
        (∀ r : Fin j, D r.castSucc ⊆ D r.succ) ∧
        (∀ r : Fin j, U r.succ ⊆ U r.castSucc \ T r) ∧
        (∀ r : Fin j, T r ⊆ U r.castSucc ∧
          ((fullHit = true → ∀ i : Fin m,
            c * d * (ℓ : ℝ) ≤ ((Q i ∩ U r.castSucc).card : ℝ) →
            ¬ Disjoint (T r) (Q i ∩ U r.castSucc)) ∧
          (fullHit = false →
            (3 : ℝ) / 4 *
                (((Finset.univ : Finset (Fin m)).filter fun i ↦
                  c * d * (ℓ : ℝ) ≤ ((Q i ∩ U r.castSucc).card : ℝ)).card : ℝ) ≤
              (((Finset.univ : Finset (Fin m)).filter fun i ↦
                c * d * (ℓ : ℝ) ≤ ((Q i ∩ U r.castSucc).card : ℝ) ∧
                  ¬ Disjoint (T r) (Q i ∩ U r.castSucc)).card : ℝ)))) := by
  let n : ℕ := Fintype.card V
  let X : Finset V := Finset.univ.biUnion A
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 : (ℓ : ℝ) * (2 * d) ≤ (n : ℝ) := (le_div_iff₀ (by positivity)).mp hℓn
    nlinarith
  have hX_eps : (X.card : ℝ) ≤ ε ^ 2 * (n : ℝ) / 16 := by
    have h1 : ε * ζ * (n : ℝ) / 32 ≤ ε * ε * (n : ℝ) / 32 := by gcongr
    linarith
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨D₀, U₀, hXD₀, hXU₀, hD₀U₀, hpart₀, _, hD₀_cut, hD₀_Y, hU₀_card, hU₀_cheeg, _⟩ :=
      remainder_subgraph G hε0 hε1 hd_pos hmax hcheeg (disjoint_empty_right X)
        disjoint_sdiff_self_right (disjoint_empty_left (Finset.univ \ X)) (by simp)
        hX_eps (by simp only [card_empty, CharP.cast_eq_zero]; positivity)
        (by simp [SimpleGraph.cutEdgeCount_eq_sum_degreeIn_left])
    have hact₀ := active_count_ge_of_partition G hε0 hε1 hζ0 (A := A) (Q := Q) (F := ∅) hAQ
      (by simpa using hXU₀) hD₀U₀ (by simpa using hpart₀) hX
      (by simp only [card_empty, CharP.cast_eq_zero]; positivity)
      (by simpa using hD₀_Y) hZ_stab
    refine ⟨Fin.elim0, fun _ ↦ D₀, fun _ ↦ U₀, fun r ↦ r.elim0, fun r ↦ r.elim0, ?_,
      fun r ↦ r.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0⟩
    intro s; dsimp only; rw [prefixUnion_zero, Finset.union_empty]
    exact ⟨hXD₀, hXU₀, hD₀U₀, hpart₀, hD₀_cut, hD₀_Y, hU₀_card, hU₀_cheeg, hact₀⟩
  | succ j ih =>
    intro hj
    obtain ⟨T, D, U, hTpair, hTprop, hSprop, hDstep, hUstep, hThit⟩ := ih (Nat.le_of_succ_le hj)
    let jL : Fin (j + 1) := Fin.last j
    let F_last : Finset V := prefixUnion j T jL
    let D_last : Finset V := D jL
    let U_last : Finset V := U jL
    obtain ⟨hXFD, hXFU, hDU, hpart, hD_cut, hD_Y, hU_card, hU_cheeg, hact_card⟩ := hSprop jL
    have hF_card : (F_last.card : ℝ) ≤ (j : ℝ) * C * (ℓ : ℝ) := by
      have hF_nat : F_last.card ≤ ∑ r : Fin j, (T r).card := by
        dsimp [F_last, jL]; rw [prefixUnion_last]; exact Finset.card_biUnion_le
      have hsum : ∑ r : Fin j, ((T r).card : ℝ) ≤ ∑ _r : Fin j, C * (ℓ : ℝ) :=
        Finset.sum_le_sum fun r _ ↦ (hTprop r).2.2.2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      exact (by exact_mod_cast hF_nat : (F_last.card : ℝ) ≤ ∑ r : Fin j, ((T r).card : ℝ)).trans
        (hsum.trans_eq (by ring))
    let I_act := Finset.univ.filter fun i : Fin m ↦ c * d * (ℓ : ℝ) ≤ ((Q i ∩ U_last).card : ℝ)
    let q : ℕ := I_act.card
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hq_pos : 1 ≤ q := Nat.cast_pos.mp (by linarith : (0 : ℝ) < (q : ℝ))
    have hq_low : 15 * ξ * (n : ℝ) / (16 * (ℓ : ℝ)) ≤ (q : ℝ) := by
      have h1 : (15 / 16 : ℝ) * (ξ * (n : ℝ) / (ℓ : ℝ)) ≤ (15 / 16 : ℝ) * (m : ℝ) := by gcongr
      have h2 : 15 * ξ * (n : ℝ) / (16 * (ℓ : ℝ)) = (15 / 16) * (ξ * (n : ℝ) / (ℓ : ℝ)) := by ring
      linarith
    have hq_high : (q : ℝ) ≤ 4 * ξ * (n : ℝ) / (ℓ : ℝ) :=
      (by exact_mod_cast (by simpa [q] using Finset.card_le_univ I_act) : (q : ℝ) ≤ (m : ℝ)).trans
        hm_upper
    let e_act : Fin q ≃ I_act := (Fintype.equivFinOfCardEq (by simp [q])).symm
    let W : Fin q → Finset (U_last : Set V) := fun r ↦
      Finset.univ.filter fun u : (U_last : Set V) ↦ u.1 ∈ Q (e_act r).1
    have hW : ∀ r : Fin q, c * d * (ℓ : ℝ) ≤ ((W r).card : ℝ) := fun r ↦ by
      have hW_card : (W r).card = (Q (e_act r).1 ∩ U_last).card := by
        refine Finset.card_bij (fun u _ ↦ u.1)
          (fun u hu ↦ Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hu).2, u.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ?_)
        obtain ⟨hvQ, hvU⟩ := Finset.mem_inter.mp hv
        exact ⟨⟨v, hvU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvQ⟩, rfl⟩
      rw [hW_card]; exact (Finset.mem_filter.mp (e_act r).2).2
    obtain ⟨T₀, hT₀_ne, hT₀_conn, hT₀_card, hT₀_hit⟩ :=
      hHitStep U_last hU_card hU_cheeg hq_pos hq_low hq_high W hW
    let T_new : Finset V := T₀.map (Function.Embedding.subtype _)
    have hT_new_sub : T_new ⊆ U_last := fun v hv ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv; exact u.2
    have hT_new_disj_XF : Disjoint T_new (X ∪ F_last) := (hXFU.mono_right hT_new_sub).symm
    have hT_new_hit_true : fullHit = true → ∀ i : Fin m,
        c * d * (ℓ : ℝ) ≤ ((Q i ∩ U_last).card : ℝ) →
        ¬ Disjoint T_new (Q i ∩ U_last) := by
      intro hfull i hi hdisj
      let r : Fin q := e_act.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      refine hT₀_hit.1 hfull r (Finset.disjoint_left.mpr fun u huT₀ huW ↦ ?_)
      exact Finset.disjoint_left.mp hdisj (Finset.mem_map.mpr ⟨u, huT₀, rfl⟩)
        (Finset.mem_inter.mpr ⟨(by simp [r] : (e_act r).1 = i) ▸ (Finset.mem_filter.mp huW).2, u.2⟩)
    have hT_new_hit_false : fullHit = false →
        (3 : ℝ) / 4 *
            (((Finset.univ : Finset (Fin m)).filter fun i ↦
              c * d * (ℓ : ℝ) ≤ ((Q i ∩ U_last).card : ℝ)).card : ℝ) ≤
          (((Finset.univ : Finset (Fin m)).filter fun i ↦
            c * d * (ℓ : ℝ) ≤ ((Q i ∩ U_last).card : ℝ) ∧
              ¬ Disjoint T_new (Q i ∩ U_last)).card : ℝ) := by
      intro hfull
      let R_hit := Finset.univ.filter fun r : Fin q ↦ ¬ Disjoint T₀ (W r)
      let M_hit := Finset.univ.filter fun i : Fin m ↦
        c * d * (ℓ : ℝ) ≤ ((Q i ∩ U_last).card : ℝ) ∧ ¬ Disjoint T_new (Q i ∩ U_last)
      have hRM : R_hit.card ≤ M_hit.card := by
        refine Finset.card_le_card_of_injOn (fun r ↦ (e_act r).1) (fun r hr ↦ ?_)
          (fun r₁ _ r₂ _ h ↦ e_act.injective (Subtype.ext h))
        obtain ⟨u, huT₀, huW⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hr).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (e_act r).2).2,
          Finset.not_disjoint_iff.mpr ⟨u.1, Finset.mem_map.mpr ⟨u, huT₀, rfl⟩,
            Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp huW).2, u.2⟩⟩⟩
      have h1 : (3 : ℝ) / 4 * (q : ℝ) ≤ (R_hit.card : ℝ) := hT₀_hit.2 hfull
      have h2 : (R_hit.card : ℝ) ≤ (M_hit.card : ℝ) := by exact_mod_cast hRM
      exact h1.trans h2
    let F_next : Finset V := F_last ∪ T_new
    have hF_next_bound : (F_next.card : ℝ) ≤ ε * ζ * (n : ℝ) / 32 := by
      have h1 : (F_next.card : ℝ) ≤ (F_last.card : ℝ) + (T_new.card : ℝ) := by
        exact_mod_cast Finset.card_union_le F_last T_new
      have hT_card : (T_new.card : ℝ) ≤ C * (ℓ : ℝ) := by simpa [T_new] using hT₀_card
      have hj_le_k : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
      have h2 : ((j + 1 : ℕ) : ℝ) * C * (ℓ : ℝ) ≤ (k : ℝ) * C * (ℓ : ℝ) := by gcongr
      push_cast at h2 ⊢; linarith
    have hXF_next_bound : ((X ∪ F_next).card : ℝ) ≤ ε ^ 2 * (n : ℝ) / 16 := by
      have h1 : ((X ∪ F_next).card : ℝ) ≤ (X.card : ℝ) + (F_next.card : ℝ) := by
        exact_mod_cast Finset.card_union_le X F_next
      have h2 : ε * ζ * (n : ℝ) / 16 ≤ ε * ε * (n : ℝ) / 16 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hζ1 hε0.le) (by positivity))
          (by norm_num)
      linarith
    have hXF_eq : X ∪ F_next = (X ∪ F_last) ∪ T_new := by dsimp [F_next]; rw [Finset.union_assoc]
    have hXFn_D : Disjoint (X ∪ F_next) D_last :=
      hXF_eq ▸ Finset.disjoint_union_left.mpr ⟨hXFD, hDU.symm.mono_left hT_new_sub⟩
    have hXFn_U : Disjoint (X ∪ F_next) (U_last \ T_new) :=
      hXF_eq ▸ Finset.disjoint_union_left.mpr
        ⟨hXFU.mono_right Finset.sdiff_subset, disjoint_sdiff_self_right⟩
    have hpart_next : (X ∪ F_next) ∪ D_last ∪ (U_last \ T_new) = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true, F_next]
      by_cases hvT : v ∈ T_new
      · exact Or.inl (Or.inl (Or.inr (Or.inr hvT)))
      · have hv_univ : v ∈ (X ∪ F_last) ∪ D_last ∪ U_last := hpart ▸ Finset.mem_univ v
        simp only [Finset.mem_union] at hv_univ
        rcases hv_univ with ((hvX | hvF) | hvD) | hvU
        · exact Or.inl (Or.inl (Or.inl hvX))
        · exact Or.inl (Or.inl (Or.inr (Or.inl hvF)))
        · exact Or.inl (Or.inr hvD)
        · exact Or.inr ⟨hvU, hvT⟩
    have hD_next_half : (D_last.card : ℝ) ≤ (n : ℝ) / 2 := by
      have hF_bound : (F_last.card : ℝ) ≤ ε * ζ * (n : ℝ) / 32 := by
        have hj_le_k : ((j : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hj
        have h1 : (j : ℝ) * C * (ℓ : ℝ) ≤ (k : ℝ) * C * (ℓ : ℝ) := by
          nlinarith [mul_nonneg hC0.le hℓ_pos.le]
        linarith
      have hXF_bound : ((X ∪ F_last).card : ℝ) ≤ ε * ζ * (n : ℝ) / 16 := by
        have h1 : ((X ∪ F_last).card : ℝ) ≤ (X.card : ℝ) + (F_last.card : ℝ) := by
          exact_mod_cast Finset.card_union_le X F_last
        linarith
      have hD_zeta : (D_last.card : ℝ) ≤ ζ * (n : ℝ) / 12 := by
        refine hD_Y.trans ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr ?_)
        have h1 : 4 * ((X ∪ F_last).card : ℝ) * 12 ≤ 4 * (ε * ζ * (n : ℝ) / 16) * 12 := by gcongr
        linarith [show 4 * (ε * ζ * (n : ℝ) / 16) * 12 = ζ * (n : ℝ) * (3 * ε) by ring]
      have h1 : ζ * (n : ℝ) / 12 ≤ ε * (n : ℝ) / 12 := by gcongr
      have h2 : ε * (n : ℝ) / 12 ≤ 1 * (n : ℝ) / 12 := by gcongr
      linarith
    have hD_next_cut : (G.cutEdgeCount D_last (U_last \ T_new) : ℝ) ≤
        (ε * d / 4) * (D_last.card : ℝ) :=
      (by exact_mod_cast G.cutEdgeCount_mono_right Finset.sdiff_subset :
        (G.cutEdgeCount D_last (U_last \ T_new) : ℝ) ≤
          (G.cutEdgeCount D_last U_last : ℝ)).trans hD_cut
    obtain ⟨D_new, U_new, hXFnD_new, hXFnU_new, hDU_new, hpart_new, hDD_new, hD_new_cut, hD_new_Y,
        hU_new_card, hU_new_cheeg, _⟩ :=
      remainder_subgraph G hε0 hε1 hd_pos hmax hcheeg hXFn_D hXFn_U
        (hDU.mono_right Finset.sdiff_subset) hpart_next hXF_next_bound hD_next_half hD_next_cut
    have hU_new_sub : U_new ⊆ U_last \ T_new := fun v hv ↦ by
      have hvXFn : v ∉ X ∪ F_next := Finset.disjoint_right.mp hXFnU_new hv
      have hvD_new : v ∉ D_new := Finset.disjoint_right.mp hDU_new hv
      refine Finset.mem_sdiff.mpr ⟨?_, fun hvT ↦
        hvXFn (Finset.mem_union_right X (Finset.mem_union_right F_last hvT))⟩
      have hv_old : v ∈ (X ∪ F_last) ∪ D_last ∪ U_last := hpart ▸ Finset.mem_univ v
      simp only [Finset.mem_union] at hv_old
      rcases hv_old with ((hvX | hvF) | hvD) | hvU
      · exact absurd (Finset.mem_union_left F_next hvX) hvXFn
      · exact absurd (Finset.mem_union_right X (Finset.mem_union_left T_new hvF)) hvXFn
      · exact absurd (hDD_new hvD) hvD_new
      · exact hvU
    have hact_new := active_count_ge_of_partition G hε0 hε1 hζ0 (A := A) (Q := Q) (F := F_next)
      hAQ hXFnU_new hDU_new hpart_new hX hF_next_bound hD_new_Y hZ_stab
    refine ⟨Fin.snoc T T_new, Fin.snoc D D_new, Fin.snoc U U_new, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r s hrs
      induction r using Fin.lastCases with
      | last =>
        induction s using Fin.lastCases with
        | last => exact absurd rfl hrs
        | cast s₀ =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact (hT_new_disj_XF.mono_right Finset.subset_union_right).mono_right (by
            dsimp [F_last, jL]; rw [prefixUnion_last]
            exact Finset.subset_biUnion_of_mem T (Finset.mem_univ s₀))
      | cast r₀ =>
        induction s using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact ((hT_new_disj_XF.mono_right Finset.subset_union_right).mono_right (by
            dsimp [F_last, jL]; rw [prefixUnion_last]
            exact Finset.subset_biUnion_of_mem T (Finset.mem_univ r₀))).symm
        | cast s₀ =>
          simp only [Fin.snoc_castSucc]
          exact hTpair (fun h ↦ hrs (congrArg Fin.castSucc h))
    · intro r
      induction r using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact ⟨hT₀_ne.map, induce_map_subtype_connected G U_last T₀ hT₀_conn,
          hT_new_disj_XF.mono_right Finset.subset_union_left, by simpa [T_new] using hT₀_card⟩
      | cast r₀ => rw [Fin.snoc_castSucc]; exact hTprop r₀
    · intro s
      induction s using Fin.lastCases with
      | last =>
        dsimp only; rw [Fin.snoc_last, Fin.snoc_last, prefixUnion_snoc_last]
        exact ⟨hXFnD_new, hXFnU_new, hDU_new, hpart_new, hD_new_cut, hD_new_Y, hU_new_card,
          hU_new_cheeg, hact_new⟩
      | cast s₀ =>
        dsimp only; rw [Fin.snoc_castSucc, Fin.snoc_castSucc, prefixUnion_snoc_castSucc]
        exact hSprop s₀
    · intro r
      induction r using Fin.lastCases with
      | last =>
        have hsucc : (Fin.last j : Fin (j + 1)).succ = Fin.last (j + 1) := rfl
        rw [hsucc, Fin.snoc_last, Fin.snoc_castSucc]; exact hDD_new
      | cast r₀ => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hDstep r₀
    · intro r
      induction r using Fin.lastCases with
      | last =>
        have hsucc : (Fin.last j : Fin (j + 1)).succ = Fin.last (j + 1) := rfl
        rw [hsucc, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]; exact hU_new_sub
      | cast r₀ =>
        rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hUstep r₀
    · intro r
      induction r using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact ⟨hT_new_sub, hT_new_hit_true, hT_new_hit_false⟩
      | cast r₀ => simp only [Fin.snoc_castSucc]; exact hThit r₀

/-- **Scale Recursive Partition Claim**: for every
`ε ∈ (0, 1]`, `c ∈ (0, 1 / 32]`, `ξ ∈ (0, 1 / 2048]`, and `ζ ∈ (0, ε]`, there exist `C > 0` and
`d₃ ≥ 3` such that for any finite simple graph `G` on `n` vertices with `G.maxDegree ≤ d`
(`d ≥ d₃`) and `G.edgeIsoperimetric ≥ ε * d`, scale `2 ≤ ℓ ≤ n / (2 * d)`, stable branch family
`A, Q : Fin m → Finset V` (`m ≥ 1`), and `k` satisfying `k * C * ℓ ≤ ε * ζ * n / 32`:
(i) when `n * Real.log d ≤ d * ℓ ^ 2`, there exist pairwise disjoint nonempty connected sets
    `T : Fin k → Finset V` of size at most `C * ℓ` disjoint from `⋃ i, A i` and nested remainder
    partitions `(⋃ i, A i ∪ prefixUnion k T s) ⊔ D s ⊔ U s = univ` (`D_s` monotone,
    `U_s ⊆ U_{s-1} \ T_s`, `T_s ⊆ U_{s-1}`, at least `(15 / 16) * m` active indices at every
    stage) such that each `T_r` meets `Q_i ∩ U_r` for every `U_r`-active index `i`; and
(ii) when `n ≤ d * ℓ ^ 2`, there exist `T, D, U` with the same partition, monotonicity, and
    expansion properties such that each `T_r` meets `Q_i ∩ U_r` for at least `3 / 4` of the
    `U_r`-active indices `i`. -/
theorem scale_recursive_partition {ε c ξ ζ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 32) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1 / 2048)
    (hζ0 : 0 < ζ) (hζ1 : ζ ≤ ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₃ : ℕ, 3 ≤ d₃ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj] {d ℓ m k : ℕ},
        d₃ ≤ d → G.maxDegree ≤ d → ε * (d : ℝ) ≤ G.edgeIsoperimetric →
        2 ≤ ℓ → (ℓ : ℝ) ≤ (Fintype.card V : ℝ) / (2 * (d : ℝ)) →
        1 ≤ m → ∀ (A Q : Fin m → Finset V),
        (∀ i, Q i ⊆ G.vertexBoundaryFinset (A i) \ (Finset.univ.biUnion A)) →
        ((Finset.univ.biUnion A).card : ℝ) ≤ ε * ζ * (Fintype.card V : ℝ) / 32 →
        ξ * (Fintype.card V : ℝ) / (ℓ : ℝ) ≤ (m : ℝ) →
        (m : ℝ) ≤ 4 * ξ * (Fintype.card V : ℝ) / (ℓ : ℝ) →
        (∀ Z : Finset V, (Z.card : ℝ) ≤ ζ * (Fintype.card V : ℝ) →
          (((Finset.univ : Finset (Fin m)).filter fun i ↦
            (((Q i \ Z).card : ℝ) < c * (d : ℝ) * (ℓ : ℝ))).card : ℝ) < (m : ℝ) / 16) →
        (k : ℝ) * C * (ℓ : ℝ) ≤ ε * ζ * (Fintype.card V : ℝ) / 32 →
          (((Fintype.card V : ℝ) * Real.log (d : ℝ) ≤ (d : ℝ) * (ℓ : ℝ) ^ 2 →
            ∃ (T : Fin k → Finset V) (D U : Fin (k + 1) → Finset V),
              Pairwise (fun r s ↦ Disjoint (T r) (T s)) ∧
              (∀ r : Fin k, (T r).Nonempty ∧ (G.induce (T r : Set V)).Connected ∧
                Disjoint (T r) (Finset.univ.biUnion A) ∧ ((T r).card : ℝ) ≤ C * (ℓ : ℝ)) ∧
              (∀ s : Fin (k + 1),
                let F := prefixUnion k T s
                Disjoint (Finset.univ.biUnion A ∪ F) (D s) ∧
                Disjoint (Finset.univ.biUnion A ∪ F) (U s) ∧
                Disjoint (D s) (U s) ∧
                (Finset.univ.biUnion A ∪ F) ∪ D s ∪ U s = Finset.univ ∧
                (G.cutEdgeCount (D s) (U s) : ℝ) ≤
                  (ε * (d : ℝ) / 4) * ((D s).card : ℝ) ∧
                ((D s).card : ℝ) ≤
                  4 * ((Finset.univ.biUnion A ∪ F).card : ℝ) / (3 * ε) ∧
                (Fintype.card V : ℝ) / 2 ≤ ((U s).card : ℝ) ∧
                ε * (d : ℝ) / 4 ≤ (G.induce (U s : Set V)).edgeIsoperimetric ∧
                15 * (m : ℝ) / 16 ≤
                  (((Finset.univ : Finset (Fin m)).filter fun i ↦
                    c * (d : ℝ) * (ℓ : ℝ) ≤ ((Q i ∩ U s).card : ℝ)).card : ℝ)) ∧
              (∀ r : Fin k, D r.castSucc ⊆ D r.succ) ∧
              (∀ r : Fin k, U r.succ ⊆ U r.castSucc \ T r) ∧
              (∀ r : Fin k, T r ⊆ U r.castSucc ∧
                ∀ i : Fin m,
                  c * (d : ℝ) * (ℓ : ℝ) ≤ ((Q i ∩ U r.castSucc).card : ℝ) →
                  ¬ Disjoint (T r) (Q i ∩ U r.castSucc))) ∧
          ((Fintype.card V : ℝ) ≤ (d : ℝ) * (ℓ : ℝ) ^ 2 →
            ∃ (T : Fin k → Finset V) (D U : Fin (k + 1) → Finset V),
              Pairwise (fun r s ↦ Disjoint (T r) (T s)) ∧
              (∀ r : Fin k, (T r).Nonempty ∧ (G.induce (T r : Set V)).Connected ∧
                Disjoint (T r) (Finset.univ.biUnion A) ∧ ((T r).card : ℝ) ≤ C * (ℓ : ℝ)) ∧
              (∀ s : Fin (k + 1),
                let F := prefixUnion k T s
                Disjoint (Finset.univ.biUnion A ∪ F) (D s) ∧
                Disjoint (Finset.univ.biUnion A ∪ F) (U s) ∧
                Disjoint (D s) (U s) ∧
                (Finset.univ.biUnion A ∪ F) ∪ D s ∪ U s = Finset.univ ∧
                (G.cutEdgeCount (D s) (U s) : ℝ) ≤
                  (ε * (d : ℝ) / 4) * ((D s).card : ℝ) ∧
                ((D s).card : ℝ) ≤
                  4 * ((Finset.univ.biUnion A ∪ F).card : ℝ) / (3 * ε) ∧
                (Fintype.card V : ℝ) / 2 ≤ ((U s).card : ℝ) ∧
                ε * (d : ℝ) / 4 ≤ (G.induce (U s : Set V)).edgeIsoperimetric ∧
                15 * (m : ℝ) / 16 ≤
                  (((Finset.univ : Finset (Fin m)).filter fun i ↦
                    c * (d : ℝ) * (ℓ : ℝ) ≤ ((Q i ∩ U s).card : ℝ)).card : ℝ)) ∧
              (∀ r : Fin k, D r.castSucc ⊆ D r.succ) ∧
              (∀ r : Fin k, U r.succ ⊆ U r.castSucc \ T r) ∧
              (∀ r : Fin k, T r ⊆ U r.castSucc ∧
                (3 : ℝ) / 4 *
                    (((Finset.univ : Finset (Fin m)).filter fun i ↦
                      c * (d : ℝ) * (ℓ : ℝ) ≤ ((Q i ∩ U r.castSucc).card : ℝ)).card : ℝ) ≤
                  (((Finset.univ : Finset (Fin m)).filter fun i ↦
                    c * (d : ℝ) * (ℓ : ℝ) ≤ ((Q i ∩ U r.castSucc).card : ℝ) ∧
                      ¬ Disjoint (T r) (Q i ∩ U r.castSucc)).card : ℝ)))) := by
  let α : ℝ := ε / 4
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 / 2 := by dsimp [α]; linarith
  obtain ⟨C, hC0, hSH_ξ⟩ := exists_connected_hitting_at_scale hα0 hα1 hc0 hc1
  obtain ⟨d₃, hd₃3, hSH⟩ := hSH_ξ hξ0 hξ1
  refine ⟨C, hC0, d₃, hd₃3, ?_⟩
  intro V _ _ G _ d ℓ m k hd_ge_d₃ hmax hcheeg hℓ2 hℓn hm1 A Q hAQ hX hm_lower hm_upper hZ_stab
    hk_bound
  let n : ℕ := Fintype.card V
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hmax_real : (G.maxDegree : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hmax
  have hHitBase : ∀ (fullHit : Bool),
      (if fullHit = true then (n : ℝ) * Real.log (d : ℝ) ≤ (d : ℝ) * (ℓ : ℝ) ^ 2
        else (n : ℝ) ≤ (d : ℝ) * (ℓ : ℝ) ^ 2) →
      ∀ (U : Finset V), (n : ℝ) / 2 ≤ (U.card : ℝ) →
        ε * (d : ℝ) / 4 ≤ (G.induce (U : Set V)).edgeIsoperimetric →
        ∀ {q : ℕ}, 1 ≤ q →
        15 * ξ * (n : ℝ) / (16 * (ℓ : ℝ)) ≤ (q : ℝ) →
        (q : ℝ) ≤ 4 * ξ * (n : ℝ) / (ℓ : ℝ) →
        ∀ (W : Fin q → Finset (U : Set V)),
        (∀ r, c * (d : ℝ) * (ℓ : ℝ) ≤ ((W r).card : ℝ)) →
        ∃ T₀ : Finset (U : Set V),
          T₀.Nonempty ∧ ((G.induce (U : Set V)).induce (T₀ : Set (U : Set V))).Connected ∧
          (T₀.card : ℝ) ≤ C * (ℓ : ℝ) ∧
          ((fullHit = true → ∀ r, ¬ Disjoint T₀ (W r)) ∧
          (fullHit = false → (3 : ℝ) / 4 * (q : ℝ) ≤
            (((Finset.univ : Finset (Fin q)).filter fun r ↦ ¬ Disjoint T₀ (W r)).card : ℝ))) := by
    intro fullHit hcond U hU_card hU_cheeg q hq1 hq_low hq_high W hW
    let H := G.induce (U : Set V)
    have hH_max : H.maxDegree ≤ d := (maxDegree_induce_le G U).trans hmax
    have hUn_low : (n : ℝ) / 2 ≤ (Fintype.card (U : Set V) : ℝ) := by simpa using hU_card
    have hUn_high : Fintype.card (U : Set V) ≤ n := by simpa using Finset.card_le_univ U
    have hH_cheeg : α * (d : ℝ) ≤ H.edgeIsoperimetric := by
      convert hU_cheeg using 1; dsimp [α]; ring
    obtain ⟨⟨T₁, hT₁_ne, hT₁_conn, hT₁_hit, hT₁_card⟩,
        ⟨T₂, hT₂_ne, hT₂_conn, hT₂_hit, hT₂_card⟩⟩ :=
      hSH H hd_ge_d₃ hℓ2 hℓn hUn_low hUn_high hH_max hH_cheeg hq1 hq_low hq_high W hW
    cases fullHit
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcond
      have hT₂_C : (T₂.card : ℝ) ≤ C * (ℓ : ℝ) := by
        refine hT₂_card.trans ((div_le_iff₀ (by positivity)).mpr ?_)
        have h1 : C * (n : ℝ) ≤ C * ((d : ℝ) * (ℓ : ℝ) ^ 2) := by gcongr
        exact h1.trans_eq (by ring)
      exact ⟨T₂, hT₂_ne, hT₂_conn, hT₂_C, fun h ↦ absurd h (by decide), fun _ ↦ hT₂_hit⟩
    · simp only [↓reduceIte] at hcond
      have hT₁_C : (T₁.card : ℝ) ≤ C * (ℓ : ℝ) := by
        refine hT₁_card.trans ((div_le_iff₀ (by positivity)).mpr ?_)
        have h1 : C * ((n : ℝ) * Real.log (d : ℝ)) ≤ C * ((d : ℝ) * (ℓ : ℝ) ^ 2) := by gcongr
        rw [mul_assoc]; exact h1.trans_eq (by ring)
      exact ⟨T₁, hT₁_ne, hT₁_conn, hT₁_C, fun _ ↦ hT₁_hit, fun h ↦ absurd h (by decide)⟩
  constructor
  · intro hlog_le
    obtain ⟨T, D, U, hTpair, hTprop, hSprop, hDstep, hUstep, hThit⟩ :=
      scale_recursive_partition_aux G hε0 hε1 hd_pos hC0 hζ0 hζ1 hmax_real hcheeg hℓ2 hℓn hm1 A Q
        hAQ hX hm_lower hm_upper hZ_stab true (hHitBase true hlog_le) hk_bound k le_rfl
    exact ⟨T, D, U, hTpair, hTprop, hSprop, hDstep, hUstep,
      fun r ↦ ⟨(hThit r).1, (hThit r).2.1 rfl⟩⟩
  · intro hlin_le
    obtain ⟨T, D, U, hTpair, hTprop, hSprop, hDstep, hUstep, hThit⟩ :=
      scale_recursive_partition_aux G hε0 hε1 hd_pos hC0 hζ0 hζ1 hmax_real hcheeg hℓ2 hℓn hm1 A Q
        hAQ hX hm_lower hm_upper hZ_stab false (hHitBase false hlin_le) hk_bound k le_rfl
    exact ⟨T, D, U, hTpair, hTprop, hSprop, hDstep, hUstep,
      fun r ↦ ⟨(hThit r).1, (hThit r).2.2 rfl⟩⟩

/-- **Scale Minor Lemma**: for every `ε ∈ (0, 1]`, there exist `b > 0` and
an integer `d₀ ≥ 3` such that for every finite simple graph `G` on `n` vertices with maximum degree
at most `d ≥ d₀` and edge-isoperimetric constant at least `ε * d`, and every integer
`2 ≤ ℓ ≤ n / (2 * d)`:
(i) if `n * Real.log d ≤ d * ℓ ^ 2`, then `b * n / ℓ ≤ G.hadwigerNumber`; and
(ii) if `n ≤ d * ℓ ^ 2`, then `G` admits a nonempty finite minor `H` of average degree at least
    `b * n / ℓ`. -/
theorem minor_at_scale {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ b : ℝ, 0 < b ∧ ∃ d₀ : ℕ, 3 ≤ d₀ ∧
      ∀ {V : Type*} [Fintype V]
        (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
        d₀ ≤ d → G.maxDegree ≤ d → ε * (d : ℝ) ≤ G.edgeIsoperimetric →
        ∀ {ℓ : ℕ}, 2 ≤ ℓ → (ℓ : ℝ) ≤ (Fintype.card V : ℝ) / (2 * (d : ℝ)) →
          (((Fintype.card V : ℝ) * Real.log (d : ℝ) ≤ (d : ℝ) * (ℓ : ℝ) ^ 2 →
            b * (Fintype.card V : ℝ) / (ℓ : ℝ) ≤ (G.hadwigerNumber : ℝ)) ∧
          ((Fintype.card V : ℝ) ≤ (d : ℝ) * (ℓ : ℝ) ^ 2 →
            ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
              (H : SimpleGraph W) (_ : DecidableRel H.Adj),
              Nonempty W ∧ SimpleGraph.IsMinor H G ∧
              b * (Fintype.card V : ℝ) / (ℓ : ℝ) ≤
                2 * (H.edgeFinset.card : ℝ) / (Fintype.card W : ℝ))) := by
  obtain ⟨c, ξ, ζ, hc0, hξ0, hζ0, hc1, hξ1, hζ1, d₂, hd₂4, hSB⟩ :=
    exists_stable_connected_branches hε0 hε1
  obtain ⟨C, hC0, d₃, hd₃3, hSRP⟩ :=
    scale_recursive_partition hε0 hε1 hc0 hc1 hξ0 hξ1 hζ0 hζ1
  let η : ℝ := min (1 / 16) (ε * ζ / (128 * ξ * C))
  have hη0 : 0 < η := by positivity
  have hη_16 : η ≤ 1 / 16 := min_le_left _ _
  have hη_bound : 4 * η * ξ * C ≤ ε * ζ / 32 := by
    have h1 : η ≤ ε * ζ / (128 * ξ * C) := min_le_right _ _
    have h2 : 4 * η * ξ * C ≤ 4 * (ε * ζ / (128 * ξ * C)) * ξ * C := by gcongr
    have h3 : 4 * (ε * ζ / (128 * ξ * C)) * ξ * C = ε * ζ / 32 := by
      field_simp [hξ0.ne', hC0.ne']; norm_num
    linarith
  obtain ⟨d_eta, hd_eta⟩ := exists_nat_ge (1 / (η * ξ))
  let d₀ : ℕ := max (max 3 d₂) (max d₃ d_eta)
  have hd₀3 : 3 ≤ d₀ := le_trans (le_max_left 3 d₂) (le_max_left _ _)
  have hd₀_d₂ : d₂ ≤ d₀ := le_trans (le_max_right 3 d₂) (le_max_left _ _)
  have hd₀_d₃ : d₃ ≤ d₀ := le_trans (le_max_left d₃ d_eta) (le_max_right _ _)
  have hd₀_eta : 1 ≤ η * ξ * (d₀ : ℝ) :=
    (div_le_iff₀ (by positivity : 0 < η * ξ)).mp (hd_eta.trans (Nat.cast_le.mpr
      (le_trans (le_max_right d₃ d_eta) (le_max_right _ _)))) |>.trans_eq (mul_comm _ _)
  let b : ℝ := 45 * η * ξ / 128
  refine ⟨b, by positivity, d₀, hd₀3, ?_⟩
  intro V _ G _ d hd0 hmax hcheeg ℓ hℓ2 hℓn
  classical
  let n : ℕ := Fintype.card V
  have hd_ge_d₂ : (d₂ : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (hd₀_d₂.trans hd0)
  have hd_ge_d₃ : d₃ ≤ d := hd₀_d₃.trans hd0
  have hmax_real : (G.maxDegree : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hmax
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 : (ℓ : ℝ) * (2 * (d : ℝ)) ≤ (n : ℝ) := (le_div_iff₀ (by positivity)).mp hℓn
    nlinarith
  have hd_eta : 1 ≤ η * ξ * (d : ℝ) :=
    hd₀_eta.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd0) (by positivity))
  obtain ⟨m, hm1, A, Q, hApair, hAconn, hm_lower, hm_upper, hX_upper, hAQ, hZ_stab⟩ :=
    hSB G hmax_real hcheeg hd_ge_d₂ hℓ2 hℓn
  let X : Finset V := Finset.univ.biUnion A
  let k : ℕ := Nat.floor (η * (m : ℝ))
  have hηm_ge2 : 2 ≤ η * (m : ℝ) := by
    have h2d_nℓ : 2 * (d : ℝ) ≤ (n : ℝ) / (ℓ : ℝ) := by
      rw [le_div_iff₀ hℓ_pos]
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))).mp hℓn]
    have hm_2d : 2 * (d : ℝ) * ξ ≤ (m : ℝ) := by
      have h1 : ξ * (2 * (d : ℝ)) ≤ ξ * ((n : ℝ) / (ℓ : ℝ)) := by gcongr
      linarith [show ξ * ((n : ℝ) / (ℓ : ℝ)) = ξ * (n : ℝ) / (ℓ : ℝ) by ring]
    have h3 : η * (2 * (d : ℝ) * ξ) ≤ η * (m : ℝ) := by gcongr
    linarith [show η * (2 * (d : ℝ) * ξ) = 2 * (η * ξ * (d : ℝ)) by ring]
  have hk_le : (k : ℝ) ≤ η * (m : ℝ) := Nat.floor_le (by positivity)
  have hk_ge : η * (m : ℝ) / 2 ≤ (k : ℝ) := by linarith [Nat.lt_floor_add_one (η * (m : ℝ))]
  have hk1 : 1 ≤ k := Nat.cast_pos.mp (by linarith : (0 : ℝ) < (k : ℝ))
  have hk_m16 : (k : ℝ) ≤ (m : ℝ) / 16 := by
    have h1 : η * (m : ℝ) ≤ (1 / 16) * (m : ℝ) := by gcongr
    linarith
  have hk_bound : (k : ℝ) * C * (ℓ : ℝ) ≤ ε * ζ * (n : ℝ) / 32 := by
    calc
      (k : ℝ) * C * (ℓ : ℝ) ≤ (η * (m : ℝ)) * C * (ℓ : ℝ) := by gcongr
      _ ≤ (η * (4 * ξ * (n : ℝ) / (ℓ : ℝ))) * C * (ℓ : ℝ) := by gcongr
      _ = (4 * η * ξ * C) * (n : ℝ) := by field_simp [hℓ_pos.ne']
      _ ≤ (ε * ζ / 32) * (n : ℝ) := by gcongr
      _ = ε * ζ * (n : ℝ) / 32 := by ring
  have hAQ_sub : ∀ i, Q i ⊆ G.vertexBoundaryFinset (A i) \ X := fun i ↦ (hAQ i).2.1
  have hbn_le_k : b * (n : ℝ) / (ℓ : ℝ) ≤ (k : ℝ) := by
    calc
      b * (n : ℝ) / (ℓ : ℝ) = (45 / 64) * (η * (ξ * (n : ℝ) / (ℓ : ℝ)) / 2) := by
        dsimp [b]; ring
      _ ≤ (45 / 64) * (η * (m : ℝ) / 2) := by gcongr
      _ ≤ 1 * (k : ℝ) := by gcongr; norm_num
      _ = (k : ℝ) := one_mul (k : ℝ)
  obtain ⟨hSRP_i, hSRP_ii⟩ :=
    hSRP G hd_ge_d₃ hmax hcheeg hℓ2 hℓn hm1 A Q hAQ_sub hX_upper hm_lower hm_upper hZ_stab
      hk_bound
  constructor
  · intro hlog_le
    obtain ⟨T, _, U, hTpair, hTprop, hSprop, _, hUstep, hThit⟩ := hSRP_i hlog_le
    have hUanti : ∀ r s : Fin (k + 1), r ≤ s → U s ⊆ U r :=
      fin_antitone_subset U fun r ↦ (hUstep r).trans Finset.sdiff_subset
    let U_k : Finset V := U (Fin.last k)
    let I_k := Finset.univ.filter fun i : Fin m ↦ c * (d : ℝ) * (ℓ : ℝ) ≤ ((Q i ∩ U_k).card : ℝ)
    have hIk_ge : 15 * (m : ℝ) / 16 ≤ (I_k.card : ℝ) := (hSprop (Fin.last k)).2.2.2.2.2.2.2.2
    have hk_le_Ik : k ≤ I_k.card := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      exact_mod_cast (by linarith : (k : ℝ) ≤ (I_k.card : ℝ))
    obtain ⟨I'_k, hI'_sub, hI'_card⟩ := Finset.exists_subset_card_eq hk_le_Ik
    let e_k : Fin k ≃ I'_k := (Fintype.equivFinOfCardEq (by simp [hI'_card])).symm
    let idx : Fin k → Fin m := fun r ↦ (e_k r).1
    have hidx_inj : Function.Injective idx := fun r s h ↦ e_k.injective (Subtype.ext h)
    have hidx_act : ∀ r : Fin k, c * (d : ℝ) * (ℓ : ℝ) ≤ ((Q (idx r) ∩ U_k).card : ℝ) :=
      fun r ↦ (Finset.mem_filter.mp (hI'_sub (e_k r).2)).2
    have h_edge : ∀ j r : Fin k, ∃ y ∈ T j, ∃ x ∈ A (idx r), G.Adj y x := by
      intro j r
      have hU_sub : U_k ⊆ U j.castSucc :=
        hUanti j.castSucc (Fin.last k)
          (Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_castSucc, Fin.val_last]; omega))
      have hQ_card : c * (d : ℝ) * (ℓ : ℝ) ≤ ((Q (idx r) ∩ U j.castSucc).card : ℝ) :=
        (hidx_act r).trans
          (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_left hU_sub)))
      obtain ⟨y, hyT, hyQ⟩ := Finset.not_disjoint_iff.mp ((hThit j).2 (idx r) hQ_card)
      obtain ⟨_, x, hxA, hxy⟩ := G.mem_vertexBoundaryFinset_iff.mp
        (Finset.mem_sdiff.mp (hAQ_sub (idx r) (Finset.mem_inter.mp hyQ).1)).1
      exact ⟨y, hyT, x, hxA, G.adj_symm hxy⟩
    let B : Fin k → Set V := fun j ↦ ((A (idx j) ∪ T j : Finset V) : Set V)
    have hB_model : SimpleGraph.IsMinorModel (SimpleGraph.completeGraph (Fin k)) G B := by
      rw [SimpleGraph.isMinorModel_iff]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j r hjr ↦ ?_, fun {j r} hjr ↦ ?_⟩
      · obtain ⟨x, hxA⟩ := (hAconn (idx j)).1
        exact ⟨x, Finset.mem_coe.mpr (Finset.mem_union_left (T j) hxA)⟩
      · obtain ⟨y, hyT, x, hxA, hyx⟩ := h_edge j j
        exact G.connected_union_of_edge (hAconn (idx j)).2 (hTprop j).2.1
          ⟨x, hxA, y, hyT, G.adj_symm hyx⟩
      · dsimp only [B]; rw [Finset.disjoint_coe]
        exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨hApair (hidx_inj.ne hjr),
            (hTprop r).2.2.1.symm.mono_left
              (Finset.subset_biUnion_of_mem A (Finset.mem_univ (idx j)))⟩,
           Finset.disjoint_union_right.mpr ⟨(hTprop j).2.2.1.mono_right
            (Finset.subset_biUnion_of_mem A (Finset.mem_univ (idx r))), hTpair hjr⟩⟩
      · obtain ⟨y, hyT, x, hxA, hyx⟩ := h_edge j r
        exact ⟨y, Finset.mem_coe.mpr (Finset.mem_union_right (A (idx j)) hyT),
          x, Finset.mem_coe.mpr (Finset.mem_union_left (T r) hxA), hyx⟩
    have hminor : G.HasCliqueMinor k := (G.hasCliqueMinor_iff k).mpr
      ((SimpleGraph.isMinor_iff (SimpleGraph.completeGraph (Fin k)) G).mpr ⟨B, hB_model⟩)
    exact hbn_le_k.trans hminor.real_le_hadwigerNumber
  · intro hlin_le
    obtain ⟨T, _, U, hTpair, hTprop, hSprop, _, _, hThit⟩ := hSRP_ii hlin_le
    let W := Fin m ⊕ Fin k
    let adj : W → W → Prop
      | Sum.inl i, Sum.inr j => ∃ x ∈ A i, ∃ y ∈ T j, G.Adj x y
      | Sum.inr j, Sum.inl i => ∃ x ∈ A i, ∃ y ∈ T j, G.Adj x y
      | _, _ => False
    have hadj_dec : DecidableRel adj := by
      rintro (i | j) (i' | j') <;> dsimp [adj] <;> exact inferInstance
    let H : SimpleGraph W :=
      { Adj := adj
        symm := ⟨fun u v h ↦ by rcases u with i | j <;> rcases v with i' | j' <;> exact h⟩
        loopless := ⟨fun u h ↦ by rcases u with i | j <;> exact h⟩ }
    let _ : DecidableRel H.Adj := hadj_dec
    have hneW : Nonempty W := ⟨Sum.inl ⟨0, hm1⟩⟩
    let B : W → Set V
      | Sum.inl i => (A i : Set V)
      | Sum.inr j => (T j : Set V)
    have hB_model : SimpleGraph.IsMinorModel H G B := by
      rw [SimpleGraph.isMinorModel_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro (i | j)
        · exact (hAconn i).1
        · exact (hTprop j).1
      · rintro (i | j)
        · exact (hAconn i).2
        · exact (hTprop j).2.1
      · rintro (i₁ | j₁) (i₂ | j₂) hne
        · dsimp only [B]; rw [Finset.disjoint_coe]; exact hApair (fun h ↦ hne (congrArg Sum.inl h))
        · dsimp only [B]; rw [Finset.disjoint_coe]
          exact (hTprop j₂).2.2.1.symm.mono_left
            (Finset.subset_biUnion_of_mem A (Finset.mem_univ i₁))
        · dsimp only [B]; rw [Finset.disjoint_coe]
          exact (hTprop j₁).2.2.1.mono_right (Finset.subset_biUnion_of_mem A (Finset.mem_univ i₂))
        · dsimp only [B]; rw [Finset.disjoint_coe]; exact hTpair (fun h ↦ hne (congrArg Sum.inr h))
      · rintro (i₁ | j₁) (i₂ | j₂) hadj
        · exact False.elim hadj
        · obtain ⟨x, hx, y, hy, hxy⟩ := hadj; exact ⟨x, hx, y, hy, hxy⟩
        · obtain ⟨x, hx, y, hy, hxy⟩ := hadj; exact ⟨y, hy, x, hx, G.adj_symm hxy⟩
        · exact False.elim hadj
    have hminor : SimpleGraph.IsMinor H G := (SimpleGraph.isMinor_iff H G).mpr ⟨B, hB_model⟩
    let E_pairs := Finset.univ.filter fun p : Fin m × Fin k ↦ H.Adj (Sum.inl p.1) (Sum.inr p.2)
    have hE_le : E_pairs.card ≤ H.edgeFinset.card := by
      refine Finset.card_le_card_of_injOn (fun p : Fin m × Fin k ↦ s(Sum.inl p.1, Sum.inr p.2))
        (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_)
      · rw [Finset.mem_coe, H.mem_edgeFinset]; exact (Finset.mem_filter.mp hp).2
      · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
        · cases h1
    have hE_sum : E_pairs.card =
        ∑ j : Fin k, (Finset.univ.filter fun i : Fin m ↦ H.Adj (Sum.inl i) (Sum.inr j)).card := by
      dsimp [E_pairs]; rw [Finset.card_filter, Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.card_filter]
    have hE_ge : 45 * (k : ℝ) * (m : ℝ) / 64 ≤ (H.edgeFinset.card : ℝ) := by
      have hterm : ∀ j : Fin k, 45 * (m : ℝ) / 64 ≤
          ((Finset.univ.filter fun i : Fin m ↦ H.Adj (Sum.inl i) (Sum.inr j)).card : ℝ) := by
        intro j
        have hact_j : 15 * (m : ℝ) / 16 ≤
            (((Finset.univ : Finset (Fin m)).filter fun i ↦
              c * (d : ℝ) * (ℓ : ℝ) ≤ ((Q i ∩ U j.castSucc).card : ℝ)).card : ℝ) :=
          (hSprop j.castSucc).2.2.2.2.2.2.2.2
        have hhit_j := (hThit j).2
        have hsub_adj :
            ((Finset.univ : Finset (Fin m)).filter fun i ↦
              c * (d : ℝ) * (ℓ : ℝ) ≤ ((Q i ∩ U j.castSucc).card : ℝ) ∧
                ¬ Disjoint (T j) (Q i ∩ U j.castSucc)).card ≤
              (Finset.univ.filter fun i : Fin m ↦ H.Adj (Sum.inl i) (Sum.inr j)).card := by
          refine Finset.card_le_card fun i hi ↦ ?_
          obtain ⟨y, hyT, hyQ⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2.2
          obtain ⟨_, x, hxA, hxy⟩ := G.mem_vertexBoundaryFinset_iff.mp
            (Finset.mem_sdiff.mp (hAQ_sub i (Finset.mem_inter.mp hyQ).1)).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨x, hxA, y, hyT, hxy⟩⟩
        calc
          45 * (m : ℝ) / 64 = (3 / 4) * (15 * (m : ℝ) / 16) := by ring
          _ ≤ (3 : ℝ) / 4 *
              (((Finset.univ : Finset (Fin m)).filter fun i ↦
                c * (d : ℝ) * (ℓ : ℝ) ≤ ((Q i ∩ U j.castSucc).card : ℝ)).card : ℝ) := by gcongr
          _ ≤ (((Finset.univ : Finset (Fin m)).filter fun i ↦
                c * (d : ℝ) * (ℓ : ℝ) ≤ ((Q i ∩ U j.castSucc).card : ℝ) ∧
                  ¬ Disjoint (T j) (Q i ∩ U j.castSucc)).card : ℝ) := hhit_j
          _ ≤ ((Finset.univ.filter fun i : Fin m ↦ H.Adj (Sum.inl i) (Sum.inr j)).card : ℝ) :=
              Nat.cast_le.mpr hsub_adj
      have hcast : (E_pairs.card : ℝ) = ∑ j : Fin k,
          ((Finset.univ.filter fun i : Fin m ↦ H.Adj (Sum.inl i) (Sum.inr j)).card : ℝ) := by
        exact_mod_cast hE_sum
      have hsum_real : 45 * (k : ℝ) * (m : ℝ) / 64 ≤ (E_pairs.card : ℝ) := by
        rw [hcast]
        calc
          45 * (k : ℝ) * (m : ℝ) / 64 = ∑ _j : Fin k, (45 * (m : ℝ) / 64) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ ∑ j : Fin k,
              ((Finset.univ.filter fun i : Fin m ↦ H.Adj (Sum.inl i) (Sum.inr j)).card : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
      exact hsum_real.trans (Nat.cast_le.mpr hE_le)
    have hW_card : (Fintype.card W : ℝ) ≤ 2 * (m : ℝ) := by
      have h1 : Fintype.card W = m + k := by simp [W]
      rw [h1]; push_cast; linarith
    have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) := by
      have h1 : Fintype.card W = m + k := by simp [W]
      rw [h1]; positivity
    have havg : b * (n : ℝ) / (ℓ : ℝ) ≤
        2 * (H.edgeFinset.card : ℝ) / (Fintype.card W : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      calc
        b * (n : ℝ) / (ℓ : ℝ) = (45 * η / 128) * (ξ * (n : ℝ) / (ℓ : ℝ)) := by
          dsimp [b]; ring
        _ ≤ (45 * η / 128) * (m : ℝ) := by gcongr
        _ = (45 / 64) * (η * (m : ℝ) / 2) := by ring
        _ ≤ (45 / 64) * (k : ℝ) := by gcongr
        _ = 2 * (45 * (k : ℝ) * (m : ℝ) / 64) / (2 * (m : ℝ)) := by field_simp [hm_pos.ne']
        _ ≤ 2 * (H.edgeFinset.card : ℝ) / (Fintype.card W : ℝ) := by gcongr
    exact ⟨W, inferInstance, inferInstance, H, inferInstance, hneW, hminor, havg⟩

end Papers.arxiv_2609_15414
