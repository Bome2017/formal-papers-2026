module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Radu Curticapean, Petteri
   Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang, "Beyond Bilinear Complexity: What
   Works and What Breaks with Many Modes?", arXiv:2602.11975, https://arxiv.org/abs/2602.11975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11975.StrassenRankCircuit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperclique tensors and submultiplicativity lower bounds (`thm:hyperclique-submult`)

This module formalizes:

* `hypercliqueTensor`: the `(h, k)`-hyperclique tensor `H^N_{h, k}` on `k.choose h` modes
  (`main.tex:1214-1217`).
* `NonUniformHypercliqueConjecture`: the explicit non-uniform algebraic `(h, k)`-hyperclique
  conjecture as a `Prop` hypothesis (`main.tex:1213-1219`).
* `hypercliqueIncidenceGraph`: the bipartite incidence graph `I_{m-1, m}` (`K_{m, m}` minus a
  perfect matching) and its decomposition into `m - 1` matchings (`main.tex:1232-1250`).
* `isProjection_hypercliqueTensor_incidence`: `H^N_{m-1, m} ⪯_proj T_{I_{m-1, m}, N}`.
* `thm_hyperclique_submult`: Theorem 1.4 (`main.tex:308-311, 1221-1375`) — for every even `d ≥ 8`,
  the non-uniform `(d/2 - 1, d/2)`-hyperclique conjecture rules out submultiplicativity of circuit
  complexity on `d`-mode tensors.
-/

public section

namespace Papers.arxiv_2602_11975

open Finset MvPolynomial

/-! ### The `(h, k)`-hyperclique tensor and conjecture -/

/-- Modes of the `(h, k)`-hyperclique tensor: all `h`-element subsets of `Fin k`. -/
abbrev HypercliqueMode (h k : ℕ) : Type :=
  {S : Finset (Fin k) // S.card = h}

/-- The `(h, k)`-hyperclique tensor `H^N_{h, k}` over `F` (`main.tex:1214-1217`):
`H^N_{h, k} = ∑_{f : Fin k → Fin N} ∏_{S ∈ ([k] choose h)} x^{(S)}_{f|_S}`. -/
@[expose] noncomputable def hypercliqueTensor (F : Type*) [CommSemiring F] (h k N : ℕ) :
    Tensor F (fun S : HypercliqueMode h k => S.1 → Fin N) := by
  classical
  exact fun a => if ∃ f : Fin k → Fin N, ∀ (S : HypercliqueMode h k) (u : S.1), a S u = f u.1
    then 1 else 0

/-- Polynomial expansion of `H^N_{h, k}` when `1 ≤ h ≤ k`. -/
theorem toMvPolynomial_hypercliqueTensor (F : Type*) [CommSemiring F] {h k : ℕ}
    (hh : 1 ≤ h) (hhk : h ≤ k) (N : ℕ) :
    (hypercliqueTensor F h k N).toMvPolynomial =
      ∑ f : Fin k → Fin N, ∏ S : HypercliqueMode h k,
        MvPolynomial.X (R := F) (⟨S, fun u => f u.1⟩ : Σ S : HypercliqueMode h k, S.1 → Fin N) := by
  classical
  -- Every vertex `v : Fin k` lies in at least one `h`-element subset of `Fin k`.
  have hcover : ∀ v : Fin k, ∃ S : HypercliqueMode h k, v ∈ S.1 := by
    intro v
    have hrest : h - 1 ≤ (Finset.univ.erase v).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrest
    have hvnot : v ∉ T := fun hv => (Finset.mem_erase.mp (hTsub hv)).1 rfl
    refine ⟨⟨insert v T, ?_⟩, Finset.mem_insert_self v T⟩
    rw [Finset.card_insert_of_notMem hvnot, hTcard]
    omega
  -- Hence the map `f ↦ (fun S u => f u.1)` is injective.
  let emb : (Fin k → Fin N) → (∀ S : HypercliqueMode h k, S.1 → Fin N) := fun f S u => f u.1
  have hemb_inj : Function.Injective emb := by
    intro f₁ f₂ h
    funext v
    obtain ⟨S, hvS⟩ := hcover v
    exact congrFun (congrFun h S) ⟨v, hvS⟩
  rw [Tensor.toMvPolynomial_eq_sum]
  let good : Finset (∀ S : HypercliqueMode h k, S.1 → Fin N) := Finset.univ.image emb
  rw [← Finset.sum_subset (Finset.subset_univ good)]
  · rw [Finset.sum_image (fun f₁ _ f₂ _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hex : ∃ f' : Fin k → Fin N, ∀ (S : HypercliqueMode h k) (u : S.1), emb f S u = f' u.1 :=
      ⟨f, fun _ _ => rfl⟩
    have hval : hypercliqueTensor F h k N (emb f) = 1 := by
      unfold hypercliqueTensor
      exact ite_eq_left_iff.mpr fun hnot => absurd hex hnot
    rw [hval, map_one, one_mul]
  · intro a _ hnot
    have hno : ¬ ∃ f : Fin k → Fin N, ∀ (S : HypercliqueMode h k) (u : S.1), a S u = f u.1 := by
      rintro ⟨f, hf⟩
      apply hnot
      refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
      funext S u; exact (hf S u).symm
    have hval : hypercliqueTensor F h k N a = 0 := by
      unfold hypercliqueTensor
      exact ite_eq_right_iff.mpr fun hex => absurd hex hno
    rw [hval, map_zero, zero_mul]

/-- The non-uniform algebraic `(h, k)`-hyperclique conjecture (`main.tex:1213-1219`): for every
`ε > 0`, the circuit complexity of `H^N_{h, k}` is not `O(N^{k - ε})`. -/
@[expose] def NonUniformHypercliqueConjecture (F : Type*) [CommSemiring F] (h k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, ∃ N : ℕ, 1 ≤ N ∧
    C * (N : ℝ) ^ ((k : ℝ) - ε) < (circuitComplexity (hypercliqueTensor F h k N) : ℝ)

/-! ### Bipartite incidence graph `I_{m-1, m}` and its matching decomposition -/

/-- The bipartite incidence graph `I_{m-1, m}` (`K_{m, m}` minus a perfect matching) on `2m`
vertices `Fin m × Bool`, where `(v, false)` represents vertex `v` and `(w, true)` represents the
`(m - 1)`-element hyperedge `univ.erase w`. -/
@[expose] def hypercliqueIncidenceGraph (m : ℕ) :
    FinMultigraph (Fin m × Bool) {p : Fin m × Fin m // p.1 ≠ p.2} where
  u e := (e.1.1, false)
  v e := (e.1.2, true)
  loopless _ h := Bool.false_ne_true (congrArg Prod.snd h)

/-- The `s`-th perfect matching (`0 ≤ s < m - 1`) in the cyclic decomposition of
`hypercliqueIncidenceGraph m`: connects `(v, false)` to `((v + s + 1) % m, true)`. -/
@[expose] def hypercliqueMatch (m : ℕ) (s : Fin (m - 1)) :
    FinMultigraph (Fin m × Bool) (Fin m) where
  u e := (e, false)
  v e := (⟨(e.1 + s.1 + 1) % m, Nat.mod_lt _ (Fin.pos e)⟩, true)
  loopless _ h := Bool.false_ne_true (congrArg Prod.snd h)

private theorem hypercliqueMatch_isMultiMatching (m : ℕ) (s : Fin (m - 1)) :
    (hypercliqueMatch m s).IsMultiMatching 1 := by
  have hm : 0 < m := by have := s.2; omega
  have hsimple : (hypercliqueMatch m s).IsSimpleMatching := by
    intro ⟨x, b⟩
    refine Fintype.card_le_one_iff.mpr fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ => ?_
    apply Subtype.ext
    cases b
    · rcases he₁ with h1 | h1
      · rcases he₂ with h2 | h2
        · have h1' : e₁ = x := congrArg Prod.fst h1
          have h2' : e₂ = x := congrArg Prod.fst h2
          exact h1'.trans h2'.symm
        · exact absurd (congrArg Prod.snd h2) Bool.false_ne_true.symm
      · exact absurd (congrArg Prod.snd h1) Bool.false_ne_true.symm
    · rcases he₁ with h1 | h1
      · exact absurd (congrArg Prod.snd h1) Bool.false_ne_true
      · rcases he₂ with h2 | h2
        · exact absurd (congrArg Prod.snd h2) Bool.false_ne_true
        · have h1' : (e₁.1 + s.1 + 1) % m = x.1 :=
            congrArg (fun p : Fin m × Bool => p.1.1) h1
          have h2' : (e₂.1 + s.1 + 1) % m = x.1 :=
            congrArg (fun p : Fin m × Bool => p.1.1) h2
          have hmod1 : (e₁.1 + (s.1 + 1)) % m = (e₂.1 + (s.1 + 1)) % m := by
            have h12 : (e₁.1 + s.1 + 1) % m = (e₂.1 + s.1 + 1) % m := h1'.trans h2'.symm
            simpa [add_assoc] using h12
          have he1lt : e₁.1 < m := e₁.2
          have he2lt : e₂.1 < m := e₂.2
          have hslt : s.1 < m - 1 := s.2
          apply Fin.ext
          change e₁.1 = e₂.1
          by_cases hle1 : e₁.1 + (s.1 + 1) < m
          · by_cases hle2 : e₂.1 + (s.1 + 1) < m
            · rw [Nat.mod_eq_of_lt hle1, Nat.mod_eq_of_lt hle2] at hmod1; omega
            · have hm2 : (e₂.1 + (s.1 + 1)) % m = e₂.1 + (s.1 + 1) - m := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [Nat.mod_eq_of_lt hle1, hm2] at hmod1; omega
          · by_cases hle2 : e₂.1 + (s.1 + 1) < m
            · have hm1 : (e₁.1 + (s.1 + 1)) % m = e₁.1 + (s.1 + 1) - m := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hm1, Nat.mod_eq_of_lt hle2] at hmod1; omega
            · have hm1 : (e₁.1 + (s.1 + 1)) % m = e₁.1 + (s.1 + 1) - m := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              have hm2 : (e₂.1 + (s.1 + 1)) % m = e₂.1 + (s.1 + 1) - m := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hm1, hm2] at hmod1; omega
  refine ⟨Fin m, inferInstance, inferInstance, hypercliqueMatch m s, hsimple, id,
    fun _ => rfl, fun e₀ => ?_⟩
  have h : (Finset.univ.filter fun e : Fin m => id e = e₀) = {e₀} := by ext e; simp
  rw [h, Finset.card_singleton]

private theorem hypercliqueIncidenceGraph_isIso_sum (m : ℕ) :
    (hypercliqueIncidenceGraph m).IsIso (FinMultigraph.sum (hypercliqueMatch m)) := by
  have hdiff : ∀ (a b : Fin m), a ≠ b →
      (b.1 + m - a.1 - 1) % m < m - 1 := by
    intro a b hab
    have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
    by_cases hlt : a.1 < b.1
    · have h1 : b.1 + m - a.1 - 1 = (b.1 - a.1 - 1) + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : b.1 + m - a.1 - 1 < m - 1 := by omega
      rw [Nat.mod_eq_of_lt (by omega)]
      exact h1
  have hback : ∀ (a b : Fin m), a ≠ b →
      (a.1 + (b.1 + m - a.1 - 1) % m + 1) % m = b.1 := by
    intro a b hab
    have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
    by_cases hlt : a.1 < b.1
    · have h1 : b.1 + m - a.1 - 1 = (b.1 - a.1 - 1) + m := by omega
      have hmod : (b.1 + m - a.1 - 1) % m = b.1 - a.1 - 1 := by
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have h2 : a.1 + (b.1 - a.1 - 1) + 1 = b.1 := by omega
      rw [h2, Nat.mod_eq_of_lt b.2]
    · have hmod : (b.1 + m - a.1 - 1) % m = b.1 + m - a.1 - 1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have h2 : a.1 + (b.1 + m - a.1 - 1) + 1 = b.1 + m := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
  refine ⟨Equiv.refl (Fin m × Bool),
    { toFun := fun ⟨⟨a, b⟩, hab⟩ =>
        ⟨⟨(b.1 + m - a.1 - 1) % m, hdiff a b hab⟩, a⟩
      invFun := fun ⟨s, e⟩ =>
        ⟨(e, ⟨(e.1 + s.1 + 1) % m, Nat.mod_lt _ (Fin.pos e)⟩), fun h => by
          have hval : e.1 = (e.1 + s.1 + 1) % m := congrArg Fin.val h
          by_cases hlt : e.1 + s.1 + 1 < m
          · rw [Nat.mod_eq_of_lt hlt] at hval; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval
            omega⟩
      left_inv := fun ⟨⟨a, b⟩, hab⟩ => by
        apply Subtype.ext; apply Prod.ext; · rfl
        exact Fin.ext (hback a b hab)
      right_inv := fun ⟨s, e⟩ => by
        apply Sigma.ext
        · apply Fin.ext
          dsimp only
          by_cases hlt : e.1 + s.1 + 1 < m
          · have hmod : (e.1 + s.1 + 1) % m = e.1 + s.1 + 1 := Nat.mod_eq_of_lt hlt
            rw [hmod]
            have h1 : e.1 + s.1 + 1 + m - e.1 - 1 = s.1 + m := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have hmod : (e.1 + s.1 + 1) % m = e.1 + s.1 + 1 - m := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hmod]
            have h1 : e.1 + s.1 + 1 - m + m - e.1 - 1 = s.1 := by omega
            rw [h1, Nat.mod_eq_of_lt (by omega)]
        · exact HEq.rfl },
    fun ⟨⟨a, b⟩, hab⟩ => by
      simp only [hypercliqueIncidenceGraph, FinMultigraph.sum_u, FinMultigraph.sum_v,
        hypercliqueMatch, Equiv.refl_apply]
      congr 1
      exact Prod.ext (Fin.ext (hback a b hab).symm) rfl⟩

/-- The hyperclique tensor `H^N_{m-1, m}` is a projection of `T_{I_{m-1, m}, N}` for `m ≥ 2`. -/
theorem isProjection_hypercliqueTensor_incidence (F : Type*) [CommSemiring F] {m : ℕ}
    (hm : 2 ≤ m) (N : ℕ) :
    IsProjection (hypercliqueTensor F (m - 1) m N)
      (graphTensor F (hypercliqueIncidenceGraph m) N) := by
  classical
  let I := hypercliqueIncidenceGraph m
  have hcard_erase : ∀ w : Fin m, (Finset.univ.erase w).card = m - 1 := fun w => by
    rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]
  let eraseMode : Fin m ≃ HypercliqueMode (m - 1) m :=
    { toFun := fun w => ⟨Finset.univ.erase w, hcard_erase w⟩
      invFun := fun ⟨S, hS⟩ =>
        have hne : (Finset.univ \ S).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h
          have hsub : Finset.univ ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp h
          have hle := Finset.card_le_card hsub
          rw [Finset.card_univ, Fintype.card_fin, hS] at hle
          omega
        (Finset.univ \ S).min' hne
      left_inv := fun w => by
        dsimp only
        have hset : Finset.univ \ Finset.univ.erase w = {w} := by
          ext x; simp
        have hmem := Finset.min'_mem (Finset.univ \ Finset.univ.erase w)
          (by rw [hset]; exact Finset.singleton_nonempty w)
        exact Finset.mem_singleton.mp (hset ▸ hmem)
      right_inv := fun ⟨S, hS⟩ => by
        apply Subtype.ext
        dsimp only
        have hne : (Finset.univ \ S).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h
          have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h)
          rw [Finset.card_univ, Fintype.card_fin, hS] at hle; omega
        set w := (Finset.univ \ S).min' hne
        have hw : w ∉ S := (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).2
        have hsub : S ⊆ Finset.univ.erase w := fun x hx =>
          Finset.mem_erase.mpr ⟨fun h => hw (h ▸ hx), Finset.mem_univ x⟩
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_erase, hS])).symm }
  let σ : SimpleSub F (fun S : HypercliqueMode (m - 1) m => S.1 → Fin N)
      (fun x : Fin m × Bool => I.Incident x → Fin N) :=
    fun ⟨⟨v, b⟩, g⟩ =>
      match b with
      | false =>
        if ∀ e₁ e₂ : I.Incident (v, false), g e₁ = g e₂ then Sum.inl (1 : F) else Sum.inl (0 : F)
      | true =>
        Sum.inr ⟨eraseMode v, fun ⟨u, hu⟩ =>
          have huv : u ≠ v := (Finset.mem_erase.mp hu).1
          g ⟨⟨(u, v), huv⟩, Or.inr rfl⟩⟩
  refine ⟨σ, fun ⟨v, b⟩ g₁ g₂ S₁ S₂ x₁ x₂ h₁ h₂ => ?_, ?_⟩
  · cases b
    · dsimp only [σ] at h₁ h₂
      split_ifs at h₁
    · dsimp only [σ] at h₁ h₂
      have he1 := Sum.inr.inj h₁
      have he2 := Sum.inr.inj h₂
      exact (congrArg Sigma.fst he1).symm.trans (congrArg Sigma.fst he2)
  rw [toMvPolynomial_hypercliqueTensor F (by omega) (by omega) N, toMvPolynomial_graphTensor,
    applySimpleSub_eq_eval₂, MvPolynomial.eval₂_sum]
  let good : Finset ({p : Fin m × Fin m // p.1 ≠ p.2} → Fin N) :=
    Finset.univ.filter fun f =>
      ∀ (v w₁ w₂ : Fin m) (h1 : v ≠ w₁) (h2 : v ≠ w₂), f ⟨(v, w₁), h1⟩ = f ⟨(v, w₂), h2⟩
  rw [← Finset.sum_subset (Finset.subset_univ good)]
  · -- Bijection between `good` and `Fin m → Fin N`.
    have hother : ∀ v : Fin m, ∃ w : Fin m, v ≠ w := fun v =>
      if h : v.1 = 0 then
        ⟨⟨1, by omega⟩, fun heq => by have := congrArg Fin.val heq; dsimp at this; omega⟩
      else
        ⟨⟨0, by omega⟩, fun heq => by have := congrArg Fin.val heq; dsimp at this; omega⟩
    choose other hother_ne using hother
    refine Finset.sum_bij (s := good) (t := Finset.univ)
      (fun f _ v => f ⟨(v, other v), hother_ne v⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun f₁ hf₁ f₂ hf₂ h => by
        funext ⟨⟨v, w⟩, hvw⟩
        have hg1 := (Finset.mem_filter.mp hf₁).2
        have hg2 := (Finset.mem_filter.mp hf₂).2
        calc f₁ ⟨(v, w), hvw⟩
            = f₁ ⟨(v, other v), hother_ne v⟩ := hg1 v w (other v) hvw (hother_ne v)
          _ = f₂ ⟨(v, other v), hother_ne v⟩ := congrFun h v
          _ = f₂ ⟨(v, w), hvw⟩ := (hg2 v w (other v) hvw (hother_ne v)).symm)
      (fun val _ => ⟨fun e => val e.1.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ _ _ _ => rfl⟩,
        funext fun _ => rfl⟩)
      (fun f hf => ?_)
    have hgf := (Finset.mem_filter.mp hf).2
    rw [MvPolynomial.eval₂_prod, Fintype.prod_prod_type, Finset.prod_comm]
    rw [Fintype.prod_bool]
    have hfalse : (∏ v : Fin m, MvPolynomial.eval₂ MvPolynomial.C
        (fun x => Sum.elim MvPolynomial.C MvPolynomial.X (σ x))
        (MvPolynomial.X ⟨(v, false), fun e => f e.1⟩)) = 1 := by
      refine Finset.prod_eq_one fun v _ => ?_
      rw [MvPolynomial.eval₂_X]
      have hall : ∀ e₁ e₂ : I.Incident (v, false), f e₁.1 = f e₂.1 := by
        rintro ⟨⟨⟨a1, b1⟩, h1⟩, he1⟩ ⟨⟨⟨a2, b2⟩, h2⟩, he2⟩
        rcases he1 with h1' | h1'
        · rcases he2 with h2' | h2'
          · have ha1 : a1 = v := congrArg Prod.fst h1'
            have ha2 : a2 = v := congrArg Prod.fst h2'
            cases ha1; cases ha2
            exact hgf _ b1 b2 h1 h2
          · exact absurd (congrArg Prod.snd h2') Bool.false_ne_true.symm
        · exact absurd (congrArg Prod.snd h1') Bool.false_ne_true.symm
      dsimp only [σ]
      split_ifs
      simp only [Sum.elim_inl, map_one]
    rw [hfalse, mul_one]
    refine Fintype.prod_equiv eraseMode _ _ fun w => ?_
    rw [MvPolynomial.eval₂_X]
    simp only [σ, Sum.elim_inr]
    exact congrArg (MvPolynomial.X (R := F))
      (Sigma.ext rfl (heq_of_eq (funext fun ⟨u, hu⟩ =>
        hgf u w (other u) (Finset.mem_erase.mp hu).1 (hother_ne u))))
  · intro f _ hf
    have hex : ∃ v : Fin m, ¬ ∀ e₁ e₂ : I.Incident (v, false), f e₁.1 = f e₂.1 := by
      by_contra hall
      push Not at hall
      apply hf
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, fun v w₁ w₂ h1 h2 => ?_⟩
      exact hall v ⟨⟨(v, w₁), h1⟩, Or.inl rfl⟩ ⟨⟨(v, w₂), h2⟩, Or.inl rfl⟩
    rcases hex with ⟨v, hv⟩
    rw [MvPolynomial.eval₂_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (v, false)) ?_
    rw [MvPolynomial.eval₂_X]
    dsimp only [σ]
    split_ifs with h'
    · exact absurd h' hv
    · simp only [Sum.elim_inl, map_zero]

/-- Theorem 1.4 (`thm:hyperclique-submult`, `main.tex:308-311, 1221-1375`): for every even `d ≥ 8`,
the non-uniform `(d/2 - 1, d/2)`-hyperclique conjecture rules out submultiplicativity of circuit
complexity on `d`-mode tensors. -/
theorem thm_hyperclique_submult (F : Type*) [CommSemiring F] {d : ℕ}
    (hd : 8 ≤ d) (heven : Even d)
    (hConj : NonUniformHypercliqueConjecture F (d / 2 - 1) (d / 2)) :
    ¬ IsSubmultOn F d := by
  intro hSub
  set m := d / 2
  have hm : 4 ≤ m := by omega
  have h2m : 2 * m = d := by rcases heven with ⟨k, rfl⟩; omega
  have hcard : Fintype.card (Fin m × Bool) = d := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
  -- Under submultiplicativity on `d`-mode tensors, `C(H^N_{m-1, m}) ≤ (2d)^{m-1} * N^{m-1}`.
  let Cconst : ℝ := (2 ^ (m - 1) * d ^ (m - 1) : ℕ)
  obtain ⟨N, hN1, hgt⟩ := hConj (1 / 2) (by norm_num) Cconst
  have hproj := isProjection_hypercliqueTensor_incidence F (by omega : 2 ≤ m) N
  have hle1 : circuitComplexity (hypercliqueTensor F (m - 1) m N) ≤
      circuitComplexity (graphTensor F (hypercliqueIncidenceGraph m) N) :=
    circuitComplexity_le_of_isProjection hproj
  have heq := circuitComplexity_eq_of_isEquiv
    (lem_graph_tensor_iso F (hypercliqueIncidenceGraph_isIso_sum m) N)
  rw [heq] at hle1
  have hle2 : circuitComplexity (graphTensor F (FinMultigraph.sum (hypercliqueMatch m)) N) ≤
      2 ^ (m - 1) * (Fintype.card (Fin m × Bool)) ^ (m - 1) * N ^ ((m - 1) * 1) :=
    lem_submult_general F (hypercliqueMatch m) (by omega : 1 ≤ m - 1)
      (hypercliqueMatch_isMultiMatching m) hN1 (by rwa [hcard])
  have hle : (circuitComplexity (hypercliqueTensor F (m - 1) m N) : ℝ) ≤
      Cconst * (N : ℝ) ^ ((m : ℝ) - 1) := by
    have hnat : circuitComplexity (hypercliqueTensor F (m - 1) m N) ≤
        (2 ^ (m - 1) * d ^ (m - 1)) * N ^ (m - 1) := by
      have htmp := hle1.trans hle2
      rwa [hcard, mul_one] at htmp
    have hsubR : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    calc (circuitComplexity (hypercliqueTensor F (m - 1) m N) : ℝ)
        ≤ ((2 ^ (m - 1) * d ^ (m - 1)) * N ^ (m - 1) : ℕ) := by exact_mod_cast hnat
      _ = Cconst * ((N : ℝ) ^ (m - 1)) := by push_cast [Cconst]; rfl
      _ = Cconst * (N : ℝ) ^ ((m : ℝ) - 1) := by rw [← Real.rpow_natCast, hsubR]
  have hpow_le : (N : ℝ) ^ ((m : ℝ) - 1) ≤ (N : ℝ) ^ ((m : ℝ) - 1 / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
  have hC0 : (0 : ℝ) ≤ Cconst := Nat.cast_nonneg _
  have hle' : (circuitComplexity (hypercliqueTensor F (m - 1) m N) : ℝ) ≤
      Cconst * (N : ℝ) ^ ((m : ℝ) - 1 / 2) :=
    hle.trans (mul_le_mul_of_nonneg_left hpow_le hC0)
  linarith

end Papers.arxiv_2602_11975
