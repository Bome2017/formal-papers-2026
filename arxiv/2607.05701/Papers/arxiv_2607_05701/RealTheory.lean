module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Finkel, Jérôme Leroux, "Extending the
   Ginsburg-Spanier Theorem to Functions and Mixed Arithmetic", arXiv:2607.05701,
   https://arxiv.org/abs/2607.05701. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05701.Defs
public import Papers.arxiv_2607_05701.Polyhedra

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stable Functions and `FO(ℝ, +, ≤)`-Definable Functions (Section 3)

This module formalizes Proposition `prop:stable` and Theorem `thm:real` of Finkel and Leroux,
*Extending the Ginsburg--Spanier Theorem to Functions and Mixed Arithmetic* (`arXiv:2607.05701`).

## Main results

- `prop_stable` (Proposition `prop:stable`, `main.tex:268-305`): every stable partial function
  `f : ℝ^n →. ℝ^q` with `G_f ⊆ ℚ^n × ℚ^q` is linearly given by a rational matrix `M ∈ ℚ^(q × n)`.
- `isQLinear_of_isPolyhedralConvex_graph`: a partial function with `ℚ`-polyhedral convex graph
  has `ℚ`-polyhedral convex domain and is `ℚ`-linear.
- `thm_real` (Theorem `thm:real`, `main.tex:366-406`): definable functions in `FO(ℝ, +, ≤)` are
  exactly the `FO(ℝ, +, ≤)`-piecewise `ℚ`-linear functions.
-/

public section

namespace Papers.arxiv_2607_05701

open FirstOrder FirstOrder.Language Matrix Set

/-! ### Proposition `prop:stable`: Stable Rational Functions Are Linear -/

private theorem list_sum_stable {n q : ℕ} {D : Set (Fin n → ℚ)}
    {fq : (Fin n → ℚ) → (Fin q → ℚ)}
    (hadd : ∀ a b, a ∈ D → b ∈ D → a + b ∈ D ∧ fq (a + b) = fq a + fq b) :
    ∀ l : List (Fin n → ℚ), l ≠ [] → (∀ x ∈ l, x ∈ D) →
      l.sum ∈ D ∧ fq l.sum = (l.map fq).sum
  | [], hne, _ => absurd rfl hne
  | [x], _, hx => by
    simpa using hx x (List.mem_singleton_self x)
  | x :: y :: rest, _, hmem => by
    have hx : x ∈ D := hmem x (List.mem_cons_self ..)
    have htail : (y :: rest).sum ∈ D ∧ fq (y :: rest).sum = ((y :: rest).map fq).sum :=
      list_sum_stable hadd (y :: rest) (List.cons_ne_nil _ _)
        (fun z hz ↦ hmem z (List.mem_cons_of_mem x hz))
    have hcomb := hadd x (y :: rest).sum hx htail.1
    refine ⟨?_, ?_⟩
    · simpa [List.sum_cons] using hcomb.1
    · conv_lhs => rw [List.sum_cons]
      conv_rhs => rw [List.map_cons, List.sum_cons]
      rw [← htail.2]
      exact hcomb.2

private theorem nsmul_stable {n q : ℕ} {D : Set (Fin n → ℚ)}
    {fq : (Fin n → ℚ) → (Fin q → ℚ)}
    (hadd : ∀ a b, a ∈ D → b ∈ D → a + b ∈ D ∧ fq (a + b) = fq a + fq b)
    {k : ℕ} (hk : 0 < k) {a : Fin n → ℚ} (ha : a ∈ D) :
    (k : ℚ) • a ∈ D ∧ fq ((k : ℚ) • a) = (k : ℚ) • fq a := by
  have hl := list_sum_stable hadd (List.replicate k a)
    (by simp [Nat.ne_of_gt hk]) (fun x hx ↦ by simpa [List.eq_of_mem_replicate hx] using ha)
  simpa [List.sum_replicate, List.map_replicate, nsmul_eq_mul, Nat.cast_smul_eq_nsmul] using hl

private theorem finset_nsmul_sum_stable {n q : ℕ} {D : Set (Fin n → ℚ)}
    {fq : (Fin n → ℚ) → (Fin q → ℚ)}
    (hadd : ∀ a b, a ∈ D → b ∈ D → a + b ∈ D ∧ fq (a + b) = fq a + fq b)
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (c : ι → ℕ) (hc : ∀ i ∈ s, 0 < c i)
    (v : ι → Fin n → ℚ) (hv : ∀ i ∈ s, v i ∈ D) :
    (∑ i ∈ s, (c i : ℚ) • v i) ∈ D ∧
      fq (∑ i ∈ s, (c i : ℚ) • v i) = ∑ i ∈ s, (c i : ℚ) • fq (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t hat ih =>
    have ha : (c a : ℚ) • v a ∈ D ∧ fq ((c a : ℚ) • v a) = (c a : ℚ) • fq (v a) :=
      nsmul_stable hadd (hc a (Finset.mem_insert_self a t)) (hv a (Finset.mem_insert_self a t))
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using ha
    · have iht := ih ht (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hv i (Finset.mem_insert_of_mem hi))
      have hcomb := hadd _ _ ha.1 iht.1
      rw [Finset.sum_insert hat, Finset.sum_insert hat, ← ha.2, ← iht.2]
      exact hcomb

/-- **Proposition `prop:stable` (Section 3, `main.tex:268-305`).**
For any partial function `f : ℝ^n →. ℝ^q` stable by addition whose graph is contained in
`ℚ^n × ℚ^q`, there exists a matrix `M ∈ ℚ^(q × n)` such that `f(a) = M a` for all `a ∈ dom(f)`. -/
theorem prop_stable {n q : ℕ} (f : (Fin n → ℝ) →. (Fin q → ℝ))
    (hstab : IsStableByAdd f)
    (hrat : ∀ a y, y ∈ f a → a ∈ rationalVecSet n ∧ y ∈ rationalVecSet q) :
    ∃ M : Matrix (Fin q) (Fin n) ℚ, ∀ a ∈ f.Dom, ratMatToReal M *ᵥ a ∈ f a := by
  classical
  rw [isStableByAdd_iff] at hstab
  let D : Set (Fin n → ℚ) := { a | ratVecToReal a ∈ f.Dom }
  have hfq_ex : ∀ a ∈ D, ∃ y : Fin q → ℚ, ratVecToReal y ∈ f (ratVecToReal a) := by
    intro a ha
    rcases (PFun.mem_dom f (ratVecToReal a)).mp ha with ⟨y, hy⟩
    rcases mem_rationalVecSet_iff.mp (hrat _ _ hy).2 with ⟨yq, rfl⟩
    exact ⟨yq, hy⟩
  let fq : (Fin n → ℚ) → (Fin q → ℚ) := fun a ↦
    if ha : a ∈ D then (hfq_ex a ha).choose else 0
  have hfq_mem : ∀ {a}, a ∈ D → ratVecToReal (fq a) ∈ f (ratVecToReal a) := by
    intro a ha
    simpa [fq, ha] using (hfq_ex a ha).choose_spec
  have hfq_eq : ∀ {a y}, ratVecToReal y ∈ f (ratVecToReal a) → fq a = y := by
    intro a y hy
    have ha : a ∈ D := (PFun.mem_dom f _).mpr ⟨_, hy⟩
    exact ratVecToReal_injective (Part.mem_unique (hfq_mem ha) hy)
  have hadd : ∀ a b, a ∈ D → b ∈ D → a + b ∈ D ∧ fq (a + b) = fq a + fq b := by
    intro a b ha hb
    have hmem : ratVecToReal (fq a + fq b) ∈ f (ratVecToReal (a + b)) := by
      rw [ratVecToReal_add, ratVecToReal_add]
      exact hstab _ _ _ _ (hfq_mem ha) (hfq_mem hb)
    exact ⟨(PFun.mem_dom f _).mpr ⟨_, hmem⟩, hfq_eq hmem⟩
  have h0 : LinearIndepOn ℚ id (∅ : Set (Fin n → ℚ)) := linearIndepOn_empty ℚ id
  let B : Set (Fin n → ℚ) := h0.extend (Set.empty_subset D)
  have hB_sub : B ⊆ D := h0.extend_subset (Set.empty_subset D)
  have hB_indep : LinearIndepOn ℚ id B := h0.linearIndepOn_extend (Set.empty_subset D)
  have hD_span : D ⊆ (Submodule.span ℚ B : Set (Fin n → ℚ)) :=
    h0.subset_span_extend (Set.empty_subset D)
  let B' : Set (Fin n → ℚ) := hB_indep.extend (Set.subset_univ B)
  have hB_sub_B' : B ⊆ B' := hB_indep.subset_extend (Set.subset_univ B)
  have hB'_indep : LinearIndepOn ℚ id B' := hB_indep.linearIndepOn_extend (Set.subset_univ B)
  have hB'_span : Submodule.span ℚ B' = ⊤ := by
    rw [hB_indep.span_extend_eq_span (Set.subset_univ B), Submodule.span_univ]
  let bas : Module.Basis B' ℚ (Fin n → ℚ) :=
    Module.Basis.mk hB'_indep (by
      change ⊤ ≤ Submodule.span ℚ (Set.range ((↑) : B' → Fin n → ℚ))
      rw [Subtype.range_coe, hB'_span])
  let L : (Fin n → ℚ) →ₗ[ℚ] (Fin q → ℚ) :=
    bas.constr ℚ (fun x : B' ↦ if x.1 ∈ B then fq x.1 else 0)
  let M : Matrix (Fin q) (Fin n) ℚ := Matrix.of fun j i ↦ L (Pi.single i 1) j
  have hM_eq : ∀ x : Fin n → ℚ, M *ᵥ x = L x := by
    intro x
    ext j
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℚ) := by
      ext k; simp [Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
      LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hM_B : ∀ b ∈ B, M *ᵥ b = fq b := by
    intro b hb
    rw [hM_eq]
    have hbas : bas ⟨b, hB_sub_B' hb⟩ = b := by simp [bas]
    simpa [L, hb, hbas] using bas.constr_basis ℚ
      (fun x : B' ↦ if x.1 ∈ B then fq x.1 else 0) ⟨b, hB_sub_B' hb⟩
  refine ⟨M, fun a ha ↦ ?_⟩
  rcases (PFun.mem_dom f a).mp ha with ⟨y, hy⟩
  rcases mem_rationalVecSet_iff.mp (hrat a y hy).1 with ⟨aq, rfl⟩
  have haD : aq ∈ D := ha
  suffices hMq : M *ᵥ aq = fq aq by
    rw [ratMatToReal_mulVec_ratVecToReal, hMq]
    exact hfq_mem haD
  rcases B.eq_empty_or_nonempty with hBe | ⟨b₀, hb₀⟩
  · have hspan0 : aq ∈ (Submodule.span ℚ (∅ : Set (Fin n → ℚ)) : Set (Fin n → ℚ)) := by
      simpa [hBe] using hD_span haD
    rw [Submodule.span_empty, SetLike.mem_coe, Submodule.mem_bot] at hspan0
    subst hspan0
    have h00 := (hadd 0 0 haD haD).2
    rw [add_zero] at h00
    have hfq0 : fq 0 = 0 := by
      ext j
      have := congr_fun h00 j
      simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
      linarith
    simp [hfq0]
  · have ha_span : aq ∈ Submodule.span ℚ B := hD_span haD
    rw [Submodule.mem_span_set] at ha_span
    rcases ha_span with ⟨c, hc_supp, hc_sum⟩
    let s : Finset (Fin n → ℚ) := insert b₀ c.support
    have hs_ne : s.Nonempty := ⟨b₀, Finset.mem_insert_self _ _⟩
    have hs_sub : ∀ b ∈ s, b ∈ B := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact hb₀
      · exact hc_supp hb'
    have hsum_s : ∑ b ∈ s, c b • b = aq := by
      rw [← hc_sum, Finsupp.sum]
      exact (Finset.sum_subset (Finset.subset_insert b₀ c.support)
        (fun b _ hb ↦ by simp [Finsupp.notMem_support_iff.mp hb])).symm
    let r : ℕ := ∏ b ∈ s, (c b).den
    have hr_pos : 0 < r :=
      Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun b _ ↦ Nat.ne_of_gt (c b).pos)
    have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr_pos)
    have hmul_int : ∀ b ∈ s, ∃ k : ℤ, (k : ℚ) = (r : ℚ) * c b := by
      intro b hb
      have hdvd : (c b).den ∣ r := Finset.dvd_prod_of_mem (fun x ↦ (c x).den) hb
      rcases hdvd with ⟨m, hm⟩
      refine ⟨(m : ℤ) * (c b).num, ?_⟩
      calc
        (((m : ℤ) * (c b).num : ℤ) : ℚ) = (m : ℚ) * ((c b).num : ℚ) := by push_cast; ring
        _ = (m : ℚ) * (c b * ((c b).den : ℚ)) := by rw [Rat.mul_den_eq_num]
        _ = ((c b).den * m : ℕ) * c b := by push_cast; ring
        _ = (r : ℚ) * c b := by rw [← hm]
    choose k hk using hmul_int
    let mp : (Fin n → ℚ) → ℕ := fun b ↦ if hb : b ∈ s then (k b hb).toNat + 1 else 1
    let mm : (Fin n → ℚ) → ℕ := fun b ↦ if hb : b ∈ s then (-k b hb).toNat + 1 else 1
    have hmp_pos : ∀ b ∈ s, 0 < mp b := fun b hb ↦ by simp [mp, hb]
    have hmm_pos : ∀ b ∈ s, 0 < mm b := fun b hb ↦ by simp [mm, hb]
    have hmp_sub_mm : ∀ b ∈ s, (mp b : ℚ) - (mm b : ℚ) = (r : ℚ) * c b := by
      intro b hb
      simp only [mp, mm, hb, ↓reduceDIte]
      have htoNat : ((k b hb).toNat : ℤ) - ((-k b hb).toNat : ℤ) = k b hb :=
        Int.toNat_sub_toNat_neg (k b hb)
      have hq : (((k b hb).toNat : ℤ) - ((-k b hb).toNat : ℤ) : ℚ) = (k b hb : ℚ) := by
        exact_mod_cast htoNat
      push_cast at hq ⊢
      linarith [hk b hb]
    have hvec_eq :
        (r : ℚ) • aq + ∑ b ∈ s, (mm b : ℚ) • b = ∑ b ∈ s, (mp b : ℚ) • b := by
      rw [← hsum_s, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [smul_smul, ← add_smul]
      congr 1
      linarith [hmp_sub_mm b hb]
    have h1 := nsmul_stable hadd hr_pos haD
    have h2 := finset_nsmul_sum_stable hadd s hs_ne mm hmm_pos (fun b ↦ b)
      (fun b hb ↦ hB_sub (hs_sub b hb))
    have h3 := finset_nsmul_sum_stable hadd s hs_ne mp hmp_pos (fun b ↦ b)
      (fun b hb ↦ hB_sub (hs_sub b hb))
    have hcomb := (hadd _ _ h1.1 h2.1).2
    rw [hvec_eq, h3.2, h1.2, h2.2] at hcomb
    have hscaled : (r : ℚ) • fq aq = (r : ℚ) • (M *ᵥ aq) := by
      ext j
      have hcj := congr_fun hcomb j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hcj
      have hMsum : (M *ᵥ aq) j = ∑ b ∈ s, c b * fq b j := by
        rw [← hsum_s]
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hMb := congr_fun (hM_B b (hs_sub b hb)) j
        simp only [Matrix.mulVec, dotProduct] at hMb
        rw [← hMb, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hMsum, Finset.mul_sum]
      calc
        (r : ℚ) * fq aq j
            = (∑ b ∈ s, (mp b : ℚ) * fq b j) - ∑ b ∈ s, (mm b : ℚ) * fq b j := by linarith
        _ = ∑ b ∈ s, ((mp b : ℚ) - (mm b : ℚ)) * fq b j := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun b _ ↦ by ring
        _ = ∑ b ∈ s, (r : ℚ) * (c b * fq b j) := by
            refine Finset.sum_congr rfl fun b hb ↦ ?_
            rw [hmp_sub_mm b hb]; ring
    exact (smul_right_inj hr_ne).mp hscaled.symm

/-! ### Theorem `thm:real`: Definable Functions in `FO(ℝ, +, ≤)` Are Piecewise Linear -/

/-- Core linearity lemma for Theorem `thm:real` (also reused for the fractional component in
Theorem `thm:mixed-functions`): if the graph `G_f` of a partial function `f : ℝ^n →. ℝ^q` is
a single `ℚ`-polyhedral convex set, then `dom(f)` is `ℚ`-polyhedral convex and `f` is `ℚ`-linear. -/
theorem isQLinear_of_isPolyhedralConvex_graph {n q : ℕ} (f : (Fin n → ℝ) →. (Fin q → ℝ))
    (hG : IsPolyhedralConvex (graphSet f)) :
    IsPolyhedralConvex f.Dom ∧ IsQLinear f := by
  have hDom_eq : f.Dom = { x : Fin n → ℝ | ∃ y : Fin q → ℝ, Fin.append x y ∈ graphSet f } := by
    ext x
    simp only [PFun.mem_dom, Set.mem_ofPred_eq, append_mem_graphSet_iff]
  have hDom : IsPolyhedralConvex f.Dom := hDom_eq ▸ hG.projLeft
  refine ⟨hDom, ?_⟩
  rw [isQLinear_iff]
  rcases f.Dom.eq_empty_or_nonempty with hempty | hne
  · exact ⟨0, 0, fun a ha ↦ absurd (hempty ▸ ha) (Set.notMem_empty a)⟩
  rcases lem_nonempty_rational hDom hne with ⟨d₀, hd₀_dom, hd₀_rat⟩
  rcases mem_rationalVecSet_iff.mp hd₀_rat with ⟨d₀q, rfl⟩
  have hrat_out : ∀ (dq : Fin n → ℚ) (y : Fin q → ℝ),
      y ∈ f (ratVecToReal dq) → y ∈ rationalVecSet q := by
    intro dq y hy
    let fixCs : List (LinConstraint (n + q)) :=
      (List.finRange n).map fun i ↦ ⟨Pi.single (Fin.castAdd q i) 1, .eq, dq i⟩
    have hfix : IsPolyhedralConvex (polyhedralSolutionSet fixCs) :=
      isPolyhedralConvex_iff.mpr ⟨fixCs, rfl⟩
    have hsum_single : ∀ (i : Fin n) (w : Fin (n + q) → ℝ),
        ∑ k : Fin (n + q),
          (((Pi.single (Fin.castAdd q i) (1 : ℚ) : Fin (n + q) → ℚ) k : ℚ) : ℝ) * w k =
            w (Fin.castAdd q i) := by
      intro i w
      rw [Finset.sum_eq_single (Fin.castAdd q i)]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmem_inter :
        Fin.append (ratVecToReal dq) y ∈ graphSet f ∩ polyhedralSolutionSet fixCs := by
      refine ⟨append_mem_graphSet_iff.mpr hy, ?_⟩
      rw [mem_polyhedralSolutionSet_iff]
      intro lc hlc
      rcases List.mem_map.mp hlc with ⟨i, _, rfl⟩
      simp [LinConstraint.holds_iff, hsum_single, Fin.append_left]
    rcases lem_nonempty_rational (hG.inter hfix) ⟨_, hmem_inter⟩ with ⟨w, ⟨hwG, hwfix⟩, hwrat⟩
    have hw_left : (fun i ↦ w (Fin.castAdd q i)) = ratVecToReal dq := by
      ext i
      rw [mem_polyhedralSolutionSet_iff] at hwfix
      have hmem_fix : ⟨Pi.single (Fin.castAdd q i) 1, .eq, dq i⟩ ∈ fixCs :=
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
      have := hwfix _ hmem_fix
      simpa [LinConstraint.holds_iff, hsum_single] using this
    have hw_y : (fun j ↦ w (Fin.natAdd n j)) ∈ f (ratVecToReal dq) := by
      rw [← hw_left]
      exact mem_graphSet_iff.mp hwG
    have hy_eq : y = fun j ↦ w (Fin.natAdd n j) := Part.mem_unique hy hw_y
    rw [hy_eq]
    rcases mem_rationalVecSet_iff.mp hwrat with ⟨wq, hwq⟩
    rw [mem_rationalVecSet_iff]
    refine ⟨fun j ↦ wq (Fin.natAdd n j), ?_⟩
    ext j
    exact congr_fun hwq (Fin.natAdd n j)
  rcases (PFun.mem_dom f _).mp hd₀_dom with ⟨y₀, hy₀⟩
  have hy₀_rat : y₀ ∈ rationalVecSet q := hrat_out d₀q y₀ hy₀
  let splitX (u : Fin (n + 1) → ℝ) : Fin n → ℝ := Fin.init u
  let splitZ (u : Fin (n + 1) → ℝ) : ℝ := u (Fin.last n)
  let hDomPred (u : Fin (n + 1) → ℝ) : Prop :=
    u ∈ rationalVecSet (n + 1) ∧ 0 < splitZ u ∧
      ratVecToReal d₀q + (splitZ u)⁻¹ • splitX u ∈ f.Dom
  let h : (Fin (n + 1) → ℝ) →. (Fin q → ℝ) := fun u ↦
    ⟨hDomPred u, fun hu ↦ splitZ u • (f.fn _ hu.2.2 - y₀)⟩
  have hmem_h : ∀ u v, v ∈ h u ↔
      ∃ hu : hDomPred u, splitZ u • (f.fn _ hu.2.2 - y₀) = v := fun u v ↦ Iff.rfl
  have hstab_h : IsStableByAdd h := by
    rw [isStableByAdd_iff]
    intro u₁ v₁ u₂ v₂ hv₁ hv₂
    rcases (hmem_h u₁ v₁).mp hv₁ with ⟨hu₁, rfl⟩
    rcases (hmem_h u₂ v₂).mp hv₂ with ⟨hu₂, rfl⟩
    set z₁ := splitZ u₁
    set z₂ := splitZ u₂
    have hz₁ : 0 < z₁ := hu₁.2.1
    have hz₂ : 0 < z₂ := hu₂.2.1
    have hz₁₂ : 0 < z₁ + z₂ := add_pos hz₁ hz₂
    set x₁ := ratVecToReal d₀q + z₁⁻¹ • splitX u₁
    set x₂ := ratVecToReal d₀q + z₂⁻¹ • splitX u₂
    set w₁ := f.fn x₁ hu₁.2.2
    set w₂ := f.fn x₂ hu₂.2.2
    have hw₁ : w₁ ∈ f x₁ := Part.get_mem hu₁.2.2
    have hw₂ : w₂ ∈ f x₂ := Part.get_mem hu₂.2.2
    have hconv := hG.convex (append_mem_graphSet_iff.mpr hw₁) (append_mem_graphSet_iff.mpr hw₂)
      (a := z₁ / (z₁ + z₂)) (b := z₂ / (z₁ + z₂))
      (div_nonneg hz₁.le hz₁₂.le) (div_nonneg hz₂.le hz₁₂.le)
      (by field_simp)
    have hcomb_x : (z₁ / (z₁ + z₂)) • x₁ + (z₂ / (z₁ + z₂)) • x₂ =
        ratVecToReal d₀q + (splitZ (u₁ + u₂))⁻¹ • splitX (u₁ + u₂) := by
      ext i
      have hsz : splitZ (u₁ + u₂) = z₁ + z₂ := rfl
      rw [hsz]
      simp only [x₁, x₂, splitX, Fin.init, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    have hcomb_graph :
        Fin.append ((z₁ / (z₁ + z₂)) • x₁ + (z₂ / (z₁ + z₂)) • x₂)
          ((z₁ / (z₁ + z₂)) • w₁ + (z₂ / (z₁ + z₂)) • w₂) ∈ graphSet f := by
      convert hconv using 1
      ext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp [Fin.append_left]
      · simp [Fin.append_right]
    rw [hcomb_x, append_mem_graphSet_iff] at hcomb_graph
    have hrat_sum : u₁ + u₂ ∈ rationalVecSet (n + 1) := by
      rcases mem_rationalVecSet_iff.mp hu₁.1 with ⟨q₁, hq₁⟩
      rcases mem_rationalVecSet_iff.mp hu₂.1 with ⟨q₂, hq₂⟩
      rw [mem_rationalVecSet_iff]
      exact ⟨q₁ + q₂, by rw [ratVecToReal_add, hq₁, hq₂]⟩
    have hu₁₂ : hDomPred (u₁ + u₂) :=
      ⟨hrat_sum, hz₁₂, (PFun.mem_dom f _).mpr ⟨_, hcomb_graph⟩⟩
    refine ⟨hu₁₂, ?_⟩
    have hfn_eq : f.fn _ hu₁₂.2.2 = (z₁ / (z₁ + z₂)) • w₁ + (z₂ / (z₁ + z₂)) • w₂ :=
      Part.mem_unique (Part.get_mem hu₁₂.2.2) hcomb_graph
    change splitZ (u₁ + u₂) • (f.fn _ hu₁₂.2.2 - y₀) = z₁ • (w₁ - y₀) + z₂ • (w₂ - y₀)
    have hsz : splitZ (u₁ + u₂) = z₁ + z₂ := rfl
    rw [hfn_eq, hsz]
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hrat_h : ∀ u v, v ∈ h u → u ∈ rationalVecSet (n + 1) ∧ v ∈ rationalVecSet q := by
    intro u v hv
    rcases (hmem_h u v).mp hv with ⟨hu, rfl⟩
    refine ⟨hu.1, ?_⟩
    rcases mem_rationalVecSet_iff.mp hu.1 with ⟨uq, huq⟩
    have hx_rat : ratVecToReal d₀q + (splitZ u)⁻¹ • splitX u ∈ rationalVecSet n := by
      rw [mem_rationalVecSet_iff]
      refine ⟨fun i ↦ d₀q i + (uq (Fin.last n))⁻¹ * uq i.castSucc, ?_⟩
      ext i
      have hqz := congr_fun huq (Fin.last n)
      have hqx := congr_fun huq i.castSucc
      simp only [ratVecToReal_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        splitX, splitZ, Fin.init] at hqz hqx ⊢
      rw [← hqz, ← hqx]
      push_cast
      rfl
    rcases mem_rationalVecSet_iff.mp hx_rat with ⟨xq, hxq⟩
    have hfx_rat : f.fn _ hu.2.2 ∈ rationalVecSet q := by
      apply hrat_out xq
      rw [hxq]
      exact Part.get_mem hu.2.2
    rcases mem_rationalVecSet_iff.mp hfx_rat with ⟨yq, hyq⟩
    rcases mem_rationalVecSet_iff.mp hy₀_rat with ⟨y₀q', hy₀q'⟩
    rw [mem_rationalVecSet_iff]
    refine ⟨fun j ↦ uq (Fin.last n) * (yq j - y₀q' j), ?_⟩
    ext j
    have hqz := congr_fun huq (Fin.last n)
    have hqy := congr_fun hyq j
    have hqy₀ := congr_fun hy₀q' j
    simp only [ratVecToReal_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      splitZ] at hqz hqy hqy₀ ⊢
    rw [← hqy, ← hqy₀, ← hqz]
    push_cast
    rfl
  rcases prop_stable h hstab_h hrat_h with ⟨N, hN⟩
  rcases mem_rationalVecSet_iff.mp hy₀_rat with ⟨y₀q, hy₀q⟩
  let M : Matrix (Fin q) (Fin n) ℚ := Matrix.of fun j i ↦ N j i.castSucc
  let v : Fin q → ℚ := fun j ↦ y₀q j + N j (Fin.last n) - (M *ᵥ d₀q) j
  have hlin_rat : ∀ (d : Fin n → ℝ) (y : Fin q → ℝ),
      d ∈ rationalVecSet n → y ∈ f d → y = ratMatToReal M *ᵥ d + ratVecToReal v := by
    intro d y hd_rat hy
    let u : Fin (n + 1) → ℝ := Fin.snoc (d - ratVecToReal d₀q) 1
    have hu_rat : u ∈ rationalVecSet (n + 1) := by
      rcases mem_rationalVecSet_iff.mp hd_rat with ⟨dq, hdq⟩
      rw [mem_rationalVecSet_iff]
      refine ⟨Fin.snoc (dq - d₀q) 1, ?_⟩
      ext k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp [u]
      · have hqi := congr_fun hdq i
        simp only [ratVecToReal_apply, Fin.snoc_castSucc, Pi.sub_apply, u] at hqi ⊢
        rw [← hqi]
        push_cast
        rfl
    have hu_x : splitX u = d - ratVecToReal d₀q := by
      ext i; simp [splitX, u]
    have hu_z : splitZ u = 1 := by simp [splitZ, u]
    have hu_dom : hDomPred u := by
      refine ⟨hu_rat, by simp [hu_z], ?_⟩
      simpa [hu_x, hu_z] using (PFun.mem_dom f d).mpr ⟨y, hy⟩
    have hNu : ratMatToReal N *ᵥ u ∈ h u := hN u hu_dom
    rcases (hmem_h u _).mp hNu with ⟨hu', hNu_eq⟩
    have hfn_d : f.fn _ hu'.2.2 = y := by
      have harg : ratVecToReal d₀q + (splitZ u)⁻¹ • splitX u = d := by
        simp [hu_x, hu_z]
      set y' := f.fn _ hu'.2.2
      have hget : y' ∈ f d := by
        have hmem : y' ∈ f (ratVecToReal d₀q + (splitZ u)⁻¹ • splitX u) := Part.get_mem hu'.2.2
        rwa [harg] at hmem
      exact Part.mem_unique hget hy
    rw [hfn_d, hu_z, one_smul] at hNu_eq
    ext j
    have hNj := congr_fun hNu_eq j
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, ratMatToReal_apply,
      u, Fin.snoc_castSucc, Fin.snoc_last, mul_one] at hNj
    have hMv : (ratMatToReal M *ᵥ d + ratVecToReal v) j =
        (∑ i : Fin n, (N j i.castSucc : ℝ) * (d i - (d₀q i : ℝ))) +
          (y₀q j : ℝ) + (N j (Fin.last n) : ℝ) := by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, ratMatToReal_apply, ratVecToReal_apply,
        M, v, Matrix.of_apply, Rat.cast_sub, Rat.cast_add, Rat.cast_sum, Rat.cast_mul,
        mul_sub, Finset.sum_sub_distrib]
      ring
    have hy₀j : (y₀q j : ℝ) = y₀ j := congr_fun hy₀q j
    rw [hMv, hy₀j]
    simp only [ratVecToReal_apply] at hNj
    linarith
  refine ⟨M, v, fun c hc ↦ ?_⟩
  rcases (PFun.mem_dom f c).mp hc with ⟨y, hy⟩
  suffices hy_eq : y = ratMatToReal M *ᵥ c + ratVecToReal v by
    rwa [← hy_eq]
  let g : (Fin (n + q) → ℝ) → (Fin q → ℝ) := fun w j ↦
    w (Fin.natAdd n j) - (ratMatToReal M *ᵥ (fun i ↦ w (Fin.castAdd q i)) + ratVecToReal v) j
  have hg_cont : Continuous g := by
    refine continuous_pi fun j ↦ Continuous.sub (continuous_apply _) ?_
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, ratMatToReal_apply]
    refine Continuous.add ?_ continuous_const
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty =>
      simpa using (continuous_const : Continuous fun _ : Fin (n + q) → ℝ ↦ (0 : ℝ))
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_const.mul (continuous_apply (Fin.castAdd q a))).add ih
  have hg_zero_rat : ∀ w ∈ graphSet f ∩ rationalVecSet (n + q), g w = 0 := by
    rintro w ⟨hwG, hwrat⟩
    rcases mem_rationalVecSet_iff.mp hwrat with ⟨wq, hwq⟩
    have hw_l : (fun i ↦ w (Fin.castAdd q i)) ∈ rationalVecSet n := by
      rw [mem_rationalVecSet_iff]
      exact ⟨fun i ↦ wq (Fin.castAdd q i), funext fun i ↦ congr_fun hwq (Fin.castAdd q i)⟩
    have hw_y : (fun j ↦ w (Fin.natAdd n j)) =
        ratMatToReal M *ᵥ (fun i ↦ w (Fin.castAdd q i)) + ratVecToReal v :=
      hlin_rat _ _ hw_l (mem_graphSet_iff.mp hwG)
    ext j
    have hj := congr_fun hw_y j
    simp only [g, Pi.zero_apply]
    linarith
  have hclosed : IsClosed { w : Fin (n + q) → ℝ | g w = 0 } :=
    isClosed_eq hg_cont continuous_const
  have hsub : closure (graphSet f ∩ rationalVecSet (n + q)) ⊆ { w | g w = 0 } :=
    closure_minimal hg_zero_rat hclosed
  have hmem_g0 : g (Fin.append c y) = 0 :=
    hsub (prop_dense hG (append_mem_graphSet_iff.mpr hy))
  ext j
  have := congr_fun hmem_g0 j
  simp only [g, Pi.zero_apply, Fin.append_left, Fin.append_right, sub_eq_zero] at this
  exact this

/-- Every `ℚ`-linear partial function on an `FO(ℝ, +, ≤)`-definable domain has an
`FO(ℝ, +, ≤)`-definable graph. -/
private theorem isRealAddDefinable_graph_of_isQLinear {n q : ℕ}
    {f : (Fin n → ℝ) →. (Fin q → ℝ)} (hdom : IsRealAddDefinable f.Dom)
    (hlin : IsQLinear f) : IsRealAddDefinable (graphSet f) := by
  rw [isQLinear_iff] at hlin
  rcases hlin with ⟨M, v, hMv⟩
  have hdom_pre :
      IsRealAddDefinable { w : Fin (n + q) → ℝ | (fun i ↦ w (Fin.castAdd q i)) ∈ f.Dom } := by
    rw [isRealAddDefinable_iff] at hdom ⊢
    exact hdom.preimage_comp (Fin.castAdd q)
  let eqCs : List (LinConstraint (n + q)) :=
    (List.finRange q).map fun j ↦
      ⟨Fin.addCases (fun i ↦ M j i) (fun k ↦ if k = j then -1 else 0), .eq, -v j⟩
  have heq_poly : IsPolyhedralConvex (polyhedralSolutionSet eqCs) :=
    isPolyhedralConvex_iff.mpr ⟨eqCs, rfl⟩
  have hgraph_eq : graphSet f =
      { w : Fin (n + q) → ℝ | (fun i ↦ w (Fin.castAdd q i)) ∈ f.Dom } ∩
      polyhedralSolutionSet eqCs := by
    ext w
    simp only [mem_graphSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      mem_polyhedralSolutionSet_iff, eqCs, List.mem_map, List.mem_finRange, true_and,
      forall_exists_index, forall_apply_eq_imp_iff]
    have hsum : ∀ j : Fin q,
        ∑ k : Fin (n + q),
          ((Fin.addCases (fun i ↦ M j i) (fun k ↦ if k = j then -1 else 0) k : ℚ) : ℝ) * w k =
        (ratMatToReal M *ᵥ (fun i ↦ w (Fin.castAdd q i))) j - w (Fin.natAdd n j) := by
      intro j
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, Matrix.mulVec, dotProduct,
        ratMatToReal_apply]
      have hsecond :
          ∑ k : Fin q, (((if k = j then (-1 : ℚ) else 0) : ℚ) : ℝ) * w (Fin.natAdd n k) =
            -w (Fin.natAdd n j) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsecond]; ring
    constructor
    · intro hmem
      have hdom_w : (fun i ↦ w (Fin.castAdd q i)) ∈ f.Dom :=
        (PFun.mem_dom f _).mpr ⟨_, hmem⟩
      refine ⟨hdom_w, fun j ↦ ?_⟩
      have heq_y : (fun k ↦ w (Fin.natAdd n k)) =
          ratMatToReal M *ᵥ (fun i ↦ w (Fin.castAdd q i)) + ratVecToReal v :=
        Part.mem_unique hmem (hMv _ hdom_w)
      have hj := congr_fun heq_y j
      simp only [LinConstraint.holds_iff, CmpOp.eval_eq, hsum, Rat.cast_neg]
      simp only [Pi.add_apply, ratVecToReal_apply] at hj
      linarith
    · rintro ⟨hdom_w, heqs⟩
      have hmem_lin := hMv _ hdom_w
      have heq_y : (fun k ↦ w (Fin.natAdd n k)) =
          ratMatToReal M *ᵥ (fun i ↦ w (Fin.castAdd q i)) + ratVecToReal v := by
        ext j
        have hj := heqs j
        simp only [LinConstraint.holds_iff, CmpOp.eval_eq, hsum, Rat.cast_neg] at hj
        simp only [Pi.add_apply, ratVecToReal_apply]
        linarith
      rwa [heq_y]
  rw [hgraph_eq]
  exact hdom_pre.inter heq_poly.realAddDefinable

/-- **Theorem `thm:real` (Section 3.1, `main.tex:366-406`).**
A partial function `f : ℝ^n →. ℝ^q` is definable in `FO(ℝ, +, ≤)` if and only if it is
`FO(ℝ, +, ≤)`-piecewise `ℚ`-linear. -/
theorem thm_real {n q : ℕ} (f : (Fin n → ℝ) →. (Fin q → ℝ)) :
    IsRealAddDefinableFun f ↔ IsPiecewiseLinear addOrderLang f := by
  classical
  rw [isRealAddDefinableFun_iff, isPiecewiseLinear_iff]
  constructor
  · intro hf
    rw [realAddDefinable_iff_finite_union_polyhedral, isFinitePolyhedralUnion_iff] at hf
    rcases hf with ⟨Cs, hfin, hP, hgraph_eq⟩
    let : Fintype Cs := hfin.fintype
    let e : Fin (Fintype.card Cs) ≃ Cs := (Fintype.equivFin Cs).symm
    let G : Fin (Fintype.card Cs) → Set ((Fin n → ℝ) × (Fin q → ℝ)) :=
      fun idx ↦ { p | Fin.append p.1 p.2 ∈ (e idx).1 }
    have hf_graph : f.graph = ⋃ idx, G idx := by
      ext ⟨x, y⟩
      simp only [PFun.graph, Set.mem_ofPred_eq, Set.mem_iUnion, G]
      rw [← append_mem_graphSet_iff, hgraph_eq, Set.mem_sUnion]
      constructor
      · rintro ⟨C, hC, hmem⟩
        exact ⟨e.symm ⟨C, hC⟩, by simpa using hmem⟩
      · rintro ⟨idx, hmem⟩
        exact ⟨(e idx).1, (e idx).2, hmem⟩
    have hdecomp := graph_union_to_dom_union f G hf_graph
    let D : Fin (Fintype.card Cs) → Set (Fin n → ℝ) := fun idx ↦ domOfGraph (G idx)
    have hD_sub : ∀ idx, D idx ⊆ f.Dom := hdecomp.1
    have hD_graph_poly : ∀ idx, IsPolyhedralConvex (graphSet (f.restrict (hD_sub idx))) := by
      intro idx
      have heq_set : graphSet (f.restrict (hD_sub idx)) = (e idx).1 := by
        ext w
        have hgi := hdecomp.2.2 idx (hD_sub idx)
        have h1 : w ∈ graphSet (f.restrict (hD_sub idx)) ↔
            ((fun i ↦ w (Fin.castAdd q i)), (fun j ↦ w (Fin.natAdd n j))) ∈
              (f.restrict (hD_sub idx)).graph := by
          rw [mem_graphSet_iff]; rfl
        rw [h1, ← hgi]
        simp only [G, Set.mem_ofPred_eq, append_left_right_eq]
      rw [heq_set]
      exact hP (e idx).1 (e idx).2
    have hD_lin : ∀ idx, IsRealAddDefinable (D idx) ∧ IsQLinear (f.restrict (hD_sub idx)) := by
      intro idx
      have hcore := isQLinear_of_isPolyhedralConvex_graph (f.restrict (hD_sub idx))
        (hD_graph_poly idx)
      rw [PFun.dom_restrict] at hcore
      exact ⟨hcore.1.realAddDefinable, hcore.2⟩
    rcases exists_disjoint_partition_of_finite_cover
      (fun S : Set (Fin n → ℝ) ↦ IsRealAddDefinable S)
      (IsRealAddDefinable.empty n)
      (fun _ _ h₁ h₂ ↦ h₁.union h₂)
      (fun _ _ h₁ h₂ ↦ h₁.sdiff h₂)
      D (fun idx ↦ (hD_lin idx).1) with ⟨P, hP_part, hP_def, hP_sub⟩
    rw [← hdecomp.2.1] at hP_part
    have hP_dp : IsDefinablePartition addOrderLang P f.Dom :=
      isDefinablePartition_iff.mpr ⟨hP_part, fun X hX ↦ isRealAddDefinable_iff.mp (hP_def X hX)⟩
    refine ⟨P, hP_dp, fun X hX ↦ ?_⟩
    rcases hP_sub X hX with ⟨idx, hX_sub⟩
    have hlin_idx := (isQLinear_restrict_iff (hD_sub idx)).mp (hD_lin idx).2
    rw [isQLinear_restrict_iff]
    rcases hlin_idx with ⟨M, v, hMv⟩
    exact ⟨M, v, fun a ha ↦ hMv a (hX_sub ha)⟩
  · rintro ⟨P, hP, hlin⟩
    have hP_fp := isFinitePartition_iff.mp hP.isFinitePartition
    have hP_def := (isDefinablePartition_iff.mp hP).2
    have hgraph_eq : graphSet f = ⋃ X ∈ P,
        { w : Fin (n + q) → ℝ |
          (fun i ↦ w (Fin.castAdd q i)) ∈ X ∧
          (fun j ↦ w (Fin.natAdd n j)) ∈ f (fun i ↦ w (Fin.castAdd q i)) } := by
      ext w
      simp only [mem_graphSet_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      constructor
      · intro hw
        have hdom : (fun i ↦ w (Fin.castAdd q i)) ∈ f.Dom := (PFun.mem_dom f _).mpr ⟨_, hw⟩
        rw [← hP_fp.2.2.2, Set.mem_sUnion] at hdom
        rcases hdom with ⟨X, hXP, hxX⟩
        exact ⟨X, hXP, hxX, hw⟩
      · rintro ⟨_, _, _, hw⟩
        exact hw
    rw [hgraph_eq, isRealAddDefinable_iff]
    let : Fintype P := hP_fp.1.fintype
    have : (⋃ X ∈ P, { w : Fin (n + q) → ℝ |
          (fun i ↦ w (Fin.castAdd q i)) ∈ X ∧
          (fun j ↦ w (Fin.natAdd n j)) ∈ f (fun i ↦ w (Fin.castAdd q i)) }) =
        ⋃ X : P, graphSet (f.restrict (hP.subset_of_mem X.2)) := by
      ext w
      simp only [Set.mem_iUnion, mem_graphSet_iff, PFun.mem_restrict, Set.mem_ofPred_eq,
        Subtype.exists, exists_prop]
    rw [this]
    refine Set.definable_iUnion_of_finite fun X ↦ ?_
    have hdomX : IsRealAddDefinable (f.restrict (hP.subset_of_mem X.2)).Dom := by
      rw [PFun.dom_restrict, isRealAddDefinable_iff]
      exact hP_def X.1 X.2
    exact isRealAddDefinable_iff.mp
      (isRealAddDefinable_graph_of_isQLinear hdomX (hlin X.1 X.2))

end Papers.arxiv_2607_05701
