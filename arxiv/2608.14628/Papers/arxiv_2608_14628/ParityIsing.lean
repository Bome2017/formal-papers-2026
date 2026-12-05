module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khallil Berrekkal, Joanna A.
   Ellis-Monaghan, Merijn Moody, Clélia de Mulatier, "A formal framework for higher-order spin
   models via hypergraphs, polymatroids, and the Tutte polynomial", arXiv:2608.14628,
   https://arxiv.org/abs/2608.14628v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_14628.IncidenceMatroid
public import Papers.arxiv_2608_14628.PolymatroidRank

/-!
# Parity Ising Interaction Family, Deletion–Contraction, and Graphs with Blisters

Section 5.2 (excluding §5.2.1 in `IncidenceMatroid.lean`) of `arXiv:2608.14628v1`: Prop. 5.5,
Cor. 5.6 (repaired `exp(2 * g_e) - 1` + counterexample), Prop. 5.12, and §5.2.3 (blisters).
-/

public section

namespace Papers.arxiv_2608_14628

open Finset

/-! ### 0. Shared `ZMod 2` Parity and Multiset Helpers -/

private lemma zmod2_add_eq_zero_iff' (a b : ZMod 2) : a + b = 0 ↔ a = b := by revert a b; decide

private lemma zmod2_sum_add_sum_eq_symmDiff {α : Type*} [DecidableEq α]
    (X Y : Finset α) (f : α → ZMod 2) :
    (∑ x ∈ X, f x) + (∑ x ∈ Y, f x) = ∑ x ∈ symmDiff X Y, f x := by
  have hX := (Finset.sum_sdiff (f := f) (Finset.inter_subset_left : X ∩ Y ⊆ X)).symm
  have hY := (Finset.sum_sdiff (f := f) (Finset.inter_subset_right : X ∩ Y ⊆ Y)).symm
  rw [Finset.sdiff_inter_self_left] at hX; rw [Finset.sdiff_inter_self_right] at hY
  have h2 : ∀ z : ZMod 2, z + z = 0 := fun z ↦ by fin_cases z <;> rfl
  rw [hX, hY, show symmDiff X Y = (X \ Y) ∪ (Y \ X) from rfl, Finset.sum_union
    (Finset.disjoint_left.mpr fun _ hx hy ↦ (mem_sdiff.mp hy).2 (mem_sdiff.mp hx).1)]
  calc _ = (∑ x ∈ X \ Y, f x) + (∑ x ∈ Y \ X, f x) + ∑ x ∈ X ∩ Y, (f x + f x) := by
        rw [Finset.sum_add_distrib]; abel
    _ = _ := by simp [h2]

private lemma boolParityIsing_evalMultiset_finset {α : Type*} (A : Finset α) (s : α → ZMod 2) :
    boolParityIsingFamily.evalMultiset (A.val.map s) = if (∑ x ∈ A, s x) = 0 then 1 else 0 := by
  rw [boolParityIsingFamily_evalMultiset]; rfl

private lemma sum_pmap_eq_sum {α β : Type*} [AddCommMonoid β] {p : α → Prop} (A : Finset α)
    (f : ∀ a, p a → β) (hA : ∀ a ∈ A.val, p a) (g : α → β)
    (hg : ∀ a (ha : a ∈ A), f a (hA a ha) = g a) : (A.val.pmap f hA).sum = ∑ a ∈ A, g a := by
  have h1 : A.val.pmap f hA = A.val.map g := by
    rw [← Multiset.pmap_eq_map _ g A.val hA]; exact Multiset.pmap_congr A.val fun a ha _ _ ↦ hg a ha
  rw [h1]; rfl

private lemma sum_subtype_filter_mem {α β : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid β]
    (p : α → Prop) [DecidablePred p] (A : Finset α) (hp : ∀ a ∈ A, p a)
    (s : {a : α // p a} → β) (f : α → β) (hf : ∀ (a : α) (h : p a), s ⟨a, h⟩ = f a) :
    ∑ x ∈ Finset.univ.filter (fun x : {a : α // p a} ↦ x.1 ∈ A), s x = ∑ a ∈ A, f a :=
  Finset.sum_bij (fun x _ ↦ x.1) (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun a ha ↦ ⟨⟨a, hp a ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩)
    (fun x _ ↦ hf x.1 x.2)

private lemma pmap_eq_of_multiset_eq {α β : Type*} {p q : α → Prop} {m₁ m₂ : Multiset α}
    (hm : m₁ = m₂) (h₁ : ∀ a ∈ m₁, p a) (h₂ : ∀ a ∈ m₂, q a) (f : ∀ a, p a → β)
    (g : ∀ a, q a → β) (hfg : ∀ a (hp : p a) (hq : q a), f a hp = g a hq) :
    m₁.pmap f h₁ = m₂.pmap g h₂ := by subst hm; exact Multiset.pmap_congr m₁ fun a _ ↦ hfg a

/-! ### 1. Properties of `boolParityIsingFamily` (Proposition 5.5) -/

/-- Proposition 5.5 (`prop:mcib_properties`, part 1): `boolParityIsingFamily` is group–coset. -/
theorem boolParityIsing_isGroupCoset : boolParityIsingFamily.IsGroupCoset := by
  refine InteractionFamily.isGroupCoset_of_addSubgroup fun k ↦ ?_
  let sumHom : (Fin k → ZMod 2) →+ ZMod 2 :=
    { toFun := fun s ↦ ∑ i : Fin k, s i, map_zero' := by simp,
      map_add' := fun _ _ ↦ Finset.sum_add_distrib }
  refine ⟨sumHom.ker, ?_⟩; ext s
  simp only [InteractionFamily.mem_solutionSet, boolParityIsingFamily_phi, SetLike.mem_coe,
    AddMonoidHom.mem_ker, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sumHom]
  split_ifs with h <;> [exact iff_of_true rfl h; exact iff_of_false zero_ne_one h]

/-- Prop. 5.5 (`prop:mcib_properties`, part 2): `boolParityIsingFamily` is globally satisfiable. -/
theorem boolParityIsing_isGloballySatisfiable : boolParityIsingFamily.IsGloballySatisfiable :=
  (InteractionFamily.isGloballySatisfiable_iff _).mpr ⟨0, fun _ ↦ by simp⟩

private lemma boolParityIsingDecomp_sum_extendSigma (k k' : ℕ) (hk : k ≤ k') (A : Finset (Fin k')) :
    ∃ A' : Finset {j : Fin k' // j ∉ (boolParityIsingDecomp k).depCast hk},
      ∀ s : {j : Fin k' // j ∉ (boolParityIsingDecomp k).depCast hk} → ZMod 2,
        ∑ j ∈ A, (boolParityIsingDecomp k).extendSigma hk s j = ∑ x ∈ A', s x := by
  classical
  let d := boolParityIsingDecomp k
  let A_rem : Finset {j : Fin k' // j ∉ d.depCast hk} := Finset.univ.filter fun x ↦ x.1 ∈ A
  cases k with
  | zero =>
    have hdep0 : d.depCast hk = ∅ := by ext j; simp [FuncDecomp.mem_depCast]
    exact ⟨A_rem, fun s ↦ (sum_subtype_filter_mem _ A (fun j _ ↦ hdep0 ▸ Finset.notMem_empty j) s
      _ fun j hj ↦ (d.extendSigma_of_notMem hk s hj).symm).symm⟩
  | succ n =>
    let j₀ : Fin k' := Fin.castLE hk (Fin.last n)
    have hdep_eq : d.depCast hk = {j₀} := by
      ext j; simp [d, FuncDecomp.mem_depCast, boolParityIsingDecomp_succ_dep, j₀, eq_comm]
    have hj₀_dep : (Fin.last n : Fin (n + 1)) ∈ d.dep := by simp [d, boolParityIsingDecomp_succ_dep]
    let I_sub : Finset {j : Fin k' // j ∉ d.depCast hk} := Finset.univ.filter fun x ↦ x.1.1 < n
    have hsum_I (s : {j : Fin k' // j ∉ d.depCast hk} → ZMod 2) :
        d.extendSigma hk s j₀ = ∑ x ∈ I_sub, s x := by
      change d.extendSigma hk s (Fin.castLE hk (Fin.last n)) = _
      rw [d.extendSigma_of_mem_dep hk s hj₀_dep]; dsimp only [d]
      rw [boolParityIsingDecomp_succ_sigma]
      refine Finset.sum_bij (fun i _ ↦ ⟨Fin.castLE hk i.1, d.castLE_indep_notMem_depCast hk
          ((boolParityIsingDecomp_succ_indep n).symm ▸ i.2)⟩)
        (fun i _ ↦ mem_filter.mpr ⟨mem_univ _, by
          have := i.1.isLt; have : i.1.1 ≠ n := fun h ↦ (mem_erase.mp i.2).1 (Fin.ext h)
          change i.1.1 < n; omega⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (Fin.ext (congrArg (fun z : {j : Fin k' // _} ↦ z.1.1) h)))
        (fun x hx ↦ ⟨⟨⟨x.1.1, by have := (mem_filter.mp hx).2; omega⟩, by
          simp only [mem_erase, ne_eq, Fin.ext_iff, mem_univ, and_true]
          have := (mem_filter.mp hx).2; change x.1.1 ≠ n; omega⟩,
          mem_univ _, Subtype.ext (Fin.ext rfl)⟩) (fun _ _ ↦ rfl)
    by_cases hj₀ : j₀ ∈ A
    · refine ⟨symmDiff A_rem I_sub, fun s ↦ ?_⟩
      rw [← zmod2_sum_add_sum_eq_symmDiff, ← hsum_I s, ← Finset.sum_erase_add A _ hj₀]; congr 1
      have hsub_eq : A_rem = Finset.univ.filter (fun x : {j : Fin k' // _} ↦ x.1 ∈ A.erase j₀) := by
        ext x; simp only [A_rem, mem_filter, mem_univ, true_and, mem_erase]
        exact ⟨fun hx ↦ ⟨fun h ↦ x.2 (Eq.mpr (congrArg (x.1 ∈ ·) hdep_eq)
          (mem_singleton.mpr h)), hx⟩, fun hx ↦ hx.2⟩
      rw [hsub_eq]; exact (sum_subtype_filter_mem _ (A.erase j₀) (fun j hj ↦ by
        rw [hdep_eq]; simp [(mem_erase.mp hj).1]) s
        _ fun j hj ↦ (d.extendSigma_of_notMem hk s hj).symm).symm
    · exact ⟨A_rem, fun s ↦ (sum_subtype_filter_mem _ A (fun j hj ↦ by
        rw [hdep_eq, mem_singleton]; exact fun h ↦ hj₀ (h ▸ hj)) s
        _ fun j hj ↦ (d.extendSigma_of_notMem hk s hj).symm).symm⟩

/-- Prop. 5.5 (`prop:mcib_properties`, part 4): `boolParityIsingFamily` is contraction-closed. -/
theorem boolParityIsing_isContractionClosed : boolParityIsingFamily.IsContractionClosed := by
  refine InteractionFamily.contractionClosed_of_decomp
    (by rw [Nat.card_eq_fintype_card, ZMod.card]; norm_num) boolParityIsing_isFuncRepr fun k ↦
      ⟨boolParityIsingDecomp k, boolParityIsingFamily.isContractionClosedAt_of_exists _
        fun k' hk A _ ↦ ?_⟩
  obtain ⟨A', hA'⟩ := boolParityIsingDecomp_sum_extendSigma k k' hk A
  exact ⟨A', fun s ↦ by simp only [boolParityIsing_evalMultiset_finset, hA' s]⟩

/-- Contraction-closure of `boolParityIsingFamily` specialized to any decomposition `d`. -/
lemma boolParityIsing_isContractionClosedAt {k : ℕ} (d : FuncDecomp boolParityIsingFamily k) :
    boolParityIsingFamily.IsContractionClosedAt d :=
  (boolParityIsingFamily.isContractionClosed_iff.mp boolParityIsing_isContractionClosed).2 k d

/-- Prop. 5.5 (`prop:mcib_properties`): `boolParityIsingFamily` satisfies all four properties. -/
theorem boolParityIsing_properties :
    boolParityIsingFamily.IsFuncRepr ∧ boolParityIsingFamily.IsContractionClosed ∧
      boolParityIsingFamily.IsGroupCoset ∧ boolParityIsingFamily.IsGloballySatisfiable :=
  ⟨boolParityIsing_isFuncRepr, boolParityIsing_isContractionClosed,
    boolParityIsing_isGroupCoset, boolParityIsing_isGloballySatisfiable⟩

/-- Polymatroid–matroid identification for `boolParityIsingFamily` on loopless hypergraphs. -/
theorem boolParityIsing_toPolymatroid_eq_ofMatroid {V E : Type*} [DecidableEq V] [DecidableEq E]
    {H : MultisetHypergraph V E} (hH : H.IsLoopless)
    (hq : 1 < Nat.card (ZMod 2) := by rw [Nat.card_eq_fintype_card, ZMod.card]; norm_num) :
    boolParityIsingFamily.toPolymatroid hq boolParityIsing_isContractionClosed
        boolParityIsing_isGroupCoset hH = Polymatroid.ofMatroid (binaryIncidenceMatroid H) := by
  refine Polymatroid.ext (by rw [InteractionFamily.toPolymatroid_ground,
    Polymatroid.ofMatroid_ground, binaryIncidenceMatroid_ground]) fun X hX ↦ ?_
  rw [InteractionFamily.toPolymatroid_ground] at hX
  let A : Finset E := (H.edges.finite_toSet.subset hX).toFinset
  have hAX : (A : Set E) = X := by ext e; simp [A]
  rw [← hAX, InteractionFamily.toPolymatroid_rk_coe, Polymatroid.ofMatroid_rk]
  have hrk2 := boolParityIsing_rankFunc_eq_incidenceMatroid H (fun e he ↦ hX (hAX ▸ he))
  rw [InteractionFamily.rankFunc_eq_natRank_of_contractionClosed hq
    boolParityIsing_isContractionClosed hH A, WithTop.coe_inj] at hrk2; exact_mod_cast hrk2

/-! ### 2. Partition Function Relation and Corollary 5.6 (`cor:isingdelcon`) -/

private lemma parityIsing_evalMultiset_eq_boolParityIsing (m : Multiset ℤˣ) :
    parityIsingFamily.evalMultiset m =
      2 * boolParityIsingFamily.evalMultiset (m.map paritySpinEquiv) - 1 := by
  induction m using Multiset.induction_on with
  | empty => rw [parityIsingFamily_evalMultiset, Multiset.map_zero,
      boolParityIsingFamily_evalMultiset]; norm_num
  | @cons x m ih =>
    rw [parityIsingFamily_evalMultiset, Multiset.map_cons, Multiset.prod_cons,
      ← parityIsingFamily_evalMultiset m, ih, Multiset.map_cons,
      boolParityIsingFamily_evalMultiset, boolParityIsingFamily_evalMultiset, Multiset.sum_cons]
    rcases Int.units_eq_one_or x with rfl | rfl
    · simp only [Units.val_one, Int.cast_one, one_mul, paritySpinEquiv_one, zero_add]
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, paritySpinEquiv_neg_one]
      have h01 : (m.map paritySpinEquiv).sum = 0 ∨ (m.map paritySpinEquiv).sum = 1 := by
        generalize (m.map paritySpinEquiv).sum = r; fin_cases r <;> [left; right] <;> rfl
      rcases h01 with hr | hr <;> simp [hr, show (1 + 0 : ZMod 2) = 1 from rfl,
        show (1 + 1 : ZMod 2) = 0 from rfl] <;> norm_num

/-- Partition function correspondence between `parityIsingFamily` and `boolParityIsingFamily`. -/
theorem parityIsing_partitionFunction_eq_boolParityIsing {V E : Type*} [DecidableEq E]
    (H : MultisetHypergraph V E) (g : E → ℂ) :
    (parityIsingFamily.inducedModel H).partitionFunction g = Complex.exp (- ∑ e ∈ H.edges, g e) *
      (boolParityIsingFamily.inducedModel H).partitionFunction (fun e ↦ 2 * g e) := by
  classical
  rw [HypergraphicalModel.partitionFunction_eq_sum, HypergraphicalModel.partitionFunction_eq_sum,
    Finset.mul_sum]
  let equivSpin : (H.verts → ℤˣ) ≃ (H.verts → ZMod 2) := Equiv.piCongrRight fun _ ↦ paritySpinEquiv
  refine Fintype.sum_equiv equivSpin _ _ fun s ↦ ?_
  rw [← Finset.sum_neg_distrib, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  have hmap : (H.restrictState he s).map paritySpinEquiv = H.restrictState he (equivSpin s) := by
    rw [H.restrictState_def he s, H.restrictState_def he (equivSpin s), Multiset.map_pmap]; rfl
  rw [InteractionFamily.inducedModel_phi_of_mem _ H he s,
    InteractionFamily.inducedModel_phi_of_mem _ H he (equivSpin s),
    parityIsing_evalMultiset_eq_boolParityIsing, hmap, ← Complex.exp_add]; congr 1; ring

/-- Repaired Cor. 5.6 (`cor:isingdelcon`): deletion–contraction with `exp(2 * g_e) - 1`. -/
theorem parityIsing_partitionFunction_delcon {V E : Type*} [DecidableEq V] [DecidableEq E]
    {H : MultisetHypergraph V E} (hH : H.IsLoopless) {e : E} (he : e ∈ H.edges)
    (d : FuncDecomp boolParityIsingFamily (H.inc e).card)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) (g : E → ℂ) :
    (parityIsingFamily.inducedModel H).partitionFunction g = Complex.exp (-g e) *
      ((parityIsingFamily.inducedModel (H.eraseEdge e)).partitionFunction g +
        (Complex.exp (2 * g e) - 1) * (parityIsingFamily.inducedModel
          (d.contractHypergraph (boolParityIsing_isContractionClosedAt d)
            hH he enum)).partitionFunction g) := by
  let H' := d.contractHypergraph (boolParityIsing_isContractionClosedAt d) hH he enum
  have hdelcon :=
    d.partitionFunction_delcon boolParityIsing_isContractionClosed hH he enum (2 * g ·)
  rw [d.contractModel_eq_inducedModel] at hdelcon
  rw [parityIsing_partitionFunction_eq_boolParityIsing H g, hdelcon,
    show Complex.exp (- ∑ f ∈ H.edges, g f) =
      Complex.exp (-g e) * Complex.exp (- ∑ f ∈ H.edges.erase e, g f) by
      rw [← Finset.add_sum_erase H.edges g he, neg_add, Complex.exp_add], mul_assoc]
  congr 1; rw [mul_add, parityIsing_partitionFunction_eq_boolParityIsing (H.eraseEdge e) g,
    H.eraseEdge_edges, parityIsing_partitionFunction_eq_boolParityIsing H' g,
    d.contractHypergraph_edges]; ring

/-- Counterexample to unamended Cor. 5.6 (`mainaxv.tex:1414`, factor `exp(g_e) - 1`) on `Unit`. -/
theorem parityIsing_delcon_unamended_counterexample :
    ∃ (H : MultisetHypergraph Unit Unit) (hH : H.IsLoopless) (he : () ∈ H.edges)
      (d : FuncDecomp boolParityIsingFamily (H.inc ()).card)
      (enum : Fin (H.inc ()).card ≃ H.edgeVerts ()) (g : Unit → ℂ),
      (parityIsingFamily.inducedModel H).partitionFunction g ≠ Complex.exp (-g ()) *
        ((parityIsingFamily.inducedModel (H.eraseEdge ())).partitionFunction g +
          (Complex.exp (g ()) - 1) * (parityIsingFamily.inducedModel
            (d.contractHypergraph (boolParityIsing_isContractionClosedAt d)
              hH he enum)).partitionFunction g) := by
  let H : MultisetHypergraph Unit Unit :=
    { verts := Finset.univ, edges := Finset.univ, inc := fun _ ↦ ({()} : Multiset Unit),
      inc_subset_verts := fun _ _ _ _ ↦ Finset.mem_univ _,
      inc_eq_zero_of_notMem := fun e he ↦ (he (Finset.mem_univ e)).elim }
  have hH : H.IsLoopless :=
    (MultisetHypergraph.isLoopless_iff H).mpr fun _ _ ↦ Multiset.nodup_singleton ()
  have he : () ∈ H.edges := Finset.mem_univ ()
  let d := boolParityIsingDecomp (H.inc ()).card
  let enum : Fin (H.inc ()).card ≃ H.edgeVerts () := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, H.edgeVerts_def,
      Multiset.toFinset_card_of_nodup ((H.isLoopless_iff.mp hH) () he)])
  let g : Unit → ℂ := fun _ ↦ 1
  refine ⟨H, hH, he, d, enum, g, fun heq ↦ ?_⟩
  rw [parityIsing_partitionFunction_delcon hH he d enum g] at heq
  have hcancel := add_left_cancel (mul_left_cancel₀ (Complex.exp_ne_zero (-g ())) heq)
  have hZ_ne : (parityIsingFamily.inducedModel (d.contractHypergraph
      (boolParityIsing_isContractionClosedAt d) hH he enum)).partitionFunction g ≠ 0 :=
    HypergraphicalModel.partitionFunction_ne_zero_of_real _ g fun f hf _ ↦ by
      rw [d.contractHypergraph_edges] at hf; simp [H] at hf
  have hexp1 : Complex.exp (1 : ℂ) = 1 := mul_right_cancel₀ (Complex.exp_ne_zero 1) (by
    rw [← Complex.exp_add, show (1 : ℂ) + 1 = 2 * g () by simp [g]; norm_num]
    simpa [g] using sub_left_inj.mp (mul_right_cancel₀ hZ_ne hcancel))
  have hre := congrArg Complex.re hexp1
  rw [← Complex.ofReal_one, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_re] at hre
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

/-! ### 3. Induced Contraction and Pivot Dependence (Proposition 5.12 & Remark) -/

/-- Pivot-based symmetric difference `f Δ_v e := (f Δ e) \ {v}` if `v ∈ f`, else `f`. -/
def pivotSymmDiff {V : Type*} [DecidableEq V] (f e : Finset V) (v : V) : Finset V :=
  if v ∈ f then (symmDiff f e).erase v else f

/-- Definitional unfolding of `pivotSymmDiff`. -/
lemma pivotSymmDiff_def {V : Type*} [DecidableEq V] (f e : Finset V) (v : V) :
    pivotSymmDiff f e v = if v ∈ f then (symmDiff f e).erase v else f := by rfl

/-- Evaluation of `pivotSymmDiff f e v` when `v ∈ f`. -/
@[simp] lemma pivotSymmDiff_of_mem {V : Type*} [DecidableEq V] {f e : Finset V} {v : V}
    (hv : v ∈ f) : pivotSymmDiff f e v = (symmDiff f e).erase v := ite_eq_left_iff.mpr (absurd hv)

/-- Evaluation of `pivotSymmDiff f e v` when `v ∉ f`. -/
@[simp] lemma pivotSymmDiff_of_notMem {V : Type*} [DecidableEq V] {f e : Finset V} {v : V}
    (hv : v ∉ f) : pivotSymmDiff f e v = f := ite_eq_right_iff.mpr fun h ↦ (hv h).elim

/-- The pivot vertex `v` never belongs to `pivotSymmDiff f e v`. -/
@[simp] lemma notMem_pivotSymmDiff {V : Type*} [DecidableEq V] (f e : Finset V) (v : V) :
    v ∉ pivotSymmDiff f e v := by by_cases hv : v ∈ f <;> simp [hv]

/-- `pivotSymmDiff f e v` is always contained in `(f ∪ e) \ {v}`. -/
lemma pivotSymmDiff_subset {V : Type*} [DecidableEq V] (f e : Finset V) (v : V) :
    pivotSymmDiff f e v ⊆ (f ∪ e) \ {v} := by
  intro w hw; rw [Finset.mem_sdiff, Finset.mem_singleton]
  by_cases hv : v ∈ f
  · rw [pivotSymmDiff_of_mem hv, Finset.mem_erase, Finset.mem_symmDiff] at hw
    exact ⟨by rcases hw.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h], hw.1⟩
  · rw [pivotSymmDiff_of_notMem hv] at hw; exact ⟨mem_union_left e hw, fun h ↦ hv (h ▸ hw)⟩

private lemma boolParityIsingDecomp_dep_of_eq {m n : ℕ} (h : m = n + 1) :
    (boolParityIsingDecomp m).dep = {Fin.cast h.symm (Fin.last n)} := by
      subst h; simp [boolParityIsingDecomp_succ_dep]

/-- Enumeration `Fin (H.inc e).card ≃ H.edgeVerts e` placing `v` as the dependent vertex. -/
noncomputable def boolParityIsingPivotDecomp {V E : Type*} [DecidableEq V]
    {H : MultisetHypergraph V E} (hH : H.IsLoopless) {e : E} (he : e ∈ H.edges)
    {v : V} (hv : v ∈ H.edgeVerts e) : Fin (H.inc e).card ≃ H.edgeVerts e :=
  let hnd := (H.isLoopless_iff.mp hH) e he
  let hpos : 0 < (H.inc e).card := by
    rw [← Multiset.toFinset_card_of_nodup hnd, ← H.edgeVerts_def]; exact Finset.card_pos.mpr ⟨v, hv⟩
  let hcard : (H.inc e).card = ((H.inc e).card - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  let enum₀ : Fin (H.inc e).card ≃ H.edgeVerts e := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, H.edgeVerts_def, Multiset.toFinset_card_of_nodup hnd])
  enum₀.trans (Equiv.swap (enum₀ (Fin.cast hcard.symm (Fin.last ((H.inc e).card - 1)))) ⟨v, hv⟩)

/-- Under `boolParityIsingPivotDecomp hH he hv`, the dependent vertex set is `{v}`. -/
@[simp] lemma boolParityIsingPivotDecomp_depVerts {V E : Type*} [DecidableEq V]
    {H : MultisetHypergraph V E} (hH : H.IsLoopless) {e : E} (he : e ∈ H.edges)
    {v : V} (hv : v ∈ H.edgeVerts e) :
    (boolParityIsingDecomp (H.inc e).card).depVerts (boolParityIsingPivotDecomp hH he hv) =
      {v} := by
  have hnd := (H.isLoopless_iff.mp hH) e he
  have hpos : 0 < (H.inc e).card := by
    rw [← Multiset.toFinset_card_of_nodup hnd, ← H.edgeVerts_def]; exact Finset.card_pos.mpr ⟨v, hv⟩
  have hcard : (H.inc e).card = ((H.inc e).card - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  ext w; rw [FuncDecomp.mem_depVerts, boolParityIsingDecomp_dep_of_eq hcard, Finset.mem_singleton]
  exact ⟨fun ⟨_, hi, h⟩ ↦ by subst h; rw [mem_singleton.mp hi]; simp [boolParityIsingPivotDecomp],
    fun h ↦ ⟨Fin.cast hcard.symm (Fin.last ((H.inc e).card - 1)), mem_singleton_self _,
      by subst h; simp [boolParityIsingPivotDecomp]⟩⟩

private lemma indepVerts_eq_erase_of_depVerts_singleton {V E S : Type*} [DecidableEq V]
    {I : InteractionFamily S} {H : MultisetHypergraph V E} {e : E}
    (d : FuncDecomp I (H.inc e).card) (enum : Fin (H.inc e).card ≃ H.edgeVerts e)
    {v : V} (hdep : d.depVerts enum = {v}) : d.indepVerts enum = (H.edgeVerts e).erase v := by
  ext w; have hdisj := d.disjoint_indepVerts_depVerts enum
  have hunion := d.indepVerts_union_depVerts enum; rw [Finset.mem_erase]
  refine ⟨fun hw ↦ ⟨?_, hunion ▸ Finset.mem_union_left _ hw⟩, fun ⟨hne, hw⟩ ↦ ?_⟩
  · have hnd := Finset.disjoint_left.mp hdisj hw; rwa [hdep, Finset.mem_singleton] at hnd
  · rw [← hunion, Finset.mem_union, hdep, Finset.mem_singleton] at hw; exact hw.resolve_right hne

private lemma pivotSymmDiff_subset_sdiff {V E S : Type*} [DecidableEq V]
    {I : InteractionFamily S} {H : MultisetHypergraph V E} {e f : E} (he : e ∈ H.edges)
    (hf : f ∈ H.edges) (d : FuncDecomp I (H.inc e).card)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {v : V} (hdep : d.depVerts enum = {v}) :
    pivotSymmDiff (H.edgeVerts f) (H.edgeVerts e) v ⊆ H.verts \ d.depVerts enum := by
  intro w hw; have hsub := pivotSymmDiff_subset (H.edgeVerts f) (H.edgeVerts e) v hw
  rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union] at hsub
  rw [Finset.mem_sdiff, hdep, Finset.mem_singleton]; refine ⟨?_, hsub.2⟩
  rcases hsub.1 with hwf | hwe
  · exact H.inc_subset_verts hf ((H.mem_edgeVerts f w).mp hwf)
  · exact H.inc_subset_verts he ((H.mem_edgeVerts e w).mp hwe)

private lemma sigmaVerts_eq_sum_erase {V E : Type*} [DecidableEq V]
    {H : MultisetHypergraph V E} {e : E} (d : FuncDecomp boolParityIsingFamily (H.inc e).card)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {v : V} (hdep : d.depVerts enum = {v})
    (sI : d.indepVerts enum → ZMod 2) (hv_dep : v ∈ d.depVerts enum) (g : V → ZMod 2)
    (hg : ∀ w (hw : w ∈ d.indepVerts enum), sI ⟨w, hw⟩ = g w) :
    d.sigmaVerts enum sI ⟨v, hv_dep⟩ = ∑ w ∈ (H.edgeVerts e).erase v, g w := by
  let tI : d.indep → ZMod 2 := fun i ↦
    sI ⟨(enum i.1).1, (d.mem_indepVerts enum _).mpr ⟨i.1, i.2, rfl⟩⟩
  have hphi := d.phi_extend_eq_one tI; rw [boolParityIsingFamily_phi] at hphi
  have hsum0 : ∑ i : Fin (H.inc e).card, d.extend tI i = 0 := by
    by_contra hne; rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim] at hphi; exact zero_ne_one hphi
  have hsplit : (∑ i ∈ d.indep, d.extend tI i) + (∑ j ∈ d.dep, d.extend tI j) = 0 := by
    rw [← Finset.sum_union d.disjoint, d.union_univ]; exact hsum0
  let j₀ : Fin (H.inc e).card := enum.symm ⟨v, d.depVerts_subset_edgeVerts enum hv_dep⟩
  have hj₀ : j₀ ∈ d.dep := d.enum_symm_mem_dep enum hv_dep
  obtain ⟨j₁, hj₁⟩ := Finset.card_eq_one.mp
    (by rw [← d.card_depVerts_eq enum, hdep, Finset.card_singleton] : #d.dep = 1)
  have hdep_eq : d.dep = {j₀} := (Finset.mem_singleton.mp (hj₁ ▸ hj₀)) ▸ hj₁
  have hsum_dep : ∑ j ∈ d.dep, d.extend tI j = d.sigmaVerts enum sI ⟨v, hv_dep⟩ := by
    rw [hdep_eq, Finset.sum_singleton, d.extend_of_mem_dep tI hj₀, FuncDecomp.sigmaVerts_def]
  have hsum_indep : ∑ i ∈ d.indep, d.extend tI i = ∑ w ∈ (H.edgeVerts e).erase v, g w := by
    rw [← indepVerts_eq_erase_of_depVerts_singleton d enum hdep, ← Finset.sum_attach d.indep]
    exact Finset.sum_bij (fun i _ ↦ (enum i.1).1)
      (fun i _ ↦ (d.mem_indepVerts enum _).mpr ⟨i.1, i.2, rfl⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (enum.injective (Subtype.ext h)))
      (fun w hw ↦ let ⟨i, hi, hei⟩ := (d.mem_indepVerts enum w).mp hw
        ⟨⟨i, hi⟩, mem_attach _ _, hei⟩)
      (fun i _ ↦ by rw [d.extend_of_mem_indep tI i.2]; exact hg _ _)
  rw [hsum_dep, hsum_indep, zmod2_add_eq_zero_iff'] at hsplit; exact hsplit.symm

private lemma restrictedPhi_eq_pivotSymmDiff_eval {V E : Type*} [DecidableEq V] [DecidableEq E]
    {H : MultisetHypergraph V E} (hH : H.IsLoopless) {e : E} (he : e ∈ H.edges)
    (d : FuncDecomp boolParityIsingFamily (H.inc e).card)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {v : V} (hdep : d.depVerts enum = {v})
    {f : E} (hf : f ∈ H.edges.erase e) (s' : (H.verts \ d.depVerts enum : Finset V) → ZMod 2) :
    d.restrictedPhi he enum f s' = boolParityIsingFamily.evalMultiset
      ((pivotSymmDiff (H.edgeVerts f) (H.edgeVerts e) v).val.pmap (fun w hw ↦ s' ⟨w, hw⟩)
        (pivotSymmDiff_subset_sdiff he (Finset.mem_erase.mp hf).2 d enum hdep)) := by
  classical
  have hfH : f ∈ H.edges := (Finset.mem_erase.mp hf).2
  have hinc_f : H.inc f = (H.edgeVerts f).val := by
    rw [H.edgeVerts_def, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr ((H.isLoopless_iff.mp hH) f hfH)]
  let A := pivotSymmDiff (H.edgeVerts f) (H.edgeVerts e) v
  have hA_sub := pivotSymmDiff_subset_sdiff he hfH d enum hdep
  let sExt : V → ZMod 2 := fun w ↦ if hw : w ∈ H.verts \ d.depVerts enum then s' ⟨w, hw⟩ else 0
  let gV : V → ZMod 2 := fun w ↦ if w = v then ∑ u ∈ (H.edgeVerts e).erase v, sExt u else sExt w
  have hsum_f : ((H.inc f).pmap (fun w hw ↦ d.extendVerts he enum s' ⟨w, hw⟩)
      (H.inc_subset_verts hfH)).sum = ∑ w ∈ A, sExt w := by
    rw [pmap_eq_of_multiset_eq hinc_f (H.inc_subset_verts hfH)
        (fun w hw ↦ H.inc_subset_verts hfH ((H.mem_edgeVerts f w).mp hw))
        (fun w hw ↦ d.extendVerts he enum s' ⟨w, hw⟩)
        (fun w hw ↦ d.extendVerts he enum s' ⟨w, hw⟩) fun _ _ _ ↦ rfl,
      sum_pmap_eq_sum (H.edgeVerts f) _ _ gV fun w hw ↦ ?_]
    · by_cases hv : v ∈ H.edgeVerts f
      · have hA_def : A = symmDiff ((H.edgeVerts f).erase v) ((H.edgeVerts e).erase v) := by
          dsimp only [A]; rw [pivotSymmDiff_of_mem hv]; ext w; simp [Finset.mem_symmDiff]; tauto
        rw [← Finset.add_sum_erase (H.edgeVerts f) gV hv, show gV v =
            ∑ u ∈ (H.edgeVerts e).erase v, sExt u from ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
          Finset.sum_congr rfl fun w hw ↦ ite_eq_right_iff.mpr fun h ↦
            ((Finset.mem_erase.mp hw).1 h).elim, add_comm, zmod2_sum_add_sum_eq_symmDiff, hA_def]
      · rw [show A = H.edgeVerts f from pivotSymmDiff_of_notMem hv]
        exact Finset.sum_congr rfl fun w hw ↦ ite_eq_right_iff.mpr fun h ↦ (hv (h ▸ hw)).elim
    · have hwV := H.inc_subset_verts hfH ((H.mem_edgeVerts f w).mp hw)
      dsimp only [gV]; split_ifs with hwv
      · subst hwv; have hv_dep : w ∈ d.depVerts enum := hdep ▸ Finset.mem_singleton_self w
        rw [d.extendVerts_of_mem he enum s' hv_dep]
        exact sigmaVerts_eq_sum_erase d enum hdep _ hv_dep sExt fun u hu ↦ by
          dsimp only [sExt]
          rw [dite_eq_left_of_eq_true (eq_true (d.indepVerts_subset_sdiff_depVerts he enum hu))]
      · have hwD : w ∉ d.depVerts enum := by rw [hdep, Finset.mem_singleton]; exact hwv
        rw [d.extendVerts_of_notMem he enum s' hwD]
        dsimp only [sExt]; rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_sdiff.mpr ⟨hwV, hwD⟩))]
  rw [d.restrictedPhi_apply, InteractionFamily.inducedModel_phi_of_mem _ H hfH,
    H.restrictState_def hfH, boolParityIsingFamily_evalMultiset, boolParityIsingFamily_evalMultiset,
    hsum_f, sum_pmap_eq_sum A (fun w hw ↦ s' ⟨w, hw⟩) hA_sub sExt fun w hw ↦ by
      dsimp only [sExt]; rw [dite_eq_left_of_eq_true (eq_true (hA_sub hw))]]

/-- Proposition 5.12 (`def:parity_contraction`): for any `(d, enum)` of `boolParityIsingFamily`
at `e ∈ H.edges` with `d.depVerts enum = {v}`, contracting `e` maps `f ∈ H.edges.erase e` to
`pivotSymmDiff (H.edgeVerts f) (H.edgeVerts e) v`. -/
theorem boolParityIsing_contractEdgeVerts_eq_pivotSymmDiff {V E : Type*}
    [DecidableEq V] [DecidableEq E] {H : MultisetHypergraph V E} (hH : H.IsLoopless)
    {e : E} (he : e ∈ H.edges) (d : FuncDecomp boolParityIsingFamily (H.inc e).card)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {v : V} (hdep : d.depVerts enum = {v})
    {f : E} (hf : f ∈ H.edges.erase e) :
    d.contractEdgeVerts (boolParityIsing_isContractionClosedAt d) hH he enum f =
      pivotSymmDiff (H.edgeVerts f) (H.edgeVerts e) v := by
  have hA_sub := pivotSymmDiff_subset_sdiff he (Finset.mem_erase.mp hf).2 d enum hdep
  let A := pivotSymmDiff (H.edgeVerts f) (H.edgeVerts e) v
  by_cases hne : A.Nonempty
  · obtain ⟨w₀, hw₀⟩ := hne
    let s₀ : (H.verts \ d.depVerts enum : Finset V) → ZMod 2 := fun _ ↦ 0
    let s₁ : (H.verts \ d.depVerts enum : Finset V) → ZMod 2 := fun x ↦ if x.1 = w₀ then 1 else 0
    have hval₀ : d.restrictedPhi he enum f s₀ = 1 := by
      rw [restrictedPhi_eq_pivotSymmDiff_eval hH he d enum hdep hf s₀,
        boolParityIsingFamily_evalMultiset, sum_pmap_eq_sum A (fun w hw ↦ s₀ ⟨w, hw⟩) _
        (fun _ ↦ (0 : ZMod 2)) fun _ _ ↦ rfl]; simp
    have hval₁ : d.restrictedPhi he enum f s₁ = 0 := by
      rw [restrictedPhi_eq_pivotSymmDiff_eval hH he d enum hdep hf s₁,
        boolParityIsingFamily_evalMultiset, sum_pmap_eq_sum A (fun w hw ↦ s₁ ⟨w, hw⟩) _
        (fun w ↦ if w = w₀ then (1 : ZMod 2) else 0) fun _ _ ↦ rfl,
        Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ (h hw₀).elim]
      exact ite_eq_right_iff.mpr fun h ↦ ((by decide : (1 : ZMod 2) ≠ 0) h).elim
    exact d.contractEdgeVerts_eq_of_nonconst (boolParityIsing_isContractionClosedAt d)
      hH he enum hf (fun ⟨_, hc⟩ ↦ one_ne_zero (hval₀.symm.trans ((hc s₀).trans (hc s₁).symm)
        |>.trans hval₁)) hA_sub fun s' ↦ restrictedPhi_eq_pivotSymmDiff_eval hH he d enum hdep hf s'
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hconst : ∃ c : ℂ, ∀ s' : (H.verts \ d.depVerts enum : Finset V) → ZMod 2,
        d.restrictedPhi he enum f s' = c := ⟨1, fun s' ↦ by
      rw [restrictedPhi_eq_pivotSymmDiff_eval hH he d enum hdep hf s']
      have hpm0 : A.val.pmap (fun w hw ↦ s' ⟨w, hw⟩) hA_sub = 0 :=
        Multiset.eq_zero_iff_forall_notMem.mpr fun _ hx ↦
          let ⟨w, hw, _⟩ := Multiset.mem_pmap.mp hx; Finset.notMem_empty w (hne ▸ hw)
      rw [hpm0, InteractionFamily.evalMultiset_zero, boolParityIsingFamily_phi]; simp⟩
    rw [d.contractEdgeVerts_of_const (boolParityIsing_isContractionClosedAt d) hH he enum f hconst]
    exact hne.symm

/-- Vertex set of the contracted hypergraph under pivot `v`: `H.verts.erase v`. -/
lemma boolParityIsing_contractHypergraph_verts {V E : Type*}
    [DecidableEq V] [DecidableEq E] {H : MultisetHypergraph V E} (hH : H.IsLoopless)
    {e : E} (he : e ∈ H.edges) (d : FuncDecomp boolParityIsingFamily (H.inc e).card)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {v : V} (hdep : d.depVerts enum = {v}) :
    (d.contractHypergraph (boolParityIsing_isContractionClosedAt d) hH he enum).verts =
      H.verts.erase v := by rw [d.contractHypergraph_verts, hdep, Finset.sdiff_singleton_eq_erase]

/-- Incidence multiset of `f ∈ H.edges.erase e` in the contracted hypergraph under pivot `v`. -/
lemma boolParityIsing_contractHypergraph_inc_of_mem {V E : Type*}
    [DecidableEq V] [DecidableEq E] {H : MultisetHypergraph V E} (hH : H.IsLoopless)
    {e : E} (he : e ∈ H.edges) (d : FuncDecomp boolParityIsingFamily (H.inc e).card)
    (enum : Fin (H.inc e).card ≃ H.edgeVerts e) {v : V} (hdep : d.depVerts enum = {v})
    {f : E} (hf : f ∈ H.edges.erase e) :
    (d.contractHypergraph (boolParityIsing_isContractionClosedAt d) hH he enum).inc f =
      (pivotSymmDiff (H.edgeVerts f) (H.edgeVerts e) v).val := by
  rw [d.contractHypergraph_inc_of_mem _ hH he enum hf,
    boolParityIsing_contractEdgeVerts_eq_pivotSymmDiff hH he d enum hdep hf]

/-- Equal `boolParityIsingFamily` partition functions across decompositions of `e`. -/
theorem boolParityIsing_contractHypergraph_partitionFunction_eq {V E : Type*}
    [DecidableEq V] [DecidableEq E] {H : MultisetHypergraph V E} (hH : H.IsLoopless)
    {e : E} (he : e ∈ H.edges) (d₁ : FuncDecomp boolParityIsingFamily (H.inc e).card)
    (enum₁ : Fin (H.inc e).card ≃ H.edgeVerts e)
    (d₂ : FuncDecomp boolParityIsingFamily (H.inc e).card)
    (enum₂ : Fin (H.inc e).card ≃ H.edgeVerts e) (g : E → ℂ) :
    (boolParityIsingFamily.inducedModel (d₁.contractHypergraph
      (boolParityIsing_isContractionClosedAt d₁) hH he enum₁)).partitionFunction g =
      (boolParityIsingFamily.inducedModel (d₂.contractHypergraph
        (boolParityIsing_isContractionClosedAt d₂) hH he enum₂)).partitionFunction g := by
  let H₁ := d₁.contractHypergraph (boolParityIsing_isContractionClosedAt d₁) hH he enum₁
  let H₂ := d₂.contractHypergraph (boolParityIsing_isContractionClosedAt d₂) hH he enum₂
  rw [(boolParityIsingFamily.inducedModel H₁).partitionFunction_eq_evalRankPoly
      (boolParityIsingFamily_isBoolean.inducedModel H₁) g,
    (boolParityIsingFamily.inducedModel H₂).partitionFunction_eq_evalRankPoly
      (boolParityIsingFamily_isBoolean.inducedModel H₂) g,
    HypergraphicalModel.evalRankPoly_def, HypergraphicalModel.evalRankPoly_def,
    d₁.contractHypergraph_edges, d₂.contractHypergraph_edges]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hc₁ := d₁.countingFunc_insert_eq_contractModel boolParityIsing_isContractionClosed hH he
    enum₁ (Finset.mem_powerset.mp hA)
  have hc₂ := d₂.countingFunc_insert_eq_contractModel boolParityIsing_isContractionClosed hH he
    enum₂ (Finset.mem_powerset.mp hA)
  rw [d₁.contractModel_eq_inducedModel] at hc₁; rw [d₂.contractModel_eq_inducedModel] at hc₂
  rw [← hc₁, ← hc₂]

/-- Pivot dependence (`mainaxv.tex:1518–1520`): contracting `e = {0, 1, 2}` at `0` vs `1` gives
non-isomorphic hypergraphs with equal partition functions. -/
theorem parityIsing_pivot_dependence_example :
    ∃ (H : MultisetHypergraph (Fin 3) (Fin 3)) (hH : H.IsLoopless) (he : (0 : Fin 3) ∈ H.edges)
      (d₀ : FuncDecomp boolParityIsingFamily (H.inc 0).card)
      (enum₀ : Fin (H.inc 0).card ≃ H.edgeVerts 0)
      (d₁ : FuncDecomp boolParityIsingFamily (H.inc 0).card)
      (enum₁ : Fin (H.inc 0).card ≃ H.edgeVerts 0),
      H.edgeVerts 0 = {0, 1, 2} ∧ H.edgeVerts 1 = {0, 1} ∧ H.edgeVerts 2 = {0, 2} ∧
        d₀.depVerts enum₀ = {0} ∧ d₁.depVerts enum₁ = {1} ∧ IsEmpty (HypergraphIso
          (d₀.contractHypergraph (boolParityIsing_isContractionClosedAt d₀) hH he enum₀)
          (d₁.contractHypergraph (boolParityIsing_isContractionClosedAt d₁) hH he enum₁)) ∧
        ∀ g : Fin 3 → ℂ, (boolParityIsingFamily.inducedModel (d₀.contractHypergraph
            (boolParityIsing_isContractionClosedAt d₀) hH he enum₀)).partitionFunction g =
          (boolParityIsingFamily.inducedModel (d₁.contractHypergraph
            (boolParityIsing_isContractionClosedAt d₁) hH he enum₁)).partitionFunction g := by
  let H : MultisetHypergraph (Fin 3) (Fin 3) :=
    { verts := Finset.univ, edges := Finset.univ
      inc := fun i ↦ if i = 0 then ({0, 1, 2} : Finset (Fin 3)).val
        else if i = 1 then ({0, 1} : Finset (Fin 3)).val else ({0, 2} : Finset (Fin 3)).val
      inc_subset_verts := fun _ _ _ _ ↦ Finset.mem_univ _
      inc_eq_zero_of_notMem := fun e he ↦ (he (Finset.mem_univ e)).elim }
  have hH : H.IsLoopless := (MultisetHypergraph.isLoopless_iff H).mpr fun e _ ↦ by
    fin_cases e <;> [exact ({0, 1, 2} : Finset (Fin 3)).nodup;
      exact ({0, 1} : Finset (Fin 3)).nodup; exact ({0, 2} : Finset (Fin 3)).nodup]
  have he : (0 : Fin 3) ∈ H.edges := Finset.mem_univ _
  have hev0 : H.edgeVerts 0 = {0, 1, 2} :=
    H.edgeVerts_def 0 ▸ ({0, 1, 2} : Finset (Fin 3)).val_toFinset
  have hev1 : H.edgeVerts 1 = {0, 1} := H.edgeVerts_def 1 ▸ ({0, 1} : Finset (Fin 3)).val_toFinset
  have hev2 : H.edgeVerts 2 = {0, 2} := H.edgeVerts_def 2 ▸ ({0, 2} : Finset (Fin 3)).val_toFinset
  let d₀ := boolParityIsingDecomp (H.inc 0).card
  let enum₀ := boolParityIsingPivotDecomp hH he (by rw [hev0]; simp : (0 : Fin 3) ∈ H.edgeVerts 0)
  let enum₁ := boolParityIsingPivotDecomp hH he (by rw [hev0]; simp : (1 : Fin 3) ∈ H.edgeVerts 0)
  have hdep₀ : d₀.depVerts enum₀ = {0} := boolParityIsingPivotDecomp_depVerts hH he _
  have hdep₁ : d₀.depVerts enum₁ = {1} := boolParityIsingPivotDecomp_depVerts hH he _
  let H₀ := d₀.contractHypergraph (boolParityIsing_isContractionClosedAt d₀) hH he enum₀
  let H₁ := d₀.contractHypergraph (boolParityIsing_isContractionClosedAt d₀) hH he enum₁
  refine ⟨H, hH, he, d₀, enum₀, d₀, enum₁, hev0, hev1, hev2, hdep₀, hdep₁, ⟨fun iso ↦ ?_⟩,
    fun g ↦ boolParityIsing_contractHypergraph_partitionFunction_eq hH he d₀ enum₀ d₀ enum₁ g⟩
  have h2_mem : (2 : Fin 3) ∈ H₁.edges :=
    d₀.contractHypergraph_edges _ hH he enum₁ ▸ Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩
  let a : H₀.edges := iso.edgeEquiv.symm ⟨2, h2_mem⟩
  have hmap := congrArg Multiset.card (iso.map_inc a)
  rw [Multiset.card_pmap, iso.edgeEquiv.apply_symm_apply] at hmap
  change (H₀.inc a.1).card = (H₁.inc 2).card at hmap
  have hcard₁ : (H₁.inc 2).card = 2 := by
    rw [boolParityIsing_contractHypergraph_inc_of_mem hH he d₀ enum₁ hdep₁ h2_mem, hev2, hev0]
    decide
  have ha_mem : a.1 ∈ H.edges.erase 0 := (d₀.contractHypergraph_edges _ hH he enum₀) ▸ a.2
  have hcard₀ : (H₀.inc a.1).card = 1 := by
    rw [boolParityIsing_contractHypergraph_inc_of_mem hH he d₀ enum₀ hdep₀ ha_mem, hev0]
    have : a.1 ≠ 0 := (Finset.mem_erase.mp ha_mem).1
    rcases (by have := a.1.isLt; omega : a.1 = 1 ∨ a.1 = 2) with h1 | h2 <;>
      [rw [h1, hev1]; rw [h2, hev2]] <;> decide
  omega

/-! ### 4. Graphs with Blisters and External Fields (Section 5.2.3, Def. 5.14 & Prop. 5.15) -/

namespace MultisetHypergraph

/-- Def. 5.14: `H` is a loopless graph with blisters if loopless and every edge has size 1 or 2. -/
def IsGraphWithBlisters {V E : Type*} (H : MultisetHypergraph V E) : Prop :=
  H.IsLoopless ∧ ∀ e ∈ H.edges, (H.inc e).card = 1 ∨ (H.inc e).card = 2

/-- Characterization of `MultisetHypergraph.IsGraphWithBlisters`. -/
@[simp] lemma isGraphWithBlisters_iff {V E : Type*} (H : MultisetHypergraph V E) :
    H.IsGraphWithBlisters ↔
      H.IsLoopless ∧ ∀ e ∈ H.edges, (H.inc e).card = 1 ∨ (H.inc e).card = 2 := by rfl

/-- Extract looplessness from `MultisetHypergraph.IsGraphWithBlisters`. -/
lemma IsGraphWithBlisters.isLoopless {V E : Type*} {H : MultisetHypergraph V E}
    (hH : H.IsGraphWithBlisters) : H.IsLoopless := (H.isGraphWithBlisters_iff.mp hH).1

end MultisetHypergraph

private lemma parityIsing_phi_of_inc_singleton {V E : Type*} [DecidableEq E]
    {H : MultisetHypergraph V E} {b : E} (hb : b ∈ H.edges) {v : H.verts}
    (hinc : H.inc b = {v.1}) (s : H.verts → ℤˣ) :
    (parityIsingFamily.inducedModel H).phi b s = ((s v : ℤ) : ℂ) := by
  rw [InteractionFamily.inducedModel_phi_of_mem _ H hb s, parityIsingFamily_evalMultiset,
    H.restrictState_def hb s, pmap_eq_of_multiset_eq (show H.inc b = v.1 ::ₘ 0 from hinc)
      (H.inc_subset_verts hb) (fun _ hw ↦ H.inc_subset_verts hb (hinc ▸ hw))
      (fun w hw ↦ s ⟨w, hw⟩) (fun w hw ↦ s ⟨w, hw⟩) fun _ _ _ ↦ rfl,
    Multiset.pmap_cons, Multiset.pmap_zero, Multiset.map_cons, Multiset.map_zero,
    Multiset.prod_cons, Multiset.prod_zero, mul_one]

private lemma parityIsing_phi_of_edgeVerts_pair {V E : Type*} [DecidableEq V] [DecidableEq E]
    {H : MultisetHypergraph V E} (hH : H.IsLoopless) {e : E} (he : e ∈ H.edges) {u v : H.verts}
    (huv : u ≠ v) (hvert : H.edgeVerts e = {u.1, v.1}) (s : H.verts → ℤˣ) :
    (parityIsingFamily.inducedModel H).phi e s = ((s u : ℤ) : ℂ) * ((s v : ℤ) : ℂ) := by
  have huv' : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
  have hinc : H.inc e = u.1 ::ₘ v.1 ::ₘ 0 := by
    rw [← Multiset.dedup_eq_self.mpr ((H.isLoopless_iff.mp hH) e he), ← Multiset.toFinset_val,
      ← H.edgeVerts_def, hvert, Finset.insert_val_of_notMem (by simp [huv']), Finset.singleton_val]
    rfl
  rw [InteractionFamily.inducedModel_phi_of_mem _ H he s, parityIsingFamily_evalMultiset,
    H.restrictState_def he s, pmap_eq_of_multiset_eq hinc (H.inc_subset_verts he)
      (fun _ hw ↦ H.inc_subset_verts he (hinc ▸ hw)) (fun w hw ↦ s ⟨w, hw⟩)
      (fun w hw ↦ s ⟨w, hw⟩) fun _ _ _ ↦ rfl, Multiset.pmap_cons, Multiset.pmap_cons,
    Multiset.pmap_zero, Multiset.map_cons, Multiset.map_cons, Multiset.map_zero,
    Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_zero, mul_one]

/-- Maximum-entropy distribution (`mainaxv.tex:1530–1533`) under explicit endpoint maps. -/
theorem graphWithBlisters_maxEntDist_eq {V E : Type*} [DecidableEq V] [DecidableEq E]
    {H : MultisetHypergraph V E} (hH : H.IsGraphWithBlisters)
    (vb : ∀ b ∈ H.edges.filter (fun e ↦ (H.inc e).card = 1), H.verts)
    (ue ve : ∀ e ∈ H.edges.filter (fun e ↦ (H.inc e).card = 2), H.verts)
    (hvb : ∀ b hb, H.inc b = {(vb b hb).1})
    (hueve : ∀ e he, ue e he ≠ ve e he ∧ H.edgeVerts e = {(ue e he).1, (ve e he).1})
    (g : E → ℂ) (s : H.verts → ℤˣ) : (parityIsingFamily.inducedModel H).maxEntDist g s =
      ((parityIsingFamily.inducedModel H).partitionFunction g)⁻¹ *
        (∏ b ∈ (H.edges.filter (fun e ↦ (H.inc e).card = 1)).attach,
          Complex.exp (g b.1 * ((s (vb b.1 b.2) : ℤ) : ℂ))) *
        (∏ e ∈ (H.edges.filter (fun e ↦ (H.inc e).card = 2)).attach,
          Complex.exp (g e.1 * ((s (ue e.1 e.2) : ℤ) : ℂ) * ((s (ve e.1 e.2) : ℤ) : ℂ))) := by
  rw [HypergraphicalModel.maxEntDist_def, div_eq_inv_mul,
    ← Finset.prod_filter_mul_prod_filter_not H.edges (fun e ↦ (H.inc e).card = 1), ← mul_assoc]
  have hfilter2 : H.edges.filter (fun e ↦ ¬ (H.inc e).card = 1) =
      H.edges.filter (fun e ↦ (H.inc e).card = 2) := by
    ext e; simp only [Finset.mem_filter, and_congr_right_iff]; intro he
    have := (H.isGraphWithBlisters_iff.mp hH).2 e he; constructor <;> intro <;> omega
  rw [hfilter2]; congr 1
  · congr 1; rw [← Finset.prod_attach (H.edges.filter (fun e ↦ (H.inc e).card = 1))]
    exact Finset.prod_congr rfl fun b _ ↦
      by rw [parityIsing_phi_of_inc_singleton (Finset.mem_filter.mp b.2).1 (hvb b.1 b.2) s]
  · rw [← Finset.prod_attach (H.edges.filter (fun e ↦ (H.inc e).card = 2))]
    exact Finset.prod_congr rfl fun e _ ↦ by
      have hp := hueve e.1 e.2
      rw [parityIsing_phi_of_edgeVerts_pair hH.isLoopless (mem_filter.mp e.2).1 hp.1 hp.2 s,
        mul_assoc]

/-- Maximum-entropy distribution (`mainaxv.tex:1530–1533`) for any loopless graph with blisters. -/
theorem graphWithBlisters_maxEntDist {V E : Type*} [DecidableEq V] [DecidableEq E]
    {H : MultisetHypergraph V E} (hH : H.IsGraphWithBlisters) :
    ∃ (vb : ∀ b ∈ H.edges.filter (fun e ↦ (H.inc e).card = 1), H.verts)
      (ue ve : ∀ e ∈ H.edges.filter (fun e ↦ (H.inc e).card = 2), H.verts),
      (∀ b hb, H.inc b = {(vb b hb).1}) ∧
      (∀ e he, ue e he ≠ ve e he ∧ H.edgeVerts e = {(ue e he).1, (ve e he).1}) ∧
      ∀ (g : E → ℂ) (s : H.verts → ℤˣ), (parityIsingFamily.inducedModel H).maxEntDist g s =
        ((parityIsingFamily.inducedModel H).partitionFunction g)⁻¹ *
          (∏ b ∈ (H.edges.filter (fun e ↦ (H.inc e).card = 1)).attach,
            Complex.exp (g b.1 * ((s (vb b.1 b.2) : ℤ) : ℂ))) *
          (∏ e ∈ (H.edges.filter (fun e ↦ (H.inc e).card = 2)).attach,
            Complex.exp (g e.1 * ((s (ue e.1 e.2) : ℤ) : ℂ) * ((s (ve e.1 e.2) : ℤ) : ℂ))) := by
  classical
  have hex_b : ∀ b ∈ H.edges.filter (fun e ↦ (H.inc e).card = 1), ∃ v : H.verts, H.inc b = {v.1} :=
    fun b hb ↦ let ⟨hbE, hbc⟩ := Finset.mem_filter.mp hb; let ⟨v, hv⟩ := Multiset.card_eq_one.mp hbc
      ⟨⟨v, H.inc_subset_verts hbE (hv ▸ Multiset.mem_singleton_self v)⟩, hv⟩
  let vb : ∀ b ∈ H.edges.filter (fun e ↦ (H.inc e).card = 1), H.verts :=
    fun b hb ↦ Classical.choose (hex_b b hb)
  have hvb : ∀ b hb, H.inc b = {(vb b hb).1} := fun b hb ↦ Classical.choose_spec (hex_b b hb)
  have hex_e : ∀ e ∈ H.edges.filter (fun x ↦ (H.inc x).card = 2),
      ∃ p : H.verts × H.verts, p.1 ≠ p.2 ∧ H.edgeVerts e = {p.1.1, p.2.1} := fun e he ↦ by
    obtain ⟨heE, hec⟩ := Finset.mem_filter.mp he
    have hcard : #(H.edgeVerts e) = 2 := by rw [H.edgeVerts_def,
      Multiset.toFinset_card_of_nodup ((H.isLoopless_iff.mp hH.isLoopless) e heE), hec]
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hcard
    exact ⟨(⟨a, H.inc_subset_verts heE ((H.mem_edgeVerts e a).mp (heq ▸ by simp))⟩,
        ⟨b, H.inc_subset_verts heE ((H.mem_edgeVerts e b).mp (heq ▸ by simp))⟩),
      fun h ↦ hab (congrArg Subtype.val h), heq⟩
  let ue : ∀ e ∈ H.edges.filter (fun x ↦ (H.inc x).card = 2), H.verts :=
    fun e he ↦ (Classical.choose (hex_e e he)).1
  let ve : ∀ e ∈ H.edges.filter (fun x ↦ (H.inc x).card = 2), H.verts :=
    fun e he ↦ (Classical.choose (hex_e e he)).2
  have hueve : ∀ e he, ue e he ≠ ve e he ∧ H.edgeVerts e = {(ue e he).1, (ve e he).1} :=
    fun e he ↦ Classical.choose_spec (hex_e e he)
  exact ⟨vb, ue, ve, hvb, hueve, graphWithBlisters_maxEntDist_eq hH vb ue ve hvb hueve⟩

private lemma pivotSymmDiff_pair_image_swap {V : Type*} [DecidableEq V] (F : Finset V) {u v : V}
    (huv : u ≠ v) : (pivotSymmDiff F ({u, v} : Finset V) u).image (Equiv.swap u v) =
      pivotSymmDiff F ({u, v} : Finset V) v := by
  ext x; rw [Finset.mem_image]; constructor
  · rintro ⟨y, hy, rfl⟩
    by_cases hyu : y = u <;> by_cases hyv : y = v <;>
      by_cases hu : u ∈ F <;> by_cases hv : v ∈ F <;>
      simp_all [pivotSymmDiff, Finset.mem_symmDiff, huv.symm, Equiv.swap_apply_of_ne_of_ne]
  · intro hx; refine ⟨Equiv.swap u v x, ?_, Equiv.swap_apply_self u v x⟩
    by_cases hxu : x = u <;> by_cases hxv : x = v <;>
      by_cases hu : u ∈ F <;> by_cases hv : v ∈ F <;>
      simp_all [pivotSymmDiff, Finset.mem_symmDiff, huv.symm, Equiv.swap_apply_of_ne_of_ne]

private lemma swap_mem_contract_verts {V E : Type*} [DecidableEq V] [DecidableEq E]
    {H : MultisetHypergraph V E} (hH : H.IsLoopless) {e : E} (he : e ∈ H.edges) {u v : V}
    (huv : u ≠ v) (huV : u ∈ H.verts) (d₁ : FuncDecomp boolParityIsingFamily (H.inc e).card)
    (enum₁ : Fin (H.inc e).card ≃ H.edgeVerts e) (hd₁ : d₁.depVerts enum₁ = {u})
    (d₂ : FuncDecomp boolParityIsingFamily (H.inc e).card)
    (enum₂ : Fin (H.inc e).card ≃ H.edgeVerts e) (hd₂ : d₂.depVerts enum₂ = {v}) {x : V}
    (hx : x ∈ (d₁.contractHypergraph (boolParityIsing_isContractionClosedAt d₁)
      hH he enum₁).verts) : Equiv.swap u v x ∈ (d₂.contractHypergraph
        (boolParityIsing_isContractionClosedAt d₂) hH he enum₂).verts := by
  rw [boolParityIsing_contractHypergraph_verts hH he d₁ enum₁ hd₁, Finset.mem_erase] at hx
  rw [boolParityIsing_contractHypergraph_verts hH he d₂ enum₂ hd₂, Finset.mem_erase]
  by_cases hxv : x = v
  · subst hxv; rw [Equiv.swap_apply_right]; exact ⟨huv, huV⟩
  · rw [Equiv.swap_apply_of_ne_of_ne hx.1 hxv]; exact ⟨hxv, hx.2⟩

/-- Prop. 5.15 (`prop:blister_unique`): pivot contractions at `u` and `v` are isomorphic. -/
noncomputable def blister_contraction_pivot_iso {V E : Type*} [DecidableEq V] [DecidableEq E]
    {H : MultisetHypergraph V E} (hH : H.IsGraphWithBlisters) {e : E} (he : e ∈ H.edges) {u v : V}
    (huv : u ≠ v) (heuv : H.edgeVerts e = {u, v})
    (d_u : FuncDecomp boolParityIsingFamily (H.inc e).card)
    (enum_u : Fin (H.inc e).card ≃ H.edgeVerts e) (hdu : d_u.depVerts enum_u = {u})
    (d_v : FuncDecomp boolParityIsingFamily (H.inc e).card)
    (enum_v : Fin (H.inc e).card ≃ H.edgeVerts e) (hdv : d_v.depVerts enum_v = {v}) :
    HypergraphIso
      (d_u.contractHypergraph (boolParityIsing_isContractionClosedAt d_u) hH.isLoopless he enum_u)
      (d_v.contractHypergraph (boolParityIsing_isContractionClosedAt d_v)
        hH.isLoopless he enum_v) :=
  let huV : u ∈ H.verts := H.inc_subset_verts he ((H.mem_edgeVerts e u).mp (heuv ▸ by simp))
  let hvV : v ∈ H.verts := H.inc_subset_verts he ((H.mem_edgeVerts e v).mp (heuv ▸ by simp))
  let H_u := d_u.contractHypergraph (boolParityIsing_isContractionClosedAt d_u)
    hH.isLoopless he enum_u
  let H_v := d_v.contractHypergraph (boolParityIsing_isContractionClosedAt d_v)
    hH.isLoopless he enum_v
  have he_u : H_u.edges = H.edges.erase e := d_u.contractHypergraph_edges _ hH.isLoopless he enum_u
  have he_v : H_v.edges = H.edges.erase e := d_v.contractHypergraph_edges _ hH.isLoopless he enum_v
  { vertEquiv :=
      { toFun := fun x ↦ ⟨Equiv.swap u v x.1,
          swap_mem_contract_verts hH.isLoopless he huv huV d_u enum_u hdu d_v enum_v hdv x.2⟩
        invFun := fun y ↦ ⟨Equiv.swap u v y.1, by
          have hy := swap_mem_contract_verts hH.isLoopless he huv.symm hvV
            d_v enum_v hdv d_u enum_u hdu y.2; rwa [Equiv.swap_comm] at hy⟩
        left_inv := fun _ ↦ Subtype.ext (Equiv.swap_apply_self _ _ _)
        right_inv := fun _ ↦ Subtype.ext (Equiv.swap_apply_self _ _ _) }
    edgeEquiv :=
      { toFun := fun f ↦ ⟨f.1, Eq.mpr (congrArg (f.1 ∈ ·) he_v)
          (Eq.mp (congrArg (f.1 ∈ ·) he_u) f.2)⟩
        invFun := fun f ↦ ⟨f.1, Eq.mpr (congrArg (f.1 ∈ ·) he_u)
          (Eq.mp (congrArg (f.1 ∈ ·) he_v) f.2)⟩
        left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
    map_inc := fun f ↦ by
      have hf : f.1 ∈ H.edges.erase e := Eq.mp (congrArg (f.1 ∈ ·) he_u) f.2
      change Multiset.pmap (fun w _ ↦ Equiv.swap u v w) (H_u.inc f.1) _ = H_v.inc f.1
      rw [Multiset.pmap_eq_map,
        boolParityIsing_contractHypergraph_inc_of_mem hH.isLoopless he d_u enum_u hdu hf,
        boolParityIsing_contractHypergraph_inc_of_mem hH.isLoopless he d_v enum_v hdv hf, heuv,
        ← Multiset.dedup_eq_self.mpr ((pivotSymmDiff (H.edgeVerts f.1) {u, v} u).nodup.map_on
          fun _ _ _ _ h ↦ (Equiv.swap u v).injective h),
        ← Finset.image_val, pivotSymmDiff_pair_image_swap _ huv] }

/-- Vertex bijection of `blister_contraction_pivot_iso` acts by `Equiv.swap u v`. -/
@[simp] lemma blister_contraction_pivot_iso_vertEquiv {V E : Type*} [DecidableEq V] [DecidableEq E]
    {H : MultisetHypergraph V E} (hH : H.IsGraphWithBlisters) {e : E} (he : e ∈ H.edges) {u v : V}
    (huv : u ≠ v) (heuv : H.edgeVerts e = {u, v})
    (d_u : FuncDecomp boolParityIsingFamily (H.inc e).card)
    (enum_u : Fin (H.inc e).card ≃ H.edgeVerts e) (hdu : d_u.depVerts enum_u = {u})
    (d_v : FuncDecomp boolParityIsingFamily (H.inc e).card)
    (enum_v : Fin (H.inc e).card ≃ H.edgeVerts e) (hdv : d_v.depVerts enum_v = {v})
    (x : (d_u.contractHypergraph (boolParityIsing_isContractionClosedAt d_u)
      hH.isLoopless he enum_u).verts) : ((blister_contraction_pivot_iso hH he huv heuv d_u
        enum_u hdu d_v enum_v hdv).vertEquiv x).1 = Equiv.swap u v x.1 := by rfl

/-- Edge bijection of `blister_contraction_pivot_iso` preserves edge indices. -/
@[simp] lemma blister_contraction_pivot_iso_edgeEquiv {V E : Type*} [DecidableEq V] [DecidableEq E]
    {H : MultisetHypergraph V E} (hH : H.IsGraphWithBlisters) {e : E} (he : e ∈ H.edges) {u v : V}
    (huv : u ≠ v) (heuv : H.edgeVerts e = {u, v})
    (d_u : FuncDecomp boolParityIsingFamily (H.inc e).card)
    (enum_u : Fin (H.inc e).card ≃ H.edgeVerts e) (hdu : d_u.depVerts enum_u = {u})
    (d_v : FuncDecomp boolParityIsingFamily (H.inc e).card)
    (enum_v : Fin (H.inc e).card ≃ H.edgeVerts e) (hdv : d_v.depVerts enum_v = {v})
    (f : (d_u.contractHypergraph (boolParityIsing_isContractionClosedAt d_u)
      hH.isLoopless he enum_u).edges) : ((blister_contraction_pivot_iso hH he huv heuv d_u
        enum_u hdu d_v enum_v hdv).edgeEquiv f).1 = f.1 := by rfl

/-- Prop. 5.15 (`mainaxv.tex:1545–1551`): blister `{u} ↦ {v}` and edge `{u, z} ↦ {v, z}`. -/
theorem blister_contraction_transfers_blister {V E : Type*} [DecidableEq V] [DecidableEq E]
    {H : MultisetHypergraph V E} (hH : H.IsLoopless) {e : E} (he : e ∈ H.edges) {u v : V}
    (huv : u ≠ v) (heuv : H.edgeVerts e = {u, v})
    (d_u : FuncDecomp boolParityIsingFamily (H.inc e).card)
    (enum_u : Fin (H.inc e).card ≃ H.edgeVerts e) (hdu : d_u.depVerts enum_u = {u}) :
    (∀ b ∈ H.edges.erase e, H.edgeVerts b = {u} → (d_u.contractHypergraph
      (boolParityIsing_isContractionClosedAt d_u) hH he enum_u).inc b = ({v} : Finset V).val) ∧
    (∀ f ∈ H.edges.erase e, ∀ z : V, z ≠ u → z ≠ v → H.edgeVerts f = {u, z} →
      (d_u.contractHypergraph (boolParityIsing_isContractionClosedAt d_u)
        hH he enum_u).inc f = ({v, z} : Finset V).val) := by
  refine ⟨fun b hb hbu ↦ ?_, fun f hf z hzu hzv hfz ↦ ?_⟩
  · rw [boolParityIsing_contractHypergraph_inc_of_mem hH he d_u enum_u hdu hb,
      hbu, heuv, pivotSymmDiff_of_mem (Finset.mem_singleton_self u)]; congr 1; ext w
    by_cases hwu : w = u <;> by_cases hwv : w = v <;> simp [mem_symmDiff, hwu, hwv, huv, huv.symm]
  · rw [boolParityIsing_contractHypergraph_inc_of_mem hH he d_u enum_u hdu hf,
      hfz, heuv, pivotSymmDiff_of_mem (Finset.mem_insert_self u {z})]; congr 1; ext w
    by_cases hwu : w = u <;> by_cases hwv : w = v <;> by_cases hwz : w = z <;>
      simp [mem_symmDiff, hwu, hwv, hwz, huv, huv.symm, hzu, hzu.symm, hzv, hzv.symm]

/-- Parallel edges `f ≠ e` with `H.edgeVerts f = {u, v}` contract to `0` (`mainaxv.tex:1547`). -/
lemma blister_contraction_parallel_edge {V E : Type*} [DecidableEq V] [DecidableEq E]
    {H : MultisetHypergraph V E} (hH : H.IsLoopless) {e : E} (he : e ∈ H.edges) {u v : V}
    (heuv : H.edgeVerts e = {u, v}) (d_u : FuncDecomp boolParityIsingFamily (H.inc e).card)
    (enum_u : Fin (H.inc e).card ≃ H.edgeVerts e) (hdu : d_u.depVerts enum_u = {u})
    {f : E} (hf : f ∈ H.edges.erase e) (hfuv : H.edgeVerts f = {u, v}) :
    (d_u.contractHypergraph (boolParityIsing_isContractionClosedAt d_u) hH he enum_u).inc f =
      0 := by
  rw [boolParityIsing_contractHypergraph_inc_of_mem hH he d_u enum_u hdu hf, hfuv, heuv,
    pivotSymmDiff_of_mem (Finset.mem_insert_self u {v}), symmDiff_self, Finset.bot_eq_empty,
    Finset.erase_empty, Finset.empty_val]

end Papers.arxiv_2608_14628
