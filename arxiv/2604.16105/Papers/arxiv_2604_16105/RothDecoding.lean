module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eimear Byrne, Alain Couvreur, Lucien
   François, "Decoding Algorithms for Tensor Codes", arXiv:2604.16105 (v1),
   https://arxiv.org/abs/2604.16105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_16105.DecoderAsymptotics
public import PaperLib.InformationTheory.Coding.SingletonBound

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Roth Code Distances, Unique Decoding, and Table 2 Summary Bounds

This module completes the mathematical coverage of Subsection 5.1 (lines 1350–1360) and
Appendix A Table 2 (`\label{fig:sumupalgorithms}`, lines 1717–1752) of Eimear Byrne, Alain
Couvreur, and Lucien François, *"Decoding Algorithms for Tensor Codes"* (`arXiv:2604.16105v1`):

1. **Table 2 Row 4 (`alg:RadicalDecoding`, lines 1738–1740)**:
   - `algRadicalDecWithWeight_eq_some_of_matrixTensorRank_le`: Algorithm 3 on
     $\mathcal{C}_\alpha(\llbracket 0, \mu \rrbracket^2)$ with specified fibre-weight parameter
     $t$ recovers $C$ from $C + E$ whenever $\mathrm{trank}_F(E) \le \min\{t, n - \mu - t - 1\}$.
   - `two_mul_min_add_one_le_minTensorRankDist`: $2\min\{t, n - \mu - t - 1\} + 1 \le
     d_{\mathrm{trank}}(\mathcal{C}_\alpha(\llbracket 0, \mu \rrbracket^2))$.

2. **Roth's Tensor-Rank Distance Theorem (Subsection 3.2 line 423 & Subsection 5.1)**:
   - General proof (`le_matrixTensorRank_of_mem_evalRothCode_rothSupport` and
     `le_tensorRank3_of_mem_rothCode`) showing every nonzero codeword of
     $\mathcal{C}(n, \mu, 3; q)$ has tensor-rank at least $\mu$ over every finite field $F$
     (including $q = 2$ where $[4, 2, 3]_2$ does not exist,
     `not_mem_rothParityPairs_one_two_zmod2`), yielding
     `le_minTensorRankDist_evalRothCode_rothSupport_five` ($5 \le d_{\mathrm{trank}}$ for
     $n \ge 3$).
   - `minTensorRankDist3`: tensor-rank minimum distance of an $F$-subspace of `(F^n)^{\otimes 3}`,
     plus `le_minTensorRankDist3_rothCode_three` ($3 \le d_{\mathrm{trank}}(\mathcal{C}(n,3,3;q))$)
     and `le_minTensorRankDist3_rothCode_five` ($5 \le d_{\mathrm{trank}}(\mathcal{C}(n,5,3;q))$).

3. **Subsection 5.1 / Table 2 Rows 6–7 (`roth3Dec`, `roth5Dec`, error counts)**:
   - `roth3Dec` and `roth3TensorDec`: unique tensor-rank-$\le 1$ decoding for
     $\mathcal{C}(n, 3, 3; q)$ ($n \ge 2$), uniqueness `roth3Dec_add_eq`, and lower bound
     $(q^n - 1)^3 / (q - 1)^2 + 1$ on correctable errors (`natCard_roth3CorrectableErrs_ge`).
   - `roth5Dec` and `roth5TensorDec`: unique tensor-rank-$\le 2$ decoding for
     $\mathcal{C}(n, 5, 3; q)$ ($n \ge 3$), uniqueness `roth5Dec_add_eq`, and Equation (17) lower
     bound on correctable errors (`natCard_roth5CorrectableErrs_ge`).

## Main declarations

- `Papers.arxiv_2604_16105.algRadicalDecWithWeight_eq_some_of_matrixTensorRank_le`,
  `Papers.arxiv_2604_16105.two_mul_min_add_one_le_minTensorRankDist`
- `Papers.arxiv_2604_16105.le_matrixTensorRank_of_mem_evalRothCode_rothSupport`,
  `Papers.arxiv_2604_16105.le_tensorRank3_of_mem_rothCode`,
  `Papers.arxiv_2604_16105.le_minTensorRankDist_evalRothCode_rothSupport_five`
- `Papers.arxiv_2604_16105.minTensorRankDist3`,
  `Papers.arxiv_2604_16105.le_minTensorRankDist3_rothCode_three`,
  `Papers.arxiv_2604_16105.le_minTensorRankDist3_rothCode_five`
- `Papers.arxiv_2604_16105.roth3Dec`, `Papers.arxiv_2604_16105.roth3Dec_add_eq`,
  `Papers.arxiv_2604_16105.roth3TensorDec`, `Papers.arxiv_2604_16105.roth3TensorDec_add_eq`,
  `Papers.arxiv_2604_16105.natCard_roth3CorrectableErrs_ge`
- `Papers.arxiv_2604_16105.roth5Dec`, `Papers.arxiv_2604_16105.roth5Dec_add_eq`,
  `Papers.arxiv_2604_16105.roth5TensorDec`, `Papers.arxiv_2604_16105.roth5TensorDec_add_eq`,
  `Papers.arxiv_2604_16105.natCard_roth5CorrectableErrs_ge`

## Source correspondence

- Subsection 3.2 (line 423), Subsection 5.1 (lines 1350–1360), and Appendix A Table 2
  (`\label{fig:sumupalgorithms}`, lines 1738–1748).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2604_16105

/-! ### Table 2 Row 4 (`alg:RadicalDecoding`, lines 1738–1740) -/

section Table2Row4

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

/-- Helper extracting a support-bounded bivariate linearized polynomial representation from
membership in `evalRothCode α (finIic μ ×ˢ finIic μ)`. -/
private lemma exists_evalBilinear_of_mem_product {n μ : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {C : Matrix (Fin n) (Fin n) L}
    (hC : C ∈ evalRothCode α (finIic (n := n) μ ×ˢ finIic (n := n) μ)) :
    ∃ f : BilinearizedPoly L,
      f.support ⊆ embedNat (finIic (n := n) μ ×ˢ finIic (n := n) μ) ∧
      C = Matrix.of fun i₁ i₂ ↦ evalBilinear F f (α i₁) (α i₂) := by
  rw [evalRothCode_def, Submodule.mem_map] at hC
  obtain ⟨q, hq, hqC⟩ := hC
  change quotEvalEquiv α q = C at hqC
  let f : BilinearizedPoly L := ∑ p ∈ quotSupp q,
    Finsupp.single (p.1.1, p.2.1) ((quotBasis L n).repr q p)
  have hf_supp : f.support ⊆ embedNat (finIic (n := n) μ ×ˢ finIic (n := n) μ) := fun s hs ↦ by
    have hq_supp := (mem_polyRothCode _ q).mp hq
    have hs' : s ∈ (quotSupp q).image (fun p : Fin n × Fin n ↦ (p.1.1, p.2.1)) := by
      by_contra hnot
      apply Finsupp.mem_support_iff.mp hs
      dsimp only [f]; rw [Finset.sum_apply']
      exact Finset.sum_eq_zero fun p hp ↦ by
        rw [Finsupp.single_apply, ite_eq_right_iff]
        exact fun hEq ↦ False.elim (hnot (Finset.mem_image.mpr ⟨p, hp, hEq⟩))
    rcases Finset.mem_image.mp hs' with ⟨p, hp, rfl⟩
    exact (mem_embedNat _ _).mpr ⟨p, hq_supp hp, rfl⟩
  have hq_eq : q = Submodule.Quotient.mk f := by
    conv_lhs => rw [← (quotBasis L n).sum_repr q]
    change _ = (subspaceUXY L n).mkQ f; dsimp only [f]; rw [map_sum]; symm
    rw [Finset.sum_subset (Finset.subset_univ _) (fun p _ hp ↦ by
      rw [Finsupp.notMem_support_iff.mp hp, Finsupp.single_zero, map_zero])]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change Submodule.Quotient.mk (Finsupp.single (p.1.1, p.2.1) ((quotBasis L n).repr q p)) = _
    conv_rhs =>
      rw [quotBasis_apply, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨f, hf_supp, ?_⟩
  ext i₁ i₂; dsimp only [Matrix.of_apply]; rw [← hqC, hq_eq, quotEvalEquiv_mk_apply]

/-- **Table 2 Row 4 (lines 1738–1740)**: If $\mu + 1 < n$, $t \le n - \mu - 1$, $C \in
\mathcal{C}_\alpha(\llbracket 0, \mu \rrbracket^2)$, and $\mathrm{trank}_F(E) \le \min\{t,
n - \mu - t - 1\}$, then Algorithm 3 (`algRadicalDecWithWeight`) recovers $C$ from $C + E$. -/
theorem algRadicalDecWithWeight_eq_some_of_matrixTensorRank_le {n μ t : ℕ} [NeZero n]
    (hμ : μ + 1 < n) (ht : t ≤ n - μ - 1) (α : Module.Basis (Fin n) F L)
    {C E : Matrix (Fin n) (Fin n) L}
    (hC : C ∈ evalRothCode α (finIic (n := n) μ ×ˢ finIic (n := n) μ))
    (hE : matrixTensorRank F E ≤ min t (n - μ - t - 1)) :
    algRadicalDecWithWeight F α μ t (C + E) = some C := by
  have : FiniteDimensional F L := Module.Finite.of_basis α
  obtain ⟨f, hf, hCf⟩ := exists_evalBilinear_of_mem_product α hC
  have hwt : fibreWeight3 F E ≤ t :=
    (fibreWeight3_le_matrixTensorRank E).trans (hE.trans (min_le_left _ _))
  have hmin : min (sliceWeight1 F E) (sliceWeight2 F E) ≤ n - μ - 1 - t := by
    have hs1 : sliceWeight1 F E ≤ n - μ - 1 - t :=
      (sliceWeight1_le_matrixTensorRank E).trans
        (hE.trans (le_trans (min_le_right _ _) (by omega)))
    exact le_trans (min_le_left _ _) hs1
  rw [hCf]
  exact algRadicalDecWithWeight_eq_some hμ ht α hf hwt hmin

/-- **Table 2 Row 4 (tensor-rank distance bound, lines 1738–1740)**: For $\mu < n$ and any
$t \in \mathbb{N}$, $2 \min\{t, n - \mu - t - 1\} + 1 \le
d_{\mathrm{trank}}(\mathcal{C}_\alpha(\llbracket 0, \mu \rrbracket^2))$. -/
theorem two_mul_min_add_one_le_minTensorRankDist {n μ t : ℕ} [NeZero n] (hμ : μ < n)
    (α : Module.Basis (Fin n) F L) :
    2 * min t (n - μ - t - 1) + 1 ≤
      minTensorRankDist F (evalRothCode α (finIic (n := n) μ ×ˢ finIic (n := n) μ)) := by
  have hdist := cor5_6_minTensorRankDist hμ α
  have hht : 2 * min t (n - μ - t - 1) + 1 ≤ n - μ := by omega
  exact hht.trans hdist

end Table2Row4

/-! ### Code-Distance Shrinking Helpers & Roth's Distance Bound -/

section CodeShrinking

private lemma hammingMinDist_congr_dec {ι F : Type*} [Fintype ι]
    (d₁ d₂ : ∀ _ : ι, DecidableEq F) (S : Set (ι → F)) :
    @Set.hammingMinDist ι (fun _ ↦ F) _ d₁ S =
      @Set.hammingMinDist ι (fun _ ↦ F) _ d₂ S := by
  have h : d₁ = d₂ := funext fun _ ↦ Subsingleton.elim _ _
  rw [h]

private lemma exists_subcode_finrank_eq {F ι : Type*} [Field F] [Finite ι]
    {C : TauCeti.LinearCode F ι} {k' : ℕ} (hk' : k' ≤ Module.finrank F C) :
    ∃ D : TauCeti.LinearCode F ι, D ≤ C ∧ Module.finrank F D = k' := by
  let _ := Fintype.ofFinite ι
  let b : Module.Basis (Fin (Module.finrank F C)) F C := Module.finBasis F C
  let v : Fin k' → (ι → F) := fun j ↦ (b ⟨j.1, lt_of_lt_of_le j.2 hk'⟩ : ι → F)
  let D : TauCeti.LinearCode F ι := Submodule.span F (Set.range v)
  have hv_li : LinearIndependent F v := by
    have hcomp : LinearIndependent F (fun j : Fin k' ↦ b ⟨j.1, lt_of_lt_of_le j.2 hk'⟩) :=
      b.linearIndependent.comp (fun j : Fin k' ↦ ⟨j.1, lt_of_lt_of_le j.2 hk'⟩)
        (fun _ _ h ↦ Fin.ext (Fin.mk.inj h))
    exact hcomp.map' C.subtype (Submodule.ker_subtype C)
  refine ⟨D, Submodule.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩; exact (b ⟨j.1, lt_of_lt_of_le j.2 hk'⟩).2
  · exact (finrank_span_eq_card hv_li).trans (Fintype.card_fin k')

private lemma exists_linearCode_finrank_eq_one_and_hammingMinDist_eq {F : Type*} [Field F]
    {m d : ℕ} (hd1 : 1 ≤ d) (hdm : d ≤ m) :
    ∃ C : TauCeti.LinearCode F (Fin m), Module.finrank F C = 1 ∧
      @Set.hammingMinDist (Fin m) (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F)
        (C : Set (Fin m → F)) = d := by
  classical
  let v : Fin m → F := fun i ↦ if i.1 < d then 1 else 0
  have hv0 : v ⟨0, by omega⟩ = 1 := by simp [v]; omega
  have hv : v ≠ 0 := fun h ↦ one_ne_zero (hv0 ▸ congr_fun h ⟨0, by omega⟩)
  have hnorm : hammingNorm v = d := by
    have hflt : (Finset.univ.filter fun i : Fin m ↦ v i ≠ 0) =
        Finset.univ.filter fun i : Fin m ↦ i.1 < d := by
      ext i; simp [v]
    rw [hammingNorm, hflt]
    have heq : (Finset.univ.filter fun i : Fin m ↦ i.1 < d).card = (Finset.range d).card :=
      Finset.card_bij (fun i _ ↦ i.1)
        (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun a _ b _ hab ↦ Fin.ext hab)
        (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hdm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
    rw [heq, Finset.card_range]
  refine ⟨Submodule.span F {v}, finrank_span_singleton hv, ?_⟩
  let C : Submodule F (Fin m → F) := Submodule.span F {v}
  have hvC : v ∈ C := Submodule.subset_span (Set.mem_singleton v)
  refine le_antisymm ((Set.hammingMinDist_le_hammingNorm C.zero_mem hvC hv).trans_eq hnorm) ?_
  have hne : C.toAddSubgroup ≠ ⊥ := fun hbot ↦
    hv (AddSubgroup.mem_bot.mp (hbot ▸ (hvC : v ∈ C.toAddSubgroup)))
  change d ≤ (C.toAddSubgroup : Set (Fin m → F)).hammingMinDist
  rw [Set.le_hammingMinDist_iff_hammingNorm (E := C.toAddSubgroup) hne]
  intro x hx hx0
  rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
  have hc : c ≠ 0 := fun h ↦ hx0 (by simp [h])
  calc d = hammingNorm v := hnorm.symm
    _ ≤ hammingNorm (c • v) := by simp [hammingNorm, hc]

private noncomputable def zeroCols {F : Type*} [Field F] {m : ℕ}
    (J : Finset (Fin m)) : (Fin m → F) →ₗ[F] (Fin m → F) where
  toFun v j := if j ∈ J then v j else 0
  map_add' u v := by ext j; by_cases hj : j ∈ J <;> simp [hj]
  map_smul' c v := by ext j; by_cases hj : j ∈ J <;> simp [hj]

private lemma hammingMinDist_map_erase {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    (C : TauCeti.LinearCode F (Fin m)) (J : Finset (Fin m)) (j : Fin m) :
    C.map (zeroCols (J.erase j)) ≠ ⊥ →
      Set.hammingMinDist
          ((C.map (zeroCols J) : Submodule F (Fin m → F)) : Set (Fin m → F)) ≤
        Set.hammingMinDist
          ((C.map (zeroCols (J.erase j)) : Submodule F (Fin m → F)) : Set (Fin m → F)) + 1 := by
  intro hCer
  let D₁ : Submodule F (Fin m → F) := C.map (zeroCols J)
  let D₂ : Submodule F (Fin m → F) := C.map (zeroCols (J.erase j))
  have hD2_add : D₂.toAddSubgroup ≠ ⊥ := fun hbot ↦ hCer (by
    ext v
    rw [Submodule.mem_bot, ← Submodule.mem_toAddSubgroup, hbot, AddSubgroup.mem_bot])
  obtain ⟨y, hy, hy0, hydist⟩ := Set.exists_hammingNorm_eq_hammingMinDist hD2_add
  rcases Submodule.mem_map.mp hy with ⟨x, hxC, hxEq⟩
  have hx0 : zeroCols J x ≠ 0 := by
    intro h0
    apply hy0
    ext i
    rw [← hxEq]
    simp only [zeroCols, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    split_ifs with hi
    · have hiJ : i ∈ J := Finset.mem_of_mem_erase hi
      simpa [zeroCols, hiJ] using congr_fun h0 i
    · rfl
  have hle1 : Set.hammingMinDist (D₁ : Set (Fin m → F)) ≤ hammingNorm (zeroCols J x) :=
    Set.hammingMinDist_le_hammingNorm D₁.zero_mem (Submodule.mem_map_of_mem hxC) hx0
  have hle2 : hammingNorm (zeroCols J x) ≤ hammingNorm y + 1 := by
    have hsub : (Finset.univ.filter fun i : Fin m ↦ zeroCols J x i ≠ 0) ⊆
        insert j (Finset.univ.filter fun i : Fin m ↦ y i ≠ 0) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      by_cases hij : i = j
      · exact hij ▸ Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        rw [← hxEq]
        simp only [zeroCols, LinearMap.coe_mk, AddHom.coe_mk] at hi ⊢
        split_ifs at hi with hiJ
        · simp only [Finset.mem_erase, ne_eq, hij, not_false_eq_true, hiJ, and_self, ↓reduceIte]
          exact hi.2
        · exact False.elim (hi.2 rfl)
    calc hammingNorm (zeroCols J x)
        ≤ (insert j (Finset.univ.filter fun i : Fin m ↦ y i ≠ 0)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter fun i : Fin m ↦ y i ≠ 0).card + 1 := Finset.card_insert_le _ _
      _ = hammingNorm y + 1 := rfl
  exact hle1.trans (hle2.trans (Nat.add_le_add_right hydist.le 1))

private lemma exists_linearCode_drop_dist {F : Type*} [Field F] {m k d' : ℕ}
    (hk : 1 ≤ k) (hd' : 1 ≤ d') (C : TauCeti.LinearCode F (Fin m))
    (hCdim : Module.finrank F C = k)
    (hCdist :
      d' ≤ @Set.hammingMinDist (Fin m) (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F)
        (C : Set (Fin m → F))) :
    ∃ D : TauCeti.LinearCode F (Fin m), Module.finrank F D = k ∧
      @Set.hammingMinDist (Fin m) (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F)
        (D : Set (Fin m → F)) = d' := by
  let _ : DecidableEq F := Classical.decEq F
  have hCne : C ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hCdim; omega
  let P : Finset (Fin m) → Prop := fun J ↦
    ∀ x ∈ C, (∀ j ∈ J, x j = 0) → x = 0
  let _ : DecidablePred (fun n : ℕ ↦ ∃ J : Finset (Fin m), P J ∧ J.card = n) :=
    Classical.decPred _
  have hP_univ : P Finset.univ := fun x _ hx ↦ funext fun j ↦ hx j (Finset.mem_univ j)
  have hex_card : ∃ c : ℕ, ∃ J : Finset (Fin m), P J ∧ J.card = c :=
    ⟨m, Finset.univ, hP_univ, by simp⟩
  let c0 := Nat.find hex_card
  obtain ⟨I, hPI, hIcard⟩ := Nat.find_spec hex_card
  have hI_inj : ∀ J : Finset (Fin m), I ⊆ J →
      Function.Injective ((zeroCols J).comp C.subtype) := by
    intro J hIJ a b hab
    have hsub : (a.1 - b.1) ∈ C := C.sub_mem a.2 b.2
    have h0 : ∀ j ∈ I, (a.1 - b.1) j = 0 := fun j hj ↦ by
      have habj : ((zeroCols J).comp C.subtype a) j = ((zeroCols J).comp C.subtype b) j :=
        congr_fun hab j
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        zeroCols, LinearMap.coe_mk, AddHom.coe_mk, hIJ hj, ↓reduceIte] at habj
      exact sub_eq_zero.mpr habj
    exact Subtype.ext (sub_eq_zero.mp (hPI _ hsub h0))
  have hdim_I : ∀ J : Finset (Fin m), I ⊆ J → Module.finrank F (C.map (zeroCols J)) = k := by
    intro J hIJ
    have hrange : (C.map (zeroCols J)) = LinearMap.range ((zeroCols J).comp C.subtype) := by
      ext v
      simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.coe_comp,
        Function.comp_apply, Submodule.coe_subtype, Subtype.exists, exists_prop]
    rw [hrange, LinearMap.finrank_range_of_inj (hI_inj J hIJ), hCdim]
  have hI_ne : I.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have h0 : ∀ x ∈ C, x = 0 := fun x hx ↦ hPI x hx (fun j hj ↦ by rw [hEmp] at hj; simp at hj)
    apply hCne
    ext x; simp only [Submodule.mem_bot]; exact ⟨fun hx ↦ h0 x hx, fun h ↦ h ▸ C.zero_mem⟩
  have hmin_I : @Set.hammingMinDist (Fin m) (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F)
      ((C.map (zeroCols I) : Submodule F (Fin m → F)) : Set (Fin m → F)) = 1 := by
    obtain ⟨j₀, hj₀⟩ := hI_ne
    have hnot : ¬ P (I.erase j₀) := by
      intro hPer
      have hcard_lt : (I.erase j₀).card < c0 := by
        dsimp only [c0]; rw [← hIcard]; exact Finset.card_erase_lt_of_mem hj₀
      exact Nat.find_min hex_card hcard_lt ⟨I.erase j₀, hPer, rfl⟩
    simp only [P, not_forall] at hnot
    obtain ⟨x, hxC, hxEr, hxne⟩ := hnot
    have hxj0 : x j₀ ≠ 0 := by
      intro hj0z; apply hxne; apply hPI x hxC
      intro j hj
      by_cases hij : j = j₀
      · exact hij ▸ hj0z
      · exact hxEr j (Finset.mem_erase.mpr ⟨hij, hj⟩)
    have hz0 : zeroCols I x ≠ 0 := fun h0 ↦
      hxj0 (by simpa [zeroCols, hj₀] using congr_fun h0 j₀)
    have hnorm1 : hammingNorm (zeroCols I x) = 1 := by
      rw [hammingNorm, Finset.card_eq_one]
      refine ⟨j₀, ?_⟩
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hj
        by_contra hne
        simp only [zeroCols, LinearMap.coe_mk, AddHom.coe_mk] at hj
        split_ifs at hj with hjI
        · exact hj (hxEr j (Finset.mem_erase.mpr ⟨hne, hjI⟩))
        · exact hj rfl
      · rintro rfl
        simpa [zeroCols, hj₀] using hxj0
    have hle1 : @Set.hammingMinDist (Fin m) (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F)
        ((C.map (zeroCols I) : Submodule F (Fin m → F)) : Set (Fin m → F)) ≤ 1 :=
      (Set.hammingMinDist_le_hammingNorm (C.map (zeroCols I)).zero_mem
        (Submodule.mem_map_of_mem hxC) hz0).trans_eq hnorm1
    have hneI : C.map (zeroCols I) ≠ ⊥ := fun hbot ↦ by
      have hrk := hdim_I I (Finset.Subset.refl I)
      rw [hbot, finrank_bot] at hrk; omega
    have hnt : ((C.map (zeroCols I) : Submodule F (Fin m → F)) : Set (Fin m → F)).Nontrivial := by
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hneI
      exact ⟨w, hw, 0, (C.map (zeroCols I)).zero_mem, hw0⟩
    have hpos : 0 < @Set.hammingMinDist (Fin m) (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F)
        ((C.map (zeroCols I) : Submodule F (Fin m → F)) : Set (Fin m → F)) :=
      Set.hammingMinDist_pos_iff.mpr hnt
    omega
  suffices hstep : ∀ s : ℕ, ∀ J : Finset (Fin m), I ⊆ J → (J \ I).card = s →
      d' ≤ @Set.hammingMinDist (Fin m) (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F)
        ((C.map (zeroCols J) : Submodule F (Fin m → F)) : Set (Fin m → F)) →
      ∃ D : TauCeti.LinearCode F (Fin m), Module.finrank F D = k ∧
        @Set.hammingMinDist (Fin m) (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F)
          (D : Set (Fin m → F)) = d' by
    have htop : C.map (zeroCols Finset.univ) = C := by
      ext v; simp [Submodule.mem_map, zeroCols]
    exact hstep (Finset.univ \ I).card Finset.univ (Finset.subset_univ I) rfl
      (by rwa [htop])
  intro s
  induction s with
  | zero =>
    intro J hIJ hs hge
    have hJI : J = I := by
      have hsub := Finset.card_eq_zero.mp hs
      rw [Finset.sdiff_eq_empty_iff_subset] at hsub
      exact Finset.Subset.antisymm hsub hIJ
    rw [hJI, hmin_I] at hge
    have hd1 : d' = 1 := by omega
    refine ⟨C.map (zeroCols I), hdim_I I (Finset.Subset.refl I), by rw [hmin_I, hd1]⟩
  | succ s ih =>
    intro J hIJ hs hge
    rcases eq_or_lt_of_le hge with hEq | hlt
    · exact ⟨C.map (zeroCols J), hdim_I J hIJ, hEq.symm⟩
    · have hne_diff : (J \ I).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j, hj⟩ := hne_diff
      have hjI : j ∉ I := (Finset.mem_sdiff.mp hj).2
      have hIer : I ⊆ J.erase j := Finset.subset_erase.mpr ⟨hIJ, hjI⟩
      have hcard_er : (J.erase j \ I).card = s := by
        rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem hj]; omega
      have hCer_ne : C.map (zeroCols (J.erase j)) ≠ ⊥ := fun hbot ↦ by
        have hrk := hdim_I (J.erase j) hIer
        rw [hbot, finrank_bot] at hrk; omega
      have hstep_dist : @Set.hammingMinDist (Fin m) (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F)
            ((C.map (zeroCols J) : Submodule F (Fin m → F)) : Set (Fin m → F)) ≤
          @Set.hammingMinDist (Fin m) (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F)
            ((C.map (zeroCols (J.erase j)) : Submodule F (Fin m → F)) : Set (Fin m → F)) + 1 :=
        hammingMinDist_map_erase C J j hCer_ne
      exact ih (J.erase j) hIer hcard_er (by omega)

end CodeShrinking

/-! ### General Roth Tensor-Rank Distance Bound & Subsections 5.1 / Table 2 Rows 6–7 -/

section RothHelpers

private lemma exists_linearBasis_span_fin {F L ι : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Fintype ι] (u : ι → L) :
    ∃ (d : ℕ) (w : Fin d → L) (A : Fin d → ι → F),
      LinearIndependent F w ∧ LinearIndependent F A ∧
        (∀ ℓ : ι, u ℓ = ∑ t : Fin d, A t ℓ • w t) ∧
        d ≤ Fintype.card ι ∧ d ≤ Module.finrank F L ∧
        ((∃ ℓ : ι, u ℓ ≠ 0) → 1 ≤ d) := by
  classical
  let U : Submodule F L := Submodule.span F (Set.range u)
  let d := Module.finrank F U
  let bU : Module.Basis (Fin d) F U := Module.finBasis F U
  let w : Fin d → L := fun t ↦ (bU t : L)
  have hw_li : LinearIndependent F w :=
    bU.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  let uU : ι → U := fun ℓ ↦ ⟨u ℓ, Submodule.subset_span ⟨ℓ, rfl⟩⟩
  let A : Fin d → ι → F := fun t ℓ ↦ bU.repr (uU ℓ) t
  have hu_expand : ∀ ℓ : ι, u ℓ = ∑ t : Fin d, A t ℓ • w t := fun ℓ ↦ by
    have h := congr_arg Subtype.val (bU.sum_repr (uU ℓ)).symm
    simpa only [uU, w, Submodule.coe_sum, Submodule.coe_smul_of_tower] using h
  have hA_li : LinearIndependent F A := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let φ : U →ₗ[F] F := bU.constr F g
    have hUker : ∀ ℓ : ι, φ (uU ℓ) = 0 := fun ℓ ↦ by
      have h1 : uU ℓ = ∑ t : Fin d, A t ℓ • bU t := (bU.sum_repr (uU ℓ)).symm
      rw [h1, map_sum]
      dsimp only [φ]
      simp_rw [map_smul, Module.Basis.constr_basis, smul_eq_mul]
      have hgℓ := congr_fun hg ℓ
      rw [Finset.sum_apply] at hgℓ
      simpa only [Pi.smul_apply, smul_eq_mul, mul_comm, Pi.zero_apply] using hgℓ
    have htop : ∀ z : U, φ z = 0 := fun ⟨z, hz⟩ ↦ by
      have hz' : z ∈ Submodule.span F (Set.range u) := hz
      rw [Submodule.mem_span_range_iff_exists_fun] at hz'
      obtain ⟨c, rfl⟩ := hz'
      have hsub : (⟨∑ ℓ, c ℓ • u ℓ, hz⟩ : U) = ∑ ℓ : ι, c ℓ • uU ℓ :=
        Subtype.ext (by simp only [uU, Submodule.coe_sum, Submodule.coe_smul_of_tower])
      rw [hsub, map_sum]
      exact Finset.sum_eq_zero fun ℓ _ ↦ by rw [map_smul, hUker ℓ, smul_zero]
    intro t
    have ht := htop (bU t)
    dsimp only [φ] at ht
    rwa [Module.Basis.constr_basis] at ht
  have hd_le_card : d ≤ Fintype.card ι := by
    calc d = Module.finrank F (Submodule.span F (Set.range u)) := rfl
      _ ≤ (Set.range u).toFinset.card := finrank_span_le_card (Set.range u)
      _ ≤ Fintype.card ι := by rw [Set.toFinset_range]; exact Finset.card_image_le
  have hd_le_L : d ≤ Module.finrank F L := Submodule.finrank_le U
  refine ⟨d, w, A, hw_li, hA_li, hu_expand, hd_le_card, hd_le_L, fun ⟨ℓ, hℓ⟩ ↦ ?_⟩
  by_contra h0
  have hd0 : d = 0 := by omega
  have hu0 := hu_expand ℓ
  have hsum0 : ∑ t : Fin d, A t ℓ • w t = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by have := t.isLt; omega
  exact hℓ (hu0.trans hsum0)

private lemma exists_linearCode_pad_and_drop {F : Type*} [Field F] {R μ d₁ d_min r₁' r₂' : ℕ}
    (hR_le : R ≤ μ - 1) (hr1 : r₁' < d₁) (hr2 : r₂' < d_min)
    (D₁ : TauCeti.LinearCode F (Fin R)) (hD1_dim : Module.finrank F D₁ = d₁)
    (hD1_dist : @Set.hammingMinDist (Fin R) (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F)
      (D₁ : Set (Fin R → F)) = d_min) :
    ∃ C : TauCeti.LinearCode F (Fin (μ - 1)),
      Module.finrank F C = r₁' + 1 ∧
        @Set.hammingMinDist (Fin (μ - 1)) (fun _ ↦ F) _
          (fun _ ↦ Classical.decEq F) (C : Set (Fin (μ - 1) → F)) = r₂' + 1 := by
  classical
  let pad : (Fin R → F) →ₗ[F] (Fin (μ - 1) → F) :=
    { toFun := fun v j ↦ if h : j.1 < R then v ⟨j.1, h⟩ else 0
      map_add' := fun u v ↦ by ext j; by_cases h : j.1 < R <;> simp [h]
      map_smul' := fun c v ↦ by ext j; by_cases h : j.1 < R <;> simp [h] }
  have hpad_inj : Function.Injective pad := fun u v huv ↦ funext fun i ↦ by
    have := congr_fun huv ⟨i.1, lt_of_lt_of_le i.2 hR_le⟩
    simpa [pad, i.2] using this
  let D₁' : TauCeti.LinearCode F (Fin (μ - 1)) := D₁.map pad
  have hD1'_dim : Module.finrank F D₁' = d₁ := by
    rw [← hD1_dim]
    exact (Submodule.equivMapOfInjective pad hpad_inj D₁).finrank_eq.symm
  have hD1'_dist : @Set.hammingMinDist (Fin (μ - 1)) (fun _ ↦ F) _
      (fun _ ↦ Classical.decEq F) (D₁' : Set (Fin (μ - 1) → F)) = d_min := by
    have hnorm : ∀ v : Fin R → F,
        @hammingNorm (Fin (μ - 1)) (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F) _ (pad v) =
        @hammingNorm (Fin R) (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F) _ v := fun v ↦ by
      rw [hammingNorm, hammingNorm]
      refine Finset.card_bij (fun j hj ↦ ⟨j.1, by
          have hjf := (Finset.mem_filter.mp hj).2
          by_contra hnot; simp [pad, hnot] at hjf⟩)
        (fun j hj ↦ by
          have hjf := (Finset.mem_filter.mp hj).2
          have hlt : j.1 < R := by by_contra hnot; simp [pad, hnot] at hjf
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [pad, hlt] using hjf⟩)
        (fun _ _ _ _ hab ↦ Fin.ext (Fin.mk.inj hab))
        (fun i hi ↦ ⟨⟨i.1, lt_of_lt_of_le i.2 hR_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [pad, i.2] using (Finset.mem_filter.mp hi).2⟩, Fin.ext rfl⟩)
    have hL : @Set.hammingMinDist (Fin (μ - 1)) (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F)
        (D₁' : Set (Fin (μ - 1) → F)) =
        sInf {d | ∃ w ∈ D₁'.toAddSubgroup, w ≠ 0 ∧
          @hammingNorm (Fin (μ - 1)) (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F) _ w = d} :=
      @Set.hammingMinDist_eq_sInf_hammingNorm (Fin (μ - 1)) (fun _ ↦ F) _
        (fun _ ↦ Classical.decEq F) _ D₁'.toAddSubgroup
    have hR : @Set.hammingMinDist (Fin R) (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F)
        (D₁ : Set (Fin R → F)) =
        sInf {d | ∃ v ∈ D₁.toAddSubgroup, v ≠ 0 ∧
          @hammingNorm (Fin R) (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F) _ v = d} :=
      @Set.hammingMinDist_eq_sInf_hammingNorm (Fin R) (fun _ ↦ F) _
        (fun _ ↦ Classical.decEq F) _ D₁.toAddSubgroup
    rw [hL, ← hD1_dist, hR]
    congr 1; ext d
    simp only [Submodule.mem_toAddSubgroup]
    constructor
    · rintro ⟨w, ⟨v, hv, rfl⟩, hw0, rfl⟩
      exact ⟨v, hv, fun h ↦ hw0 (by rw [h, map_zero]), (hnorm v).symm⟩
    · rintro ⟨v, hv, hv0, rfl⟩
      exact ⟨pad v, ⟨v, hv, rfl⟩, fun h ↦ hv0 (hpad_inj (by simpa using h)), hnorm v⟩
  obtain ⟨D_sub, hD_le, hD_dim⟩ :=
    exists_subcode_finrank_eq (hD1'_dim.symm ▸ (by omega : r₁' + 1 ≤ d₁))
  have hD_ne : D_sub ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hD_dim; omega
  have hD_dist :
      r₂' + 1 ≤ @Set.hammingMinDist (Fin (μ - 1)) (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F)
        (D_sub : Set (Fin (μ - 1) → F)) := by
    have hnt : (D_sub : Set (Fin (μ - 1) → F)).Nontrivial := by
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD_ne
      exact ⟨w, hw, 0, D_sub.zero_mem, hw0⟩
    have hsub_dist := @Set.hammingMinDist_le_of_subset (Fin (μ - 1)) (fun _ ↦ F) _
      (fun _ ↦ Classical.decEq F) _ _ hnt (SetLike.coe_subset_coe.mpr hD_le)
    rw [hD1'_dist] at hsub_dist
    omega
  exact exists_linearCode_drop_dist (Nat.succ_pos r₁') (Nat.succ_pos r₂') D_sub hD_dim hD_dist

private lemma exists_rank_drop_of_linear_dep {F L : Type*} [Field F] [Field L] [Algebra F L]
    {n R : ℕ} {C : Matrix (Fin n) (Fin n) L} {a b : Fin R → Fin n → F} {γ : Fin R → L}
    (hC_decomp : C = ∑ ℓ : Fin R, scaleBaseMatrix (γ ℓ) (outerMatrix (a ℓ) (b ℓ)))
    (J : Finset (Fin R)) {ℓ₀ : Fin R} (hℓ₀ : ℓ₀ ∈ J) {x : Fin R → F} (hxℓ₀ : x ℓ₀ ≠ 0)
    (hlin_rel : ∀ i₂ : Fin n,
      ∑ ℓ ∈ J, (algebraMap F L (x ℓ) * γ ℓ) * algebraMap F L (b ℓ i₂) = 0) :
    HasMatrixTensorRankLe F C (R - 1) := by
  classical
  have hsolve : ∀ i₂ : Fin n, γ ℓ₀ * algebraMap F L (b ℓ₀ i₂) =
      ∑ ℓ ∈ J.erase ℓ₀, (algebraMap F L (-(x ℓ₀)⁻¹ * x ℓ) * γ ℓ) *
        algebraMap F L (b ℓ i₂) := fun i₂ ↦ by
    have hsplit := hlin_rel i₂
    rw [← Finset.add_sum_erase J _ hℓ₀] at hsplit
    have hmul : algebraMap F L (-(x ℓ₀)⁻¹) *
        ((algebraMap F L (x ℓ₀) * γ ℓ₀) * algebraMap F L (b ℓ₀ i₂) +
          ∑ ℓ ∈ J.erase ℓ₀, (algebraMap F L (x ℓ) * γ ℓ) * algebraMap F L (b ℓ i₂)) = 0 := by
      rw [hsplit, mul_zero]
    rw [mul_add, Finset.mul_sum] at hmul
    have hhead : algebraMap F L (-(x ℓ₀)⁻¹) *
        ((algebraMap F L (x ℓ₀) * γ ℓ₀) * algebraMap F L (b ℓ₀ i₂)) =
        -(γ ℓ₀ * algebraMap F L (b ℓ₀ i₂)) := by
      calc algebraMap F L (-(x ℓ₀)⁻¹) *
            ((algebraMap F L (x ℓ₀) * γ ℓ₀) * algebraMap F L (b ℓ₀ i₂))
          = (algebraMap F L (-(x ℓ₀)⁻¹) * algebraMap F L (x ℓ₀)) *
              (γ ℓ₀ * algebraMap F L (b ℓ₀ i₂)) := by ring
        _ = algebraMap F L (-((x ℓ₀)⁻¹ * x ℓ₀)) * (γ ℓ₀ * algebraMap F L (b ℓ₀ i₂)) := by
              rw [← map_mul, neg_mul]
        _ = -(γ ℓ₀ * algebraMap F L (b ℓ₀ i₂)) := by
              rw [inv_mul_cancel₀ hxℓ₀, map_neg, map_one, neg_one_mul]
    rw [hhead] at hmul
    have hres := eq_of_sub_eq_zero (by simpa only [neg_add_eq_sub, neg_sub] using hmul)
    rw [← hres]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [map_mul]; ring
  let g' : Fin R → (Fin n → F) := fun ℓ ↦
    if ℓ ∈ J then fun i₁ ↦ a ℓ i₁ - ((x ℓ₀)⁻¹ * x ℓ) * a ℓ₀ i₁ else a ℓ
  have hC_rewrite : C = ∑ ℓ ∈ Finset.univ.erase ℓ₀,
      scaleBaseMatrix (γ ℓ) (outerMatrix (g' ℓ) (b ℓ)) := by
    ext i₁ i₂
    rw [hC_decomp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ₀)]
    simp only [Matrix.add_apply, Matrix.sum_apply, scaleBaseMatrix_apply, outerMatrix_apply,
      Algebra.smul_def, map_mul, g']
    have hhead : algebraMap F L (a ℓ₀ i₁) * (algebraMap F L (b ℓ₀ i₂) * γ ℓ₀) =
        ∑ ℓ ∈ J.erase ℓ₀, algebraMap F L (-((x ℓ₀)⁻¹ * x ℓ) * a ℓ₀ i₁) *
          (algebraMap F L (b ℓ i₂) * γ ℓ) := by
      have hs := congr_arg (fun t : L ↦ algebraMap F L (a ℓ₀ i₁) * t) (hsolve i₂)
      rw [Finset.mul_sum] at hs
      calc algebraMap F L (a ℓ₀ i₁) * (algebraMap F L (b ℓ₀ i₂) * γ ℓ₀)
          = algebraMap F L (a ℓ₀ i₁) * (γ ℓ₀ * algebraMap F L (b ℓ₀ i₂)) := by ring
        _ = ∑ ℓ ∈ J.erase ℓ₀, algebraMap F L (a ℓ₀ i₁) *
              ((algebraMap F L (-(x ℓ₀)⁻¹ * x ℓ) * γ ℓ) * algebraMap F L (b ℓ i₂)) := hs
        _ = ∑ ℓ ∈ J.erase ℓ₀, algebraMap F L (-((x ℓ₀)⁻¹ * x ℓ) * a ℓ₀ i₁) *
              (algebraMap F L (b ℓ i₂) * γ ℓ) := by
            refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
            simp only [map_mul, map_neg]; ring
    rw [mul_assoc, hhead]
    have hJsub : J.erase ℓ₀ ⊆ Finset.univ.erase ℓ₀ :=
      Finset.erase_subset_erase ℓ₀ (Finset.subset_univ J)
    have hJext :
        ∑ ℓ ∈ J.erase ℓ₀, algebraMap F L (-((x ℓ₀)⁻¹ * x ℓ) * a ℓ₀ i₁) *
            (algebraMap F L (b ℓ i₂) * γ ℓ) =
        ∑ ℓ ∈ Finset.univ.erase ℓ₀,
            (if ℓ ∈ J then algebraMap F L (-((x ℓ₀)⁻¹ * x ℓ) * a ℓ₀ i₁) else 0) *
              (algebraMap F L (b ℓ i₂) * γ ℓ) := by
      rw [← Finset.sum_subset hJsub (fun ℓ hmem hnot ↦ by
        have hnotJ : ℓ ∉ J := fun hJ ↦ hnot (Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hmem).1, hJ⟩)
        simp [hnotJ])]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hℓJ : ℓ ∈ J := (Finset.mem_erase.mp hℓ).2
      simp [hℓJ]
    rw [hJext, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    split_ifs with hℓJ
    · simp only [map_sub, map_mul, map_neg]; ring
    · ring
  let ef : Fin (R - 1) → Fin R := fun k ↦
    if h : k.1 < ℓ₀.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by have := k.isLt; omega⟩
  let e : Fin (R - 1) ↪ Fin R :=
    ⟨ef, fun u v huv ↦ by
      dsimp only [ef] at huv
      by_cases hu : u.1 < ℓ₀.1 <;> by_cases hv : v.1 < ℓ₀.1 <;>
        simp only [hu, hv, ↓reduceDIte] at huv
      · exact Fin.ext (Fin.mk.inj huv)
      · have := Fin.mk.inj huv; omega
      · have := Fin.mk.inj huv; omega
      · have := Fin.mk.inj huv; exact Fin.ext (by omega)⟩
  have he_val : ∀ k : Fin (R - 1), (e k).1 = if k.1 < ℓ₀.1 then k.1 else k.1 + 1 := fun k ↦ by
    change (ef k).1 = _
    dsimp only [ef]
    split_ifs <;> rfl
  refine ⟨fun k ↦ g' (e k), fun k ↦ b (e k), fun k ↦ γ (e k), ?_⟩
  have him : Finset.univ.erase ℓ₀ = Finset.univ.image e := by
    ext ℓ
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨hne, _⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · refine ⟨⟨ℓ.1, by omega⟩, Fin.ext ?_⟩
        rw [he_val]; dsimp only
        split_ifs <;> [rfl; omega]
      · refine ⟨⟨ℓ.1 - 1, by omega⟩, Fin.ext ?_⟩
        rw [he_val]; dsimp only
        split_ifs <;> omega
    · rintro ⟨k, rfl⟩
      refine ⟨Fin.ne_of_val_ne ?_, trivial⟩
      rw [he_val]
      split_ifs <;> omega
  rw [hC_rewrite, him, Finset.sum_image (fun u _ v _ huv ↦ e.injective huv)]

private lemma exists_rank_drop_zero_vec {F L : Type*} [Field F] [Field L] [Algebra F L]
    {n R : ℕ} {C : Matrix (Fin n) (Fin n) L} {a b : Fin R → Fin n → F} {γ : Fin R → L}
    (hC_decomp : C = ∑ ℓ : Fin R, scaleBaseMatrix (γ ℓ) (outerMatrix (a ℓ) (b ℓ)))
    (ℓ₀ : Fin R) (hb0 : b ℓ₀ = 0) :
    HasMatrixTensorRankLe F C (R - 1) := by
  classical
  let x : Fin R → F := fun ℓ ↦ if ℓ = ℓ₀ then 1 else 0
  have hlin : ∀ i₂ : Fin n,
      ∑ ℓ ∈ ({ℓ₀} : Finset (Fin R)),
        (algebraMap F L (x ℓ) * γ ℓ) * algebraMap F L (b ℓ i₂) = 0 := fun i₂ ↦ by
    simp [hb0]
  exact exists_rank_drop_of_linear_dep hC_decomp {ℓ₀} (Finset.mem_singleton_self ℓ₀)
    (by simp [x]) hlin

end RothHelpers

section RothDistanceAndDecoders

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

/-- **Roth's Tensor-Rank Distance Theorem (`ROTHTensorCodesForRankMetric`, Theorem 5; Subsection 3.2
line 423)**: For every $\mu \in \mathbb{N}$ and every finite field $F$ (including $q = 2$), every
nonzero codeword $C \in \mathcal{C}_\alpha(\mathcal{S}^{(\mathrm{Roth})}_\mu)$ satisfies
$\mu \le \mathrm{trank}_F(C)$. -/
theorem le_matrixTensorRank_of_mem_evalRothCode_rothSupport {n μ : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {C : Matrix (Fin n) (Fin n) L}
    (hC : C ∈ evalRothCode α (rothSupport F n μ)) (hCne : C ≠ 0) :
    μ ≤ matrixTensorRank F C := by
  classical
  have : FiniteDimensional F L := Module.Finite.of_basis α
  by_contra hlt
  let R := matrixTensorRank F C
  have hR_lt : R < μ := not_le.mp hlt
  have hR_pos : 1 ≤ R := by
    by_contra h0
    exact hCne ((matrixTensorRank_eq_zero_iff C).mp (by omega : R = 0))
  have hR_le_mu : R ≤ μ - 1 := by omega
  rcases hasMatrixTensorRankLe_matrixTensorRank (F := F) C with ⟨a, b, γ, hC_decomp⟩
  let u : Fin R → L := fun ℓ ↦ ∑ i₁ : Fin n, a ℓ i₁ • dualBasis α i₁
  let v : Fin R → L := fun ℓ ↦ ∑ i₂ : Fin n, b ℓ i₂ • dualBasis α i₂
  have hK_van : ∀ r₁ r₂ : Fin n, (r₁, r₂) ∈ rothParityPairs F n μ →
      ∑ ℓ : Fin R, γ ℓ * (u ℓ) ^ (Fintype.card F ^ r₁.1) *
        (v ℓ) ^ (Fintype.card F ^ r₂.1) = 0 := fun r₁ r₂ hr ↦ by
    have hK_entry : (isoI2 α).symm C r₁ r₂ =
        ∑ ℓ : Fin R, γ ℓ * (u ℓ) ^ (Fintype.card F ^ r₁.1) *
          (v ℓ) ^ (Fintype.card F ^ r₂.1) := by
      conv_lhs => rw [hC_decomp]
      rw [map_sum, Matrix.sum_apply]
      exact Finset.sum_congr rfl fun ℓ _ ↦
        isoI2_symm_scaleBaseMatrix_outerMatrix α (γ ℓ) (a ℓ) (b ℓ) r₁ r₂
    rw [← hK_entry]
    refine (mem_evalRothCode_iff_symm_isoI2 α (rothSupport F n μ) C).mp hC r₁ r₂ ?_
    rw [rothSupport_def, Finset.mem_sdiff]
    exact fun hs ↦ hs.2 hr
  have hu_nz : ∃ ℓ : Fin R, u ℓ ≠ 0 := by
    by_contra hall
    push Not at hall
    have ha0 : ∀ ℓ : Fin R, a ℓ = 0 := fun ℓ ↦ funext fun i₁ ↦
      Fintype.linearIndependent_iff.mp (dualBasis α).linearIndependent (a ℓ) (hall ℓ) i₁
    apply hCne
    rw [hC_decomp]
    exact Finset.sum_eq_zero fun ℓ _ ↦ by
      ext i₁ i₂; simp [scaleBaseMatrix_apply, outerMatrix_apply, ha0 ℓ]
  obtain ⟨d₁, w, A, hw_li, hA_li, hu_expand, hd1_le_R, hd1_le_L, hd1_pos_fn⟩ :=
    exists_linearBasis_span_fin (F := F) u
  have hd1_pos : 1 ≤ d₁ := hd1_pos_fn hu_nz
  have hfinL : Module.finrank F L = n := by
    rw [Module.finrank_eq_card_basis α, Fintype.card_fin]
  have hd1_le_n : d₁ ≤ n := hd1_le_L.trans_eq hfinL
  let D₁ : TauCeti.LinearCode F (Fin R) := Submodule.span F (Set.range A)
  have hD1_dim : Module.finrank F D₁ = d₁ :=
    (finrank_span_eq_card hA_li).trans (Fintype.card_fin d₁)
  have hD1_ne : D₁ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hD1_dim; omega
  obtain ⟨x, hxD1, hx0, hxd⟩ := @Set.exists_hammingNorm_eq_hammingMinDist
    (Fin R) (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F) _ D₁.toAddSubgroup
    (fun hbot ↦ hD1_ne (by
      ext t; rw [Submodule.mem_bot, ← Submodule.mem_toAddSubgroup, hbot, AddSubgroup.mem_bot]))
  have hxD1' : x ∈ D₁ := hxD1
  rw [Submodule.mem_span_range_iff_exists_fun] at hxD1'
  obtain ⟨g, hxg⟩ := hxD1'
  let d_min := @Set.hammingMinDist (Fin R) (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F)
    (D₁ : Set (Fin R → F))
  have hSing := @TauCeti.finrank_add_hammingMinDist_le_card_add_one F (Fin R) _
    (Classical.decEq F) _ D₁ hD1_ne
  rw [hD1_dim, Fintype.card_fin] at hSing
  have hd_min_le : d₁ + d_min ≤ R + 1 := hSing
  have hd_min_pos : 1 ≤ d_min := by
    rw [show d_min = hammingNorm x from hxd.symm]
    exact @hammingNorm_pos_iff (Fin R) (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F) _ _ |>.mpr hx0
  let J : Finset (Fin R) := Finset.univ.filter (fun ℓ ↦ x ℓ ≠ 0)
  have hJcard : J.card = d_min := hxd
  have hv_nz : ∃ ℓ : J, v ℓ.1 ≠ 0 := by
    obtain ⟨ℓ₀, hℓ₀⟩ : J.Nonempty := Finset.card_pos.mp (hJcard.symm ▸ hd_min_pos)
    by_contra hall
    push Not at hall
    have hb0 : b ℓ₀ = 0 := funext fun i₂ ↦
      Fintype.linearIndependent_iff.mp (dualBasis α).linearIndependent (b ℓ₀)
        (hall ⟨ℓ₀, hℓ₀⟩) i₂
    have hle := matrixTensorRank_le_of_hasMatrixTensorRankLe
      (exists_rank_drop_zero_vec hC_decomp ℓ₀ hb0)
    change R ≤ R - 1 at hle
    omega
  obtain ⟨d_v, z, Bmat, hz_li, _, hv_expand, hdv_le_Jcard, hdv_le_L, hdv_pos_fn⟩ :=
    exists_linearBasis_span_fin (F := F) (fun ℓ : J ↦ v ℓ.1)
  have hdv_pos : 1 ≤ d_v := hdv_pos_fn hv_nz
  have hdv_le_n : d_v ≤ n := hdv_le_L.trans_eq hfinL
  have hdv_le_J : d_v ≤ d_min := hdv_le_Jcard.trans_eq (by rw [Fintype.card_coe, hJcard])
  have hrect_par : ∀ r₁' r₂' : ℕ, r₁' < d₁ → r₂' < d_v →
      ∃ h1 : r₁' < n, ∃ h2 : r₂' < n, (⟨r₁', h1⟩, ⟨r₂', h2⟩) ∈ rothParityPairs F n μ := by
    intro r₁' r₂' hr1' hr2'
    have h1 : r₁' < n := lt_of_lt_of_le hr1' hd1_le_n
    have h2 : r₂' < n := lt_of_lt_of_le hr2' hdv_le_n
    have hrsum : r₁' + r₂' + 2 ≤ μ := by omega
    refine ⟨h1, h2, (mem_rothParityPairs _).mpr ⟨hrsum, ?_⟩⟩
    exact exists_linearCode_pad_and_drop hR_le_mu hr1' (lt_of_lt_of_le hr2' hdv_le_J)
      D₁ hD1_dim rfl
  let P : Fin d₁ → ℕ → L := fun t r₂ ↦
    ∑ ℓ : Fin R, (algebraMap F L (A t ℓ) * γ ℓ) * (v ℓ) ^ (Fintype.card F ^ r₂)
  have hK_eq : ∀ r₁ r₂ : Fin n,
      ∑ ℓ : Fin R, γ ℓ * (u ℓ) ^ (Fintype.card F ^ r₁.1) *
        (v ℓ) ^ (Fintype.card F ^ r₂.1) =
      ∑ t : Fin d₁, P t r₂.1 * (w t) ^ (Fintype.card F ^ r₁.1) := fun r₁ r₂ ↦ by
    have hstep : ∀ ℓ : Fin R,
        γ ℓ * (u ℓ) ^ (Fintype.card F ^ r₁.1) * (v ℓ) ^ (Fintype.card F ^ r₂.1) =
        ∑ t : Fin d₁, ((algebraMap F L (A t ℓ) * γ ℓ) * (v ℓ) ^ (Fintype.card F ^ r₂.1)) *
          (w t) ^ (Fintype.card F ^ r₁.1) := fun ℓ ↦ by
      conv_lhs => rw [hu_expand ℓ]
      have hsum_pow : (∑ t : Fin d₁, A t ℓ • w t) ^ (Fintype.card F ^ r₁.1) =
          ∑ t : Fin d₁, (A t ℓ • w t) ^ (Fintype.card F ^ r₁.1) := by
        have h := map_sum (FiniteField.frobeniusAlgHom F L ^ r₁.1)
          (fun t ↦ A t ℓ • w t) Finset.univ
        simpa only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] using h
      have hsm_pow : ∀ t : Fin d₁, (A t ℓ • w t) ^ (Fintype.card F ^ r₁.1) =
          A t ℓ • w t ^ (Fintype.card F ^ r₁.1) := fun t ↦ by
        have h := map_smul (FiniteField.frobeniusAlgHom F L ^ r₁.1) (A t ℓ) (w t)
        simpa only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] using h
      rw [hsum_pow, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [hsm_pow t, Algebra.smul_def]; ring
    simp_rw [hstep]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [← Finset.sum_mul]
  rcases exists_mul_eq_one_mooreSubmatrix hw_li with ⟨BM, hMB⟩
  have hP_van : ∀ r₂' : ℕ, r₂' < d_v → ∀ t : Fin d₁, P t r₂' = 0 := fun r₂' hr2' t ↦ by
    have hvec : Matrix.vecMul (fun t' ↦ P t' r₂') (mooreSubmatrix (F := F) w) = 0 := by
      ext t'
      simp only [Matrix.vecMul, dotProduct, mooreSubmatrix_apply, Pi.zero_apply]
      obtain ⟨ht1, ht2, hpar⟩ := hrect_par t'.1 r₂' t'.2 hr2'
      have hkv := hK_van ⟨t'.1, ht1⟩ ⟨r₂', ht2⟩ hpar
      rwa [hK_eq ⟨t'.1, ht1⟩ ⟨r₂', ht2⟩] at hkv
    have hP0 : (fun t' ↦ P t' r₂') = 0 := by
      rw [← Matrix.vecMul_one (fun t' ↦ P t' r₂'), ← hMB, ← Matrix.vecMul_vecMul, hvec,
        Matrix.zero_vecMul]
    exact congr_fun hP0 t
  have hx_sum : ∀ ℓ : Fin R, x ℓ = ∑ t : Fin d₁, g t * A t ℓ := fun ℓ ↦ by
    have h := congr_fun hxg ℓ
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h.symm
  have hJ_van : ∀ r₂' : ℕ, r₂' < d_v →
      ∑ ℓ ∈ J, (algebraMap F L (x ℓ) * γ ℓ) * (v ℓ) ^ (Fintype.card F ^ r₂') = 0 := by
    intro r₂' hr2'
    have hfull : ∑ ℓ : Fin R, (algebraMap F L (x ℓ) * γ ℓ) * (v ℓ) ^ (Fintype.card F ^ r₂') =
        ∑ t : Fin d₁, algebraMap F L (g t) * P t r₂' := by
      have h1 : ∀ ℓ : Fin R,
          (algebraMap F L (x ℓ) * γ ℓ) * (v ℓ) ^ (Fintype.card F ^ r₂') =
          ∑ t : Fin d₁, algebraMap F L (g t) *
            ((algebraMap F L (A t ℓ) * γ ℓ) * (v ℓ) ^ (Fintype.card F ^ r₂')) := fun ℓ ↦ by
        rw [hx_sum ℓ, map_sum, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ ↦ by rw [map_mul]; ring
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [← Finset.mul_sum]
    have h0 : ∑ ℓ : Fin R, (algebraMap F L (x ℓ) * γ ℓ) * (v ℓ) ^ (Fintype.card F ^ r₂') = 0 := by
      rw [hfull]
      exact Finset.sum_eq_zero fun t _ ↦ by rw [hP_van r₂' hr2' t, mul_zero]
    rw [← h0]
    exact Finset.sum_subset (Finset.subset_univ J) fun ℓ _ hℓ ↦ by
      have hx0' : x ℓ = 0 := by
        by_contra hne; exact hℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hne⟩)
      simp [hx0']
  let Q : Fin d_v → L := fun s ↦
    ∑ ℓ ∈ J.attach, algebraMap F L (Bmat s ℓ * x ℓ.1) * γ ℓ.1
  rcases exists_mul_eq_one_mooreSubmatrix hz_li with ⟨Bz, hMz⟩
  have hvec_z : Matrix.vecMul Q (mooreSubmatrix (F := F) z) = 0 := by
    ext s'
    simp only [Matrix.vecMul, dotProduct, mooreSubmatrix_apply, Pi.zero_apply]
    have hrew : ∑ s : Fin d_v, Q s * (z s) ^ (Fintype.card F ^ s'.1) =
        ∑ ℓ ∈ J, (algebraMap F L (x ℓ) * γ ℓ) * (v ℓ) ^ (Fintype.card F ^ s'.1) := by
      have hstep : ∀ ℓ : J,
          (algebraMap F L (x ℓ.1) * γ ℓ.1) * (v ℓ.1) ^ (Fintype.card F ^ s'.1) =
          ∑ s : Fin d_v, (algebraMap F L (Bmat s ℓ * x ℓ.1) * γ ℓ.1) *
            (z s) ^ (Fintype.card F ^ s'.1) := fun ℓ ↦ by
        conv_lhs => rw [hv_expand ℓ]
        have hsum_pow : (∑ s : Fin d_v, Bmat s ℓ • z s) ^ (Fintype.card F ^ s'.1) =
            ∑ s : Fin d_v, (Bmat s ℓ • z s) ^ (Fintype.card F ^ s'.1) := by
          have h := map_sum (FiniteField.frobeniusAlgHom F L ^ s'.1)
            (fun s ↦ Bmat s ℓ • z s) Finset.univ
          simpa only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] using h
        have hsm_pow : ∀ s : Fin d_v, (Bmat s ℓ • z s) ^ (Fintype.card F ^ s'.1) =
            Bmat s ℓ • z s ^ (Fintype.card F ^ s'.1) := fun s ↦ by
          have h := map_smul (FiniteField.frobeniusAlgHom F L ^ s'.1) (Bmat s ℓ) (z s)
          simpa only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] using h
        rw [hsum_pow, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [hsm_pow s, Algebra.smul_def, map_mul]; ring
      have hsum_attach :
          ∑ ℓ ∈ J, (algebraMap F L (x ℓ) * γ ℓ) * (v ℓ) ^ (Fintype.card F ^ s'.1) =
          ∑ ℓ ∈ J.attach,
            (algebraMap F L (x ℓ.1) * γ ℓ.1) * (v ℓ.1) ^ (Fintype.card F ^ s'.1) :=
        (Finset.sum_attach J fun ℓ ↦
          (algebraMap F L (x ℓ) * γ ℓ) * (v ℓ) ^ (Fintype.card F ^ s'.1)).symm
      rw [hsum_attach, Finset.sum_congr rfl fun ℓ _ ↦ hstep ℓ, Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.sum_mul]
    rw [hrew]
    exact hJ_van s'.1 s'.2
  have hQ0 : Q = 0 := by
    rw [← Matrix.vecMul_one Q, ← hMz, ← Matrix.vecMul_vecMul, hvec_z, Matrix.zero_vecMul]
  have hlin_rel : ∀ i₂ : Fin n, ∑ ℓ ∈ J, (algebraMap F L (x ℓ) * γ ℓ) *
      algebraMap F L (b ℓ i₂) = 0 := fun i₂ ↦ by
    have hcoeff : ∀ s : Fin d_v, (∑ ℓ ∈ J.attach, (algebraMap F L (x ℓ.1) * γ ℓ.1) *
        algebraMap F L (Bmat s ℓ)) = 0 := fun s ↦ by
      have hs0 := congr_fun hQ0 s
      dsimp only [Q, Pi.zero_apply] at hs0
      rw [← hs0]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [map_mul]; ring
    have hb_expand : ∀ ℓ : J, b ℓ.1 i₂ =
        ∑ s : Fin d_v, Bmat s ℓ * ((dualBasis α).repr (z s) i₂) := fun ℓ ↦ by
      have hv_rep := congr_arg ((dualBasis α).coord i₂) (hv_expand ℓ)
      have hleft : (dualBasis α).coord i₂ (v ℓ.1) = b ℓ.1 i₂ := by
        change (dualBasis α).repr (v ℓ.1) i₂ = b ℓ.1 i₂
        exact congr_fun (Module.Basis.repr_sum_self (dualBasis α) (b ℓ.1)) i₂
      rw [hleft, map_sum] at hv_rep
      simpa only [map_smul, Module.Basis.coord_apply, smul_eq_mul] using hv_rep
    have hattach :
        ∑ ℓ ∈ J, (algebraMap F L (x ℓ) * γ ℓ) * algebraMap F L (b ℓ i₂) =
        ∑ ℓ ∈ J.attach, (algebraMap F L (x ℓ.1) * γ ℓ.1) * algebraMap F L (b ℓ.1 i₂) :=
      (Finset.sum_attach J fun ℓ ↦
        (algebraMap F L (x ℓ) * γ ℓ) * algebraMap F L (b ℓ i₂)).symm
    rw [hattach]
    have hrew : ∀ ℓ : J, (algebraMap F L (x ℓ.1) * γ ℓ.1) * algebraMap F L (b ℓ.1 i₂) =
        ∑ s : Fin d_v, ((algebraMap F L (x ℓ.1) * γ ℓ.1) * algebraMap F L (Bmat s ℓ)) *
          algebraMap F L ((dualBasis α).repr (z s) i₂) := fun ℓ ↦ by
      rw [hb_expand ℓ, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [map_mul]; ring
    rw [Finset.sum_congr rfl fun ℓ _ ↦ hrew ℓ, Finset.sum_comm]
    exact Finset.sum_eq_zero fun s _ ↦ by rw [← Finset.sum_mul, hcoeff s, zero_mul]
  obtain ⟨ℓ₀, hℓ₀⟩ : J.Nonempty := Finset.card_pos.mp (hJcard.symm ▸ hd_min_pos)
  have hxℓ₀ : x ℓ₀ ≠ 0 := (Finset.mem_filter.mp hℓ₀).2
  have hle := matrixTensorRank_le_of_hasMatrixTensorRankLe
    (exists_rank_drop_of_linear_dep hC_decomp J hℓ₀ hxℓ₀ hlin_rel)
  change R ≤ R - 1 at hle
  omega

/-- **Roth's Tensor-Rank Distance Theorem (`ROTHTensorCodesForRankMetric`, Theorem 5; Subsection 3.2
line 423)**: for every $\mu \in \mathbb{N}$ and every finite field $F$, every nonzero codeword
$\Gamma \in \mathcal{C}(n, \mu, 3; q) \le (F^n)^{\otimes 3}$ has tensor-rank at least $\mu$. -/
theorem le_tensorRank3_of_mem_rothCode {n μ : ℕ} [NeZero n]
    (α : Module.Basis (Fin n) F L) {Γ : Tensor3 n F}
    (hΓ : Γ ∈ rothCode F α μ) (hΓne : Γ ≠ 0) :
    μ ≤ tensorRank3 Γ := by
  have hT_mem : tensorToMatrixEquiv α Γ ∈ evalRothCode α (rothSupport F n μ) :=
    (mem_rothCode_iff_evalRothCode α μ Γ).mp hΓ
  have hT_ne : tensorToMatrixEquiv α Γ ≠ 0 :=
    fun h0 ↦ hΓne ((tensorToMatrixEquiv α).map_eq_zero_iff.mp h0)
  rw [tensorRank3_eq_matrixTensorRank α Γ]
  exact le_matrixTensorRank_of_mem_evalRothCode_rothSupport α hT_mem hT_ne

/-- **Subsection 5.1 / Table 2 Row 7 (`\label{fig:sumupalgorithms}`, lines 1354, 1747)**:
For $n \ge 3$ and any finite field $F$ (including $q = 2$), Roth's evaluation code
$\mathcal{C}_\alpha(\mathcal{S}^{(\mathrm{Roth})}_5)$ has minimum tensor-rank distance at
least $5$. -/
theorem le_minTensorRankDist_evalRothCode_rothSupport_five {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (α : Module.Basis (Fin n) F L) :
    5 ≤ minTensorRankDist F (evalRothCode α (rothSupport F n 5)) := by
  have h22 : ((⟨2, by omega⟩ : Fin n), (⟨2, by omega⟩ : Fin n)) ∈ rothSupport F n 5 := by
    rw [rothSupport_def, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hpar ↦ ?_⟩
    have hle := ((mem_rothParityPairs _).mp hpar).1
    dsimp only at hle; omega
  rw [le_minTensorRankDist_iff _ (exists_ne_zero_mem_evalRothCode α _ ⟨_, h22⟩)]
  exact fun _ hC hCne ↦ le_matrixTensorRank_of_mem_evalRothCode_rothSupport α hC hCne

end RothDistanceAndDecoders

section MinTensorRankDist3

variable {F : Type*} [Field F]

variable (F) in
/-- Minimum tensor-rank distance $d_{\mathrm{trank}}(\mathcal{C})$ of an $F$-subspace
$\mathcal{C} \le (F^n)^{\otimes 3}$ (Subsection 3.2 line 423 & Subsection 5.1). -/
noncomputable def minTensorRankDist3 {n : ℕ} (C : Submodule F (Tensor3 n F)) : ℕ :=
  sInf {d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ tensorRank3Dist A B = d}

theorem minTensorRankDist3_def {n : ℕ} (C : Submodule F (Tensor3 n F)) :
    minTensorRankDist3 F C =
      sInf {d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ tensorRank3Dist A B = d} := by rfl

lemma le_minTensorRankDist3_iff {n : ℕ} (C : Submodule F (Tensor3 n F))
    (hC : ∃ Γ ∈ C, Γ ≠ 0) (m : ℕ) :
    m ≤ minTensorRankDist3 F C ↔ ∀ Γ ∈ C, Γ ≠ 0 → m ≤ tensorRank3 Γ := by
  rcases hC with ⟨Γ₀, hΓ₀, hΓ₀_ne⟩
  have hne : {d : ℕ | ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ tensorRank3Dist A B = d}.Nonempty :=
    ⟨tensorRank3Dist Γ₀ 0, Γ₀, hΓ₀, 0, C.zero_mem, hΓ₀_ne, rfl⟩
  rw [minTensorRankDist3_def, le_csInf_iff' hne]
  constructor
  · intro h Γ hΓ hΓne
    exact h (tensorRank3 Γ) ⟨Γ, hΓ, 0, C.zero_mem, hΓne, by simp [tensorRank3Dist_def]⟩
  · intro h _ hb
    rcases hb with ⟨A, hA, B, hB, hAB, rfl⟩
    simpa [tensorRank3Dist_def] using h (A - B) (C.sub_mem hA hB) (sub_ne_zero.mpr hAB)

end MinTensorRankDist3

section RothDecodersSection

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

/-- **Subsection 3.2 (line 423) & Subsection 5.1 (line 1353)**: Roth's $3$-tensor code
$\mathcal{C}(n, 3, 3; q) \le (F^n)^{\otimes 3}$ has minimum tensor-rank distance at least $3$
when $n \ge 2$. -/
theorem le_minTensorRankDist3_rothCode_three {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (α : Module.Basis (Fin n) F L) :
    3 ≤ minTensorRankDist3 F (rothCode F α 3) := by
  have h11 : ((⟨1, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)) ∈ rothSupport F n 3 := by
    rw [rothSupport_def, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hpar ↦ ?_⟩
    have hle := ((mem_rothParityPairs _).mp hpar).1; dsimp only at hle; omega
  rcases exists_ne_zero_mem_evalRothCode α _ ⟨_, h11⟩ with ⟨C₀, hC₀, hC₀ne⟩
  have hneG : ∃ Γ ∈ rothCode F α 3, Γ ≠ 0 :=
    ⟨(tensorToMatrixEquiv α).symm C₀,
      (mem_rothCode_iff_evalRothCode α 3 _).mpr (by simpa using hC₀),
      fun h0 ↦ hC₀ne (by simpa using congrArg (tensorToMatrixEquiv α) h0)⟩
  rw [le_minTensorRankDist3_iff _ hneG]
  exact fun _ hΓ hΓne ↦ le_tensorRank3_of_mem_rothCode α hΓ hΓne

/-- **Subsection 3.2 (line 423) & Subsection 5.1 (line 1354)**: Roth's $3$-tensor code
$\mathcal{C}(n, 5, 3; q) \le (F^n)^{\otimes 3}$ has minimum tensor-rank distance at least $5$
when $n \ge 3$. -/
theorem le_minTensorRankDist3_rothCode_five {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (α : Module.Basis (Fin n) F L) :
    5 ≤ minTensorRankDist3 F (rothCode F α 5) := by
  have h22 : ((⟨2, by omega⟩ : Fin n), (⟨2, by omega⟩ : Fin n)) ∈ rothSupport F n 5 := by
    rw [rothSupport_def, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hpar ↦ ?_⟩
    have hle := ((mem_rothParityPairs _).mp hpar).1; dsimp only at hle; omega
  rcases exists_ne_zero_mem_evalRothCode α _ ⟨_, h22⟩ with ⟨C₀, hC₀, hC₀ne⟩
  have hneG : ∃ Γ ∈ rothCode F α 5, Γ ≠ 0 :=
    ⟨(tensorToMatrixEquiv α).symm C₀,
      (mem_rothCode_iff_evalRothCode α 5 _).mpr (by simpa using hC₀),
      fun h0 ↦ hC₀ne (by simpa using congrArg (tensorToMatrixEquiv α) h0)⟩
  rw [le_minTensorRankDist3_iff _ hneG]
  exact fun _ hΓ hΓne ↦ le_tensorRank3_of_mem_rothCode α hΓ hΓne

/-- Unique tensor-rank-$\le 1$ decoder on $\mathcal{C}_\alpha(\mathcal{S}^{(\mathrm{Roth})}_3)$
(Subsection 5.1 line 1353, Table 2 Row 6 line 1742). -/
noncomputable def roth3Dec {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (R : Matrix (Fin n) (Fin n) L) : Option (Matrix (Fin n) (Fin n) L) :=
  @dite _ (∃ C ∈ evalRothCode α (rothSupport F n 3), matrixTensorRank F (R - C) ≤ 1)
    (Classical.propDecidable _) (fun h ↦ some h.choose) (fun _ ↦ none)

theorem roth3Dec_def {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (R : Matrix (Fin n) (Fin n) L) :
    roth3Dec α R =
      @dite _ (∃ C ∈ evalRothCode α (rothSupport F n 3), matrixTensorRank F (R - C) ≤ 1)
        (Classical.propDecidable _) (fun h ↦ some h.choose) (fun _ ↦ none) := by rfl

/-- **Subsection 5.1 / Table 2 Row 6 (lines 1353, 1742)**: For $n \ge 2$, any $C \in
\mathcal{C}_\alpha(\mathcal{S}^{(\mathrm{Roth})}_3)$, and any error $E$ with
$\mathrm{trank}_F(E) \le 1$, `roth3Dec α (C + E) = some C`. -/
theorem roth3Dec_add_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n) (α : Module.Basis (Fin n) F L)
    {C E : Matrix (Fin n) (Fin n) L} (hC : C ∈ evalRothCode α (rothSupport F n 3))
    (hE : matrixTensorRank F E ≤ 1) :
    roth3Dec α (C + E) = some C := by
  have h11 : ((⟨1, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)) ∈ rothSupport F n 3 := by
    rw [rothSupport_def, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hpar ↦ ?_⟩
    have hle := ((mem_rothParityPairs _).mp hpar).1; dsimp only at hle; omega
  have hdist := (le_minTensorRankDist_iff _
    (exists_ne_zero_mem_evalRothCode α _ ⟨_, h11⟩) 3).mp
    (le_minTensorRankDist_evalRothCode_rothSupport_three hn α)
  have hex : ∃ C₀ ∈ evalRothCode α (rothSupport F n 3),
      matrixTensorRank F ((C + E) - C₀) ≤ 1 := ⟨C, hC, by simpa⟩
  rw [roth3Dec_def, dite_eq_left hex]
  congr 1
  by_contra hne
  have h3 := hdist (hex.choose - C) ((evalRothCode α _).sub_mem hex.choose_spec.1 hC)
    (sub_ne_zero.mpr hne)
  have htri : matrixTensorRank F (hex.choose - C) ≤
      matrixTensorRank F ((C + E) - C) + matrixTensorRank F ((C + E) - hex.choose) := by
    rw [show hex.choose - C = ((C + E) - C) + (-((C + E) - hex.choose)) by abel]
    exact (matrixTensorRank_add_le _ _).trans_eq (by rw [matrixTensorRank_neg])
  have hE' : matrixTensorRank F ((C + E) - C) ≤ 1 := by simpa using hE
  have hch' := hex.choose_spec.2
  omega

/-- Unique tensor-rank-$\le 1$ decoder directly on Roth's tensor code
$\mathcal{C}(n, 3, 3; q) \le (F^n)^{\otimes 3}$. -/
noncomputable def roth3TensorDec {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (ΓR : Tensor3 n F) : Option (Tensor3 n F) :=
  (roth3Dec α (tensorToMatrixEquiv α ΓR)).map (tensorToMatrixEquiv α).symm

theorem roth3TensorDec_add_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n) (α : Module.Basis (Fin n) F L)
    {ΓC ΓE : Tensor3 n F} (hΓC : ΓC ∈ rothCode F α 3) (hΓE : tensorRank3 ΓE ≤ 1) :
    roth3TensorDec α (ΓC + ΓE) = some ΓC := by
  have hC := (mem_rothCode_iff_evalRothCode α 3 ΓC).mp hΓC
  have hE : matrixTensorRank F (tensorToMatrixEquiv α ΓE) ≤ 1 := by
    rwa [← tensorRank3_eq_matrixTensorRank α ΓE]
  rw [roth3TensorDec, map_add, roth3Dec_add_eq hn α hC hE, Option.map_some,
    LinearEquiv.symm_apply_apply]

/-- **Subsection 5.1 (line 1353)**: For $n \ge 2$, the set of errors correctable by `roth3Dec` /
`roth3TensorDec` has cardinality $\frac{(q^n - 1)^3}{(q - 1)^2} + 1$. -/
theorem natCard_roth3CorrectableErrs_ge {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (α : Module.Basis (Fin n) F L) :
    let q : ℚ := Fintype.card F
    ((q ^ n - 1) ^ 3 / (q - 1) ^ 2 + 1 : ℚ) ≤
      (Nat.card {ΓE : Tensor3 n F // ∀ ΓC ∈ rothCode F α 3,
        roth3TensorDec α (ΓC + ΓE) = some ΓC} : ℚ) := by
  classical
  dsimp only
  rw [← natCard_tensorRank3_le_one_rat (F := F) n]
  exact_mod_cast Nat.card_le_card_of_injective
    (fun ΓE : {ΓE : Tensor3 n F // tensorRank3 ΓE ≤ 1} ↦
      (⟨ΓE.1, fun _ hC ↦ roth3TensorDec_add_eq hn α hC ΓE.2⟩ :
        {ΓE : Tensor3 n F // ∀ ΓC ∈ rothCode F α 3, roth3TensorDec α (ΓC + ΓE) = some ΓC}))
    (fun _ _ hab ↦ Subtype.ext (congrArg
      (fun x : {ΓE : Tensor3 n F // ∀ ΓC ∈ rothCode F α 3,
        roth3TensorDec α (ΓC + ΓE) = some ΓC} ↦ x.1) hab))

/-- Unique tensor-rank-$\le 2$ decoder on $\mathcal{C}_\alpha(\mathcal{S}^{(\mathrm{Roth})}_5)$
(Subsection 5.1 line 1354, Table 2 Row 7 line 1744). -/
noncomputable def roth5Dec {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (R : Matrix (Fin n) (Fin n) L) : Option (Matrix (Fin n) (Fin n) L) :=
  @dite _ (∃ C ∈ evalRothCode α (rothSupport F n 5), matrixTensorRank F (R - C) ≤ 2)
    (Classical.propDecidable _) (fun h ↦ some h.choose) (fun _ ↦ none)

theorem roth5Dec_def {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (R : Matrix (Fin n) (Fin n) L) :
    roth5Dec α R =
      @dite _ (∃ C ∈ evalRothCode α (rothSupport F n 5), matrixTensorRank F (R - C) ≤ 2)
        (Classical.propDecidable _) (fun h ↦ some h.choose) (fun _ ↦ none) := by rfl

/-- **Subsection 5.1 / Table 2 Row 7 (lines 1354, 1746)**: For $n \ge 3$ and any finite field
$F$ (including $q = 2$), any $C \in \mathcal{C}_\alpha(\mathcal{S}^{(\mathrm{Roth})}_5)$, and
any error $E$ with $\mathrm{trank}_F(E) \le 2$, `roth5Dec α (C + E) = some C`. -/
theorem roth5Dec_add_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n) (α : Module.Basis (Fin n) F L)
    {C E : Matrix (Fin n) (Fin n) L} (hC : C ∈ evalRothCode α (rothSupport F n 5))
    (hE : matrixTensorRank F E ≤ 2) :
    roth5Dec α (C + E) = some C := by
  have h22 : ((⟨2, by omega⟩ : Fin n), (⟨2, by omega⟩ : Fin n)) ∈ rothSupport F n 5 := by
    rw [rothSupport_def, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hpar ↦ ?_⟩
    have hle := ((mem_rothParityPairs _).mp hpar).1; dsimp only at hle; omega
  have hdist := (le_minTensorRankDist_iff _
    (exists_ne_zero_mem_evalRothCode α _ ⟨_, h22⟩) 5).mp
    (le_minTensorRankDist_evalRothCode_rothSupport_five hn α)
  have hex : ∃ C₀ ∈ evalRothCode α (rothSupport F n 5),
      matrixTensorRank F ((C + E) - C₀) ≤ 2 := ⟨C, hC, by simpa⟩
  rw [roth5Dec_def, dite_eq_left hex]
  congr 1
  by_contra hne
  have h5 := hdist (hex.choose - C) ((evalRothCode α _).sub_mem hex.choose_spec.1 hC)
    (sub_ne_zero.mpr hne)
  have htri : matrixTensorRank F (hex.choose - C) ≤
      matrixTensorRank F ((C + E) - C) + matrixTensorRank F ((C + E) - hex.choose) := by
    rw [show hex.choose - C = ((C + E) - C) + (-((C + E) - hex.choose)) by abel]
    exact (matrixTensorRank_add_le _ _).trans_eq (by rw [matrixTensorRank_neg])
  have hE' : matrixTensorRank F ((C + E) - C) ≤ 2 := by simpa using hE
  have hch' := hex.choose_spec.2
  omega

/-- Unique tensor-rank-$\le 2$ decoder directly on Roth's tensor code
$\mathcal{C}(n, 5, 3; q) \le (F^n)^{\otimes 3}$. -/
noncomputable def roth5TensorDec {n : ℕ} [NeZero n] (α : Module.Basis (Fin n) F L)
    (ΓR : Tensor3 n F) : Option (Tensor3 n F) :=
  (roth5Dec α (tensorToMatrixEquiv α ΓR)).map (tensorToMatrixEquiv α).symm

theorem roth5TensorDec_add_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n) (α : Module.Basis (Fin n) F L)
    {ΓC ΓE : Tensor3 n F} (hΓC : ΓC ∈ rothCode F α 5) (hΓE : tensorRank3 ΓE ≤ 2) :
    roth5TensorDec α (ΓC + ΓE) = some ΓC := by
  have hC := (mem_rothCode_iff_evalRothCode α 5 ΓC).mp hΓC
  have hE : matrixTensorRank F (tensorToMatrixEquiv α ΓE) ≤ 2 := by
    rwa [← tensorRank3_eq_matrixTensorRank α ΓE]
  rw [roth5TensorDec, map_add, roth5Dec_add_eq hn α hC hE, Option.map_some,
    LinearEquiv.symm_apply_apply]

/-- **Subsection 5.1 / Equation (17) (lines 1354–1359)**: For $n \ge 3$, the number of errors in
$(F^n)^{\otimes 3}$ correctable by `roth5TensorDec` on $\mathcal{C}(n, 5, 3; q)$ is at least
the Equation (17) count of tensors of tensor-rank at most $2$. -/
theorem natCard_roth5CorrectableErrs_ge {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (α : Module.Basis (Fin n) F L) :
    let q : ℚ := Fintype.card F
    (q * (q ^ n - 1) ^ 3 * (q ^ (n - 1) - 1) ^ 2 / ((q - 1) ^ 3 * (q ^ 2 - 1)) *
        ((1 / 2 : ℚ) * q ^ 2 * (q + 1) * (q ^ (n - 1) - 1) + 3 * (q - 1)) +
      (q ^ n - 1) ^ 3 / (q - 1) ^ 2 + 1 : ℚ) ≤
      (Nat.card {ΓE : Tensor3 n F // ∀ ΓC ∈ rothCode F α 5,
        roth5TensorDec α (ΓC + ΓE) = some ΓC} : ℚ) := by
  classical
  dsimp only
  rw [← natCard_tensorRank3_le_two (F := F) (by omega : 2 ≤ n)]
  exact_mod_cast Nat.card_le_card_of_injective
    (fun ΓE : {ΓE : Tensor3 n F // tensorRank3 ΓE ≤ 2} ↦
      (⟨ΓE.1, fun _ hC ↦ roth5TensorDec_add_eq hn α hC ΓE.2⟩ :
        {ΓE : Tensor3 n F // ∀ ΓC ∈ rothCode F α 5, roth5TensorDec α (ΓC + ΓE) = some ΓC}))
    (fun _ _ hab ↦ Subtype.ext (congrArg
      (fun x : {ΓE : Tensor3 n F // ∀ ΓC ∈ rothCode F α 5,
        roth5TensorDec α (ΓC + ΓE) = some ΓC} ↦ x.1) hab))

end RothDecodersSection

section ZMod2BoundaryAndWitnesses

/-- Over $\mathbb{F}_2$, no $[4, 2, 3]_2$ linear Hamming-metric code exists, so for any $n \ge 3$
the pair $(1, 2)$ does not belong to $\mathcal{S}(n, 5, 3; 2)$ (hence $|\mathcal{S}(n, 5, 3; 2)|
< 10$). Even so, `le_minTensorRankDist_evalRothCode_rothSupport_five` and `roth5Dec_add_eq`
hold unconditionally over $\mathbb{F}_2$. -/
theorem not_mem_rothParityPairs_one_two_zmod2 {n : ℕ} (hn : 3 ≤ n) :
    ((⟨1, by omega⟩ : Fin n), (⟨2, by omega⟩ : Fin n)) ∉ rothParityPairs (ZMod 2) n 5 := by
  intro hmem
  rcases (mem_rothParityPairs _).mp hmem with ⟨_, C, hdim, hdist⟩
  let C4 : TauCeti.LinearCode (ZMod 2) (Fin 4) := C
  have hdim4 : Module.finrank (ZMod 2) C4 = 2 := hdim
  have hdist4 : Set.hammingMinDist (C4 : Set (Fin 4 → ZMod 2)) = 3 := by
    rw [hammingMinDist_congr_dec (fun _ ↦ inferInstance) (fun _ ↦ Classical.decEq (ZMod 2))]
    exact hdist
  have hCne : C4 ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim4; omega
  have hC_card : Nat.card C4 = 4 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hdim4, Nat.card_eq_fintype_card, ZMod.card]
    norm_num
  have hge3 : ∀ x ∈ C4, x ≠ 0 → 3 ≤ hammingNorm x := fun x hx hx0 ↦ by
    have h1 := Set.le_hammingMinDist_iff_hammingNorm
      (E := C4.toAddSubgroup) (fun hbot ↦ hCne (Submodule.toAddSubgroup_injective hbot)) (d := 3)
    exact h1.mp hdist4.symm.le x hx hx0
  obtain ⟨u, huC, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hCne
  have hex_v : ∃ v ∈ C4, v ≠ 0 ∧ v ≠ u := by
    by_contra hno
    push Not at hno
    let S : Finset (Fin 4 → ZMod 2) := {0, u}
    have hsub : ∀ x : C4, x.1 ∈ S := fun x ↦ by
      by_cases hx0 : x.1 = 0
      · rw [hx0]; exact Finset.mem_insert_self 0 {u}
      · rw [hno x.1 x.2 hx0]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u)
    have hinj : Function.Injective (fun x : C4 ↦ (⟨x.1, hsub x⟩ : S)) := fun a b hab ↦
      Subtype.ext (Subtype.mk.inj hab)
    have hle : Nat.card C4 ≤ Nat.card S := Nat.card_le_card_of_injective _ hinj
    have hS_le : Nat.card S ≤ 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact Finset.card_insert_le 0 {u}
    omega
  obtain ⟨v, hvC, hv0, hvu⟩ := hex_v
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have huvC : u + v ∈ C4 := C4.add_mem huC hvC
  have huv0 : u + v ≠ 0 := fun h0 ↦ by
    apply hvu
    ext i
    have hi := congr_fun h0 i
    simp only [Pi.add_apply, Pi.zero_apply] at hi
    rcases hz2 (u i) with hu | hu <;> rcases hz2 (v i) with hv | hv <;> rw [hu, hv] at hi ⊢
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
  have hwt_u := hge3 u huC hu0
  have hwt_v := hge3 v hvC hv0
  have hwt_uv := hge3 (u + v) huvC huv0
  have hzero_le : ∀ w : Fin 4 → ZMod 2, 3 ≤ hammingNorm w →
      (Finset.univ.filter fun i : Fin 4 ↦ w i = 0).card ≤ 1 := fun w hw ↦ by
    have hpart : (Finset.univ.filter fun i : Fin 4 ↦ w i ≠ 0).card +
        (Finset.univ.filter fun i : Fin 4 ↦ w i = 0).card = 4 := by
      simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
        (p := fun i ↦ w i ≠ 0)
    rw [hammingNorm] at hw; omega
  have hboth : (Finset.univ.filter fun i : Fin 4 ↦ (u + v) i ≠ 0) ⊆
      (Finset.univ.filter fun i : Fin 4 ↦ u i = 0) ∪
      (Finset.univ.filter fun i : Fin 4 ↦ v i = 0) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra hnot
    simp only [not_or, Finset.mem_univ, true_and] at hnot
    apply hi.2
    simp only [Pi.add_apply]
    have hu1 : u i = 1 := (hz2 (u i)).resolve_left hnot.1
    have hv1 : v i = 1 := (hz2 (v i)).resolve_left hnot.2
    rw [hu1, hv1]; decide
  have hle_sum := (Finset.card_le_card hboth).trans (Finset.card_union_le _ _)
  have hzu := hzero_le u hwt_u
  have hzv := hzero_le v hwt_v
  rw [hammingNorm] at hwt_uv
  omega

/-- Intended-domain joint non-vacuity witness over $\mathbb{F}_2$ and $n = 3$ ($\mathbb{F}_8$):
`le_minTensorRankDist3_rothCode_five`, `roth5TensorDec_add_eq`, and `roth5Dec_add_eq` apply
nontrivially to $\mathcal{C}(3, 5, 3; 2)$. -/
theorem exists_roth_five_witness_zmod2 :
    ∃ (L : Type) (_ : Field L) (_ : Algebra (ZMod 2) L) (α : Module.Basis (Fin 3) (ZMod 2) L),
      5 ≤ minTensorRankDist3 (ZMod 2) (rothCode (ZMod 2) α 5) ∧
        ∀ ΓC ∈ rothCode (ZMod 2) α 5, ∀ ΓE : Tensor3 3 (ZMod 2), tensorRank3 ΓE ≤ 2 →
          roth5TensorDec α (ΓC + ΓE) = some ΓC := by
  obtain ⟨L, _, _, hdim, b, hb⟩ := exists_field_example3_7
  let α := example3_7_normalBasis hdim b hb
  exact ⟨L, inferInstance, inferInstance, α,
    le_minTensorRankDist3_rothCode_five le_rfl α,
    fun ΓC hΓC ΓE hΓE ↦ roth5TensorDec_add_eq le_rfl α hΓC hΓE⟩

end ZMod2BoundaryAndWitnesses

end Papers.arxiv_2604_16105
