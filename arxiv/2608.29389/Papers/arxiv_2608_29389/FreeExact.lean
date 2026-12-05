module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duy Ho, "On systematicity of linear
   function-correcting codes", arXiv:2608.29389 (v1), https://arxiv.org/abs/2608.29389. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29389.UEPCorrespondence
public import PaperLib.InformationTheory.Coding.ResidualGriesmer

/-!
# Free Linear Separation Problem and Rank-One Optimality

Determines the exact optimal free linear redundancy `r_f^{free,lin}(d) = N_q^{lin}(l, d) - l`,
proves van Gils's bounds on shortest separation-vector code lengths, deduces the general
lower bound on systematic linear redundancy, and establishes the exact optimal redundancies
`d - 1` and `2t` for surjective rank-one linear functions.

## Main declarations

* `Papers.arxiv_2608_29389.optFCCRedundancy_le_optSysLinRedundancy` and
  `optFreeLinRedundancy_le_optSysLinRedundancy`: monotonicity inequalities between optimal
  redundancies.
* `Papers.arxiv_2608_29389.HasSepVectorParams` and `minSepLength`: shortest linear code length
  `n_q(s)` realizing a separation vector `s`.
* `Papers.arxiv_2608_29389.minSepLength_append_le` and `le_minSepLength_drop_last`: van Gils's
  subadditivity and shortening bounds on `n_q(s)`.
* `Papers.arxiv_2608_29389.exists_linearEncoding_sep_iff_hasLinearCodeParams` and
  `optFreeLinRedundancy_eq`: exact determination `r_f^{free,lin}(d) = N_q^{lin}(l, d) - l`.
* `Papers.arxiv_2608_29389.minLinearCodeLength_sub_le_optSysLinRedundancy`: general lower
  bound on systematic linear redundancy.
* `Papers.arxiv_2608_29389.optSysLinRedundancy_rank_one` and `optFCCRedundancy_rank_one`:
  exact optimal redundancies `d - 1` and `2t` for surjective rank-one linear functions.

## Source correspondence

* `rem:optimal-redundancy-relation` (`systematicity.tex:788-801`):
  `optFCCRedundancy_le_optSysLinRedundancy`, `optFreeLinRedundancy_le_optSysLinRedundancy`
* `lem:vangils-bounds` (`systematicity.tex:815-828`): `minSepLength_append_le`,
  `le_minSepLength_drop_last`
* `thm:free-exact` (`systematicity.tex:830-865`):
  `exists_linearEncoding_sep_iff_hasLinearCodeParams`, `optFreeLinRedundancy_eq`
* `cor:systematic-lower` (`systematicity.tex:881-889`):
  `minLinearCodeLength_sub_le_optSysLinRedundancy`
* `cor:rank-one-coordinate` (`systematicity.tex:891-916`): `optSysLinRedundancy_rank_one`
* `cor:rank-one-fcc-optimal` (`systematicity.tex:924-931`): `optFCCRedundancy_rank_one`
-/

namespace Papers.arxiv_2608_29389

open scoped Matrix

@[expose] public section

section RedundancyRelations

variable {F : Type*} [Field F] [DecidableEq F]
variable {V : Type*} [AddCommGroup V] [Module F V]

/-- Hamming norm of `Fin.append x y` equals `hammingNorm x + hammingNorm y`. -/
theorem hammingNorm_append {m n : ℕ} (x : Fin m → F) (y : Fin n → F) :
    hammingNorm (Fin.append x y) = hammingNorm x + hammingNorm y := by
  classical
  simp only [hammingNorm]
  have huniv : (Finset.univ : Finset (Fin (m + n))) =
      (Finset.univ.image (Fin.castAdd n)) ∪ (Finset.univ.image (Fin.natAdd m)) := by
    ext idx
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and]
    refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
    exact Fin.addCases (fun i ↦ Or.inl ⟨i, rfl⟩) (fun j ↦ Or.inr ⟨j, rfl⟩) idx
  have hdisj : Disjoint
      ((Finset.univ.image (Fin.castAdd n)).filter (fun idx ↦ Fin.append x y idx ≠ 0))
      ((Finset.univ.image (Fin.natAdd m)).filter (fun idx ↦ Fin.append x y idx ≠ 0)) := by
    rw [Finset.disjoint_left]
    intro idx h1 h2
    rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨j, _, hj⟩
    have hval := congrArg Fin.val hj
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    have := i.2
    omega
  rw [huniv, Finset.filter_union, Finset.card_union_of_disjoint hdisj,
    Finset.filter_image, Finset.filter_image,
    Finset.card_image_of_injective _ (Fin.castAdd_injective m n),
    Finset.card_image_of_injective _ (Fin.natAdd_injective n m)]
  simp only [Fin.append_left, Fin.append_right]

/-- Hamming distance of appended tuples splits as the sum of component Hamming distances. -/
theorem hammingDist_append {m n : ℕ} (x₁ x₂ : Fin m → F) (y₁ y₂ : Fin n → F) :
    hammingDist (Fin.append x₁ y₁) (Fin.append x₂ y₂) = hammingDist x₁ x₂ + hammingDist y₁ y₂ := by
  rw [hammingDist_comm, hammingDist_eq_hammingNorm, hammingDist_comm x₁ x₂,
    hammingDist_eq_hammingNorm, hammingDist_comm y₁ y₂, hammingDist_eq_hammingNorm]
  have heq : -Fin.append x₂ y₂ + Fin.append x₁ y₁ = Fin.append (-x₂ + x₁) (-y₂ + y₁) := by
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro i
      simp [Fin.append_left]
    · intro j
      simp [Fin.append_right]
  rw [heq, hammingNorm_append]

/-- Every linear function admits a systematic linear encoding achieving any separation `d`. -/
theorem exists_sysLinearEncoding_sep {k l : ℕ} (E : Module.Basis (Fin k) F V)
    (f : V →ₗ[F] (Fin l → F)) (d : ℕ) :
    ∃ (r : ℕ) (Enc : V →ₗ[F] (Fin (k + r) → F)),
      IsEncoding Enc ∧ IsSystematic E Enc ∧ (d : ℕ∞) ≤ funcSepDist Enc f := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · intro u v _
      exact E.equivFun.injective (Subsingleton.elim _ _)
    · refine ⟨fun _ ↦ 0, fun v ↦ ?_⟩
      ext idx
      exact Fin.elim0 idx
    · rw [le_funcSepDist_iff]
      intro u v huv
      have huv_eq : u = v := E.equivFun.injective (Subsingleton.elim _ _)
      exact absurd (congrArg f huv_eq) huv
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    let repMap : (Fin k → F) →ₗ[F] (Fin (k * d) → F) :=
      { toFun := fun x idx ↦ x ⟨idx.1 % k, Nat.mod_lt idx.1 hkpos⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let Enc : V →ₗ[F] (Fin (k + k * d) → F) :=
      { toFun := fun v ↦ Fin.append (E.equivFun v) (repMap (E.equivFun v))
        map_add' := fun u v ↦ by
          ext idx
          refine Fin.addCases ?_ ?_ idx
          · intro i
            simp [Fin.append_left]
          · intro j
            simp [Fin.append_right, repMap]
        map_smul' := fun c v ↦ by
          ext idx
          refine Fin.addCases ?_ ?_ idx
          · intro i
            simp [Fin.append_left]
          · intro j
            simp [Fin.append_right, repMap] }
    have hSys : IsSystematic E Enc := ⟨fun v ↦ repMap (E.equivFun v), fun _ ↦ rfl⟩
    refine ⟨k * d, Enc, hSys.isEncoding, hSys, ?_⟩
    rw [le_funcSepDist_iff]
    intro u v huv
    have huv_ne : u ≠ v := fun h ↦ huv (congrArg f h)
    have hcoord_ne : E.equivFun u ≠ E.equivFun v := fun h ↦ huv_ne (E.equivFun.injective h)
    have hex : ∃ i₀ : Fin k, E.equivFun u i₀ ≠ E.equivFun v i₀ := by
      by_contra hall
      push Not at hall
      exact hcoord_ne (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    let phi : Fin d → Fin (k * d) := fun m ↦ ⟨m.1 * k + i₀.1, by
      have hm : m.1 < d := m.2
      have hi : i₀.1 < k := i₀.2
      calc
        m.1 * k + i₀.1 < m.1 * k + k := Nat.add_lt_add_left hi _
        _ = (m.1 + 1) * k := by ring
        _ ≤ d * k := Nat.mul_le_mul_right k hm
        _ = k * d := Nat.mul_comm d k⟩
    have hsub : Finset.image phi Finset.univ ⊆
        Finset.univ.filter (fun idx : Fin (k * d) ↦
          repMap (E.equivFun u) idx ≠ repMap (E.equivFun v) idx) := by
      intro idx hidx
      rcases Finset.mem_image.mp hidx with ⟨m, _, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp [repMap, phi]
      have hmod : (m.1 * k + i₀.1) % k = i₀.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i₀.2]
      have hfin : (⟨(m.1 * k + i₀.1) % k, Nat.mod_lt _ hkpos⟩ : Fin k) = i₀ :=
        Fin.ext hmod
      rw [hfin]
      exact hi₀
    have hinj : Function.Injective phi := by
      intro m₁ m₂ heq
      have hval : m₁.1 * k + i₀.1 = m₂.1 * k + i₀.1 := congrArg Fin.val heq
      have hmul : m₁.1 * k = m₂.1 * k := Nat.add_right_cancel hval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hkpos hmul)
    have hrep_ge : d ≤ hammingDist (repMap (E.equivFun u)) (repMap (E.equivFun v)) := by
      calc
        d = (Finset.univ : Finset (Fin d)).card := by simp
        _ = (Finset.image phi Finset.univ).card :=
              (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (Finset.univ.filter (fun idx : Fin (k * d) ↦
              repMap (E.equivFun u) idx ≠ repMap (E.equivFun v) idx)).card :=
            Finset.card_le_card hsub
        _ = hammingDist (repMap (E.equivFun u)) (repMap (E.equivFun v)) := by
            simp [hammingDist]
    have hdist_eq : hammingDist (Enc u) (Enc v) =
        hammingDist (E.equivFun u) (E.equivFun v) +
        hammingDist (repMap (E.equivFun u)) (repMap (E.equivFun v)) :=
      hammingDist_append _ _ _ _
    omega

/-- Remark `rem:optimal-redundancy-relation` (1): `r_f(k, t) ≤ r_{f,E}^{sys,lin}(2t + 1)`. -/
theorem optFCCRedundancy_le_optSysLinRedundancy {k l : ℕ} (E : Module.Basis (Fin k) F V)
    (f : V →ₗ[F] (Fin l → F)) (t : ℕ) :
    optFCCRedundancy E f t ≤ optSysLinRedundancy E f (2 * t + 1) := by
  obtain ⟨r₀, Enc₀, hEnc₀, hSys₀, hsep₀⟩ := exists_sysLinearEncoding_sep E f (2 * t + 1)
  have hne : { r : ℕ | ∃ Enc : V →ₗ[F] (Fin (k + r) → F),
      IsEncoding Enc ∧ IsSystematic E Enc ∧ ((2 * t + 1 : ℕ) : ℕ∞) ≤ funcSepDist Enc f }.Nonempty :=
    ⟨r₀, Enc₀, hEnc₀, hSys₀, hsep₀⟩
  refine le_csInf hne ?_
  rintro r ⟨Enc, _, hSys, hsep⟩
  exact optFCCRedundancy_le_of_exists ((isFunctionCorrectingCode_iff E f t Enc).mpr ⟨hSys, hsep⟩)

/-- Remark `rem:optimal-redundancy-relation` (2): `r_f^{free,lin}(d) ≤ r_{f,E}^{sys,lin}(d)`. -/
theorem optFreeLinRedundancy_le_optSysLinRedundancy {k l : ℕ} (E : Module.Basis (Fin k) F V)
    (f : V →ₗ[F] (Fin l → F)) (d : ℕ) :
    optFreeLinRedundancy (k := k) f d ≤ optSysLinRedundancy E f d := by
  obtain ⟨r₀, Enc₀, hEnc₀, hSys₀, hsep₀⟩ := exists_sysLinearEncoding_sep E f d
  have hne : { r : ℕ | ∃ Enc : V →ₗ[F] (Fin (k + r) → F),
      IsEncoding Enc ∧ IsSystematic E Enc ∧ (d : ℕ∞) ≤ funcSepDist Enc f }.Nonempty :=
    ⟨r₀, Enc₀, hEnc₀, hSys₀, hsep₀⟩
  refine le_csInf hne ?_
  rintro r ⟨Enc, hEnc, _, hsep⟩
  exact optFreeLinRedundancy_le_of_exists hEnc hsep

end RedundancyRelations

section VanGils

variable (F : Type*) [Field F] [DecidableEq F]

/-- Existence of an `m`-dimensional linear code over `F` of length `n` admitting a full-row-rank
generator matrix `G` whose `i`-th input separation is at least `s i`. -/
def HasSepVectorParams {m : ℕ} (n : ℕ) (s : Fin m → ℕ) : Prop :=
  ∃ G : Matrix (Fin m) (Fin n) F,
    LinearIndependent F G.row ∧ ∀ i : Fin m, (s i : ℕ∞) ≤ matrixInputSep G i

/-- Unfolding lemma for `HasSepVectorParams`. -/
theorem hasSepVectorParams_def {m : ℕ} (n : ℕ) (s : Fin m → ℕ) :
    HasSepVectorParams F n s =
      ∃ G : Matrix (Fin m) (Fin n) F,
        LinearIndependent F G.row ∧ ∀ i : Fin m, (s i : ℕ∞) ≤ matrixInputSep G i := rfl

/-- Shortest length `n_q(s)` of an `m`-dimensional linear code over `F` admitting a generator
matrix `G` with `s_i(G) ≥ s_i` for all `i`. -/
noncomputable def minSepLength {m : ℕ} (s : Fin m → ℕ) : ℕ :=
  sInf { n : ℕ | HasSepVectorParams F n s }

/-- Unfolding lemma for `minSepLength`. -/
theorem minSepLength_def {m : ℕ} (s : Fin m → ℕ) :
    minSepLength F s = sInf { n : ℕ | HasSepVectorParams F n s } := rfl

variable {F}

private lemma exists_hasSepVectorParams {m : ℕ} (s : Fin m → ℕ) :
    ∃ n : ℕ, HasSepVectorParams F n s := by
  induction m with
  | zero =>
    refine ⟨0, ![], ?_, fun i ↦ Fin.elim0 i⟩
    rw [Fintype.linearIndependent_iff]
    intro g _ i
    exact Fin.elim0 i
  | succ m ih =>
    obtain ⟨n₀, G₀, hli₀, hsep₀⟩ := ih (Fin.tail s)
    let w : ℕ := max (s 0) 1
    let G : Matrix (Fin (m + 1)) (Fin (w + n₀)) F :=
      Matrix.of fun i j ↦
        Fin.cases
          (Fin.addCases (fun _ ↦ 1) (fun _ ↦ 0) j)
          (fun r ↦ Fin.addCases (fun _ ↦ 0) (fun c ↦ G₀ r c) j)
          i
    refine ⟨w + n₀, G, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro a ha
      have h0 : ∀ j : Fin w, a 0 = 0 := by
        intro j
        have hj := congr_fun ha (Fin.castAdd n₀ j)
        simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul,
          Pi.zero_apply, Fin.sum_univ_succ] at hj
        simpa [G] using hj
      have ha0 : a 0 = 0 := h0 ⟨0, by omega⟩
      have htail : Fin.tail a = 0 := by
        rw [Fintype.linearIndependent_iff] at hli₀
        refine funext fun k ↦ hli₀ (Fin.tail a) ?_ k
        ext j
        have hj := congr_fun ha (Fin.natAdd w j)
        simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul,
          Pi.zero_apply, Fin.sum_univ_succ, G, Matrix.of_apply, Fin.cases_zero,
          Fin.addCases_right, mul_zero, zero_add, Fin.cases_succ] at hj ⊢
        exact hj
      intro i
      refine Fin.cases ha0 (fun k ↦ congr_fun htail k) i
    · intro i
      rw [le_matrixInputSep_iff]
      revert i
      refine Fin.cases ?_ ?_
      · intro a hai
        have hsub : (Finset.univ.image (fun j : Fin w ↦ Fin.castAdd n₀ j)) ⊆
            Finset.univ.filter (fun idx : Fin (w + n₀) ↦ (a ᵥ* G) idx ≠ 0) := by
          intro idx hidx
          rcases Finset.mem_image.mp hidx with ⟨j, _, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change ∑ r : Fin (m + 1), a r * G r (Fin.castAdd n₀ j) ≠ 0
          rw [Fin.sum_univ_succ]
          simpa [G] using hai
        calc
          s 0 ≤ w := le_max_left _ _
          _ = (Finset.univ.image (fun j : Fin w ↦ Fin.castAdd n₀ j)).card := by
                rw [Finset.card_image_of_injective _ (Fin.castAdd_injective w n₀)]
                simp
          _ ≤ (Finset.univ.filter (fun idx : Fin (w + n₀) ↦ (a ᵥ* G) idx ≠ 0)).card :=
                Finset.card_le_card hsub
          _ = hammingNorm (a ᵥ* G) := by simp [hammingNorm]
      · intro k a hai
        have hsep_k := (le_matrixInputSep_iff G₀ k (Fin.tail s k)).mp (hsep₀ k) (Fin.tail a) hai
        have hsub : (Finset.univ.filter (fun j : Fin n₀ ↦ (Fin.tail a ᵥ* G₀) j ≠ 0)).image
            (fun j : Fin n₀ ↦ Fin.natAdd w j) ⊆
            Finset.univ.filter (fun idx : Fin (w + n₀) ↦ (a ᵥ* G) idx ≠ 0) := by
          intro idx hidx
          rcases Finset.mem_image.mp hidx with ⟨j, hj, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          change ∑ r : Fin (m + 1), a r * G r (Fin.natAdd w j) ≠ 0
          rw [Fin.sum_univ_succ]
          simp only [G, Matrix.of_apply, Fin.cases_zero, Fin.addCases_right, mul_zero, zero_add,
            Fin.cases_succ]
          exact hj
        calc
          s k.succ = Fin.tail s k := rfl
          _ ≤ hammingNorm (Fin.tail a ᵥ* G₀) := hsep_k
          _ = ((Finset.univ.filter (fun j : Fin n₀ ↦ (Fin.tail a ᵥ* G₀) j ≠ 0)).image
                (fun j : Fin n₀ ↦ Fin.natAdd w j)).card := by
                rw [Finset.card_image_of_injective _ (Fin.natAdd_injective n₀ w)]
                simp [hammingNorm]
          _ ≤ (Finset.univ.filter (fun idx : Fin (w + n₀) ↦ (a ᵥ* G) idx ≠ 0)).card :=
                Finset.card_le_card hsub
          _ = hammingNorm (a ᵥ* G) := by simp [hammingNorm]

/-- `n_q(d, ..., d) = N_q^{lin}(l, d)` for `1 ≤ d`. -/
theorem minSepLength_const_eq_minLinearCodeLength (l d : ℕ) (_hd : 1 ≤ d) :
    minSepLength F (fun _ : Fin l ↦ d) = TauCeti.minLinearCodeLength F l d := by
  have hiff : ∀ N : ℕ, HasSepVectorParams F N (fun _ : Fin l ↦ d) ↔
      TauCeti.HasLinearCodeParams F N l d := by
    intro N
    rw [TauCeti.hasLinearCodeParams_iff]
    constructor
    · rintro ⟨G, hli, hsep⟩
      refine ⟨G.generatedBy, ?_, ?_⟩
      · rw [Matrix.finrank_generatedBy]
        have hcard := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
          (Matrix.isGeneratorMatrix_generatedBy G) hli
        rw [Matrix.finrank_generatedBy] at hcard
        simpa using hcard.symm
      · intro c hc hc0
        rcases Matrix.mem_generatedBy_iff.mp hc with ⟨a, rfl⟩
        have ha : a ≠ 0 := by
          rintro rfl
          simp at hc0
        have hex : ∃ i : Fin l, a i ≠ 0 := by
          by_contra hall
          push Not at hall
          exact ha (funext hall)
        rcases hex with ⟨i, hai⟩
        exact (le_matrixInputSep_iff G i d).mp (hsep i) a hai
    · rintro ⟨C, hdim, hdist⟩
      obtain ⟨G', hG', hli'⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
      let G : Matrix (Fin l) (Fin N) F := G'.submatrix (finCongr hdim.symm) id
      have hli : LinearIndependent F G.row :=
        hli'.comp (finCongr hdim.symm) (finCongr hdim.symm).injective
      refine ⟨G, hli, fun i ↦ ?_⟩
      rw [le_matrixInputSep_iff]
      intro a hai
      have ha : a ≠ 0 := fun h ↦ hai (congr_fun h i)
      have hc0 : a ᵥ* G ≠ 0 := by
        rw [Fintype.linearIndependent_iff] at hli
        intro hzero
        have hsum : ∑ r : Fin l, a r • G.row r = 0 := by
          ext col
          simpa [Matrix.vecMul, dotProduct, mul_comm] using congr_fun hzero col
        exact ha (funext fun j ↦ hli a hsum j)
      have hc : a ᵥ* G ∈ C := by
        have hmem : a ᵥ* G ∈ G.generatedBy := Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩
        have hgen : G.generatedBy = C := by
          obtain ⟨hsubC, hmemC⟩ := (TauCeti.LinearCode.isGeneratorMatrix_iff_forall).mp hG'
          let e : Fin l ≃ Fin (Module.finrank F C) := finCongr hdim.symm
          ext x
          simp only [Matrix.mem_generatedBy_iff]
          constructor
          · rintro ⟨b, rfl⟩
            convert hmemC (b ∘ e.symm) using 1
            ext col
            simp only [G, Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq,
              Function.comp_apply]
            have hs := e.symm.sum_comp (fun r : Fin l ↦ b r * G' (e r) col)
            simpa [e] using hs.symm
          · intro hx
            obtain ⟨b, rfl⟩ := hsubC x hx
            refine ⟨b ∘ e, ?_⟩
            ext col
            simp only [G, Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq,
              Function.comp_apply]
            have hs := e.sum_comp (fun y : Fin (Module.finrank F C) ↦ b y * G' y col)
            simpa [e] using hs
        rwa [hgen] at hmem
      exact hdist (a ᵥ* G) hc hc0
  simp only [minSepLength_def, TauCeti.minLinearCodeLength_def, hiff]

/-- Lemma `lem:vangils-bounds` (1): subadditivity `n_q(s₁ | s₂) ≤ n_q(s₁) + n_q(s₂)`. -/
theorem minSepLength_append_le {m₁ m₂ : ℕ} (s₁ : Fin m₁ → ℕ) (s₂ : Fin m₂ → ℕ) :
    minSepLength F (Fin.append s₁ s₂) ≤ minSepLength F s₁ + minSepLength F s₂ := by
  obtain ⟨n₁, hn₁⟩ := exists_hasSepVectorParams (F := F) s₁
  obtain ⟨n₂, hn₂⟩ := exists_hasSepVectorParams (F := F) s₂
  have h1 : HasSepVectorParams F (minSepLength F s₁) s₁ :=
    Nat.sInf_mem (⟨n₁, hn₁⟩ : { n : ℕ | HasSepVectorParams F n s₁ }.Nonempty)
  have h2 : HasSepVectorParams F (minSepLength F s₂) s₂ :=
    Nat.sInf_mem (⟨n₂, hn₂⟩ : { n : ℕ | HasSepVectorParams F n s₂ }.Nonempty)
  rcases h1 with ⟨G₁, hli₁, hsep₁⟩
  rcases h2 with ⟨G₂, hli₂, hsep₂⟩
  let G : Matrix (Fin (m₁ + m₂)) (Fin (minSepLength F s₁ + minSepLength F s₂)) F :=
    (Matrix.fromBlocks G₁ 0 0 G₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  refine Nat.sInf_le ⟨G, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro a ha
    let a₁ : Fin m₁ → F := fun i ↦ a (Fin.castAdd m₂ i)
    let a₂ : Fin m₂ → F := fun j ↦ a (Fin.natAdd m₁ j)
    have ha₁ : a₁ = 0 := by
      rw [Fintype.linearIndependent_iff] at hli₁
      refine funext fun i ↦ hli₁ a₁ ?_ i
      ext col
      have hcol := congr_fun ha (Fin.castAdd (minSepLength F s₂) col)
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul,
        Pi.zero_apply, G, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
        Fin.sum_univ_add] at hcol
      simpa [a₁, Matrix.vecMul, dotProduct] using hcol
    have ha₂ : a₂ = 0 := by
      rw [Fintype.linearIndependent_iff] at hli₂
      refine funext fun j ↦ hli₂ a₂ ?_ j
      ext col
      have hcol := congr_fun ha (Fin.natAdd (minSepLength F s₁) col)
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul,
        Pi.zero_apply, G, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_natAdd,
        Fin.sum_univ_add] at hcol
      simpa [a₂, Matrix.vecMul, dotProduct] using hcol
    intro idx
    refine Fin.addCases ?_ ?_ idx
    · intro i
      exact congr_fun ha₁ i
    · intro j
      exact congr_fun ha₂ j
  · intro idx
    rw [le_matrixInputSep_iff]
    revert idx
    refine Fin.addCases ?_ ?_
    · intro i a hai
      let a₁ : Fin m₁ → F := fun r ↦ a (Fin.castAdd m₂ r)
      let a₂ : Fin m₂ → F := fun j ↦ a (Fin.natAdd m₁ j)
      have hnorm_split : hammingNorm (a ᵥ* G) =
          hammingNorm (a₁ ᵥ* G₁) + hammingNorm (a₂ ᵥ* G₂) := by
        have heq : a ᵥ* G = Fin.append (a₁ ᵥ* G₁) (a₂ ᵥ* G₂) := by
          ext col
          refine Fin.addCases ?_ ?_ col
          · intro c₁
            simp [G, a₁, Fin.append_left, Matrix.vecMul, dotProduct, Fin.sum_univ_add]
          · intro c₂
            simp [G, a₂, Fin.append_right, Matrix.vecMul, dotProduct, Fin.sum_univ_add]
        rw [heq, hammingNorm_append]
      have hai₁ : a₁ i ≠ 0 := hai
      have hle := (le_matrixInputSep_iff G₁ i (s₁ i)).mp (hsep₁ i) a₁ hai₁
      simp only [Fin.append_left]
      omega
    · intro j a hai
      let a₁ : Fin m₁ → F := fun i ↦ a (Fin.castAdd m₂ i)
      let a₂ : Fin m₂ → F := fun r ↦ a (Fin.natAdd m₁ r)
      have hnorm_split : hammingNorm (a ᵥ* G) =
          hammingNorm (a₁ ᵥ* G₁) + hammingNorm (a₂ ᵥ* G₂) := by
        have heq : a ᵥ* G = Fin.append (a₁ ᵥ* G₁) (a₂ ᵥ* G₂) := by
          ext col
          refine Fin.addCases ?_ ?_ col
          · intro c₁
            simp [G, a₁, Fin.append_left, Matrix.vecMul, dotProduct, Fin.sum_univ_add]
          · intro c₂
            simp [G, a₂, Fin.append_right, Matrix.vecMul, dotProduct, Fin.sum_univ_add]
        rw [heq, hammingNorm_append]
      have hai₂ : a₂ j ≠ 0 := hai
      have hle := (le_matrixInputSep_iff G₂ j (s₂ j)).mp (hsep₂ j) a₂ hai₂
      simp only [Fin.append_right]
      omega

private lemma one_add_minSepLength_init_le {m : ℕ} (s : Fin (m + 1) → ℕ) :
    1 + minSepLength F (Fin.init s) ≤ minSepLength F s := by
  obtain ⟨n₀, hn₀⟩ := exists_hasSepVectorParams (F := F) s
  have hmem : HasSepVectorParams F (minSepLength F s) s :=
    Nat.sInf_mem (⟨n₀, hn₀⟩ : { n : ℕ | HasSepVectorParams F n s }.Nonempty)
  rcases hmem with ⟨G, hli, hsep⟩
  have hlast_ne : G.row (Fin.last m) ≠ 0 := hli.ne_zero (Fin.last m)
  have hex_col : ∃ c₀ : Fin (minSepLength F s), G (Fin.last m) c₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hlast_ne (funext hall)
  rcases hex_col with ⟨c₀, hc₀⟩
  have hn_pos : 1 ≤ minSepLength F s := Fin.pos c₀
  let n' : ℕ := minSepLength F s - 1
  have hn_eq : minSepLength F s = n' + 1 := (Nat.sub_add_cancel hn_pos).symm
  let eCol : Fin (n' + 1) ≃ Fin (minSepLength F s) :=
    (Equiv.swap (Fin.last n') ⟨c₀.1, by omega⟩).trans (finCongr hn_eq.symm)
  have heCol_last : G (Fin.last m) (eCol (Fin.last n')) ≠ 0 := by
    have : eCol (Fin.last n') = c₀ := by
      ext
      simp [eCol]
    rwa [this]
  let piv : F := G (Fin.last m) (eCol (Fin.last n'))
  let G' : Matrix (Fin m) (Fin n') F :=
    Matrix.of fun i j ↦
      G i.castSucc (eCol j.castSucc) -
        (G i.castSucc (eCol (Fin.last n')) * piv⁻¹) * G (Fin.last m) (eCol j.castSucc)
  have hli' : LinearIndependent F G'.row := by
    rw [Fintype.linearIndependent_iff]
    intro a' ha'
    let lam : F := ∑ i : Fin m, a' i * (G i.castSucc (eCol (Fin.last n')) * piv⁻¹)
    let a : Fin (m + 1) → F := Fin.snoc a' (-lam)
    have ha_zero : a ᵥ* G = 0 := by
      ext col
      obtain ⟨idx, rfl⟩ := eCol.surjective col
      refine Fin.lastCases ?_ ?_ idx
      · simp only [a, Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
          Fin.snoc_last, lam]
        have hpiv_id : ∀ x : F, x * piv⁻¹ * piv = x := fun x ↦ by
          rw [mul_assoc]
          dsimp [piv]
          rw [inv_mul_cancel₀ heCol_last, mul_one]
        have hsum : ∑ i : Fin m, a' i * G i.castSucc (eCol (Fin.last n')) =
            (∑ i : Fin m, a' i * (G i.castSucc (eCol (Fin.last n')) * piv⁻¹)) * piv := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← mul_assoc, hpiv_id]
        rw [hsum]
        dsimp [piv]
        ring
      · intro j
        have hj := congr_fun ha' j
        simp only [Finset.sum_apply, Pi.smul_apply, G'.row_apply, smul_eq_mul,
          Pi.zero_apply] at hj
        simp only [G', a, Matrix.vecMul, dotProduct, Matrix.of_apply, Fin.sum_univ_castSucc,
          Fin.snoc_castSucc, Fin.snoc_last, lam] at hj ⊢
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        convert hj using 1
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [Fintype.linearIndependent_iff] at hli
    have ha_sum : ∑ r : Fin (m + 1), a r • G.row r = 0 := by
      ext col
      simpa [Matrix.vecMul, dotProduct, mul_comm] using congr_fun ha_zero col
    intro i
    have hi := hli a ha_sum i.castSucc
    simpa [a] using hi
  have hsep' : ∀ i : Fin m, ((Fin.init s i : ℕ) : ℕ∞) ≤ matrixInputSep G' i := by
    intro i
    rw [le_matrixInputSep_iff]
    intro a' hai'
    let lam : F := ∑ r : Fin m, a' r * (G r.castSucc (eCol (Fin.last n')) * piv⁻¹)
    let a : Fin (m + 1) → F := Fin.snoc a' (-lam)
    have hai : a i.castSucc ≠ 0 := by
      simpa [a] using hai'
    have hle := (le_matrixInputSep_iff G i.castSucc (s i.castSucc)).mp (hsep i.castSucc) a hai
    have hnorm_eq : hammingNorm (a ᵥ* G) = hammingNorm (a' ᵥ* G') := by
      have hlast_col : (a ᵥ* G) (eCol (Fin.last n')) = 0 := by
        simp only [a, Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
          Fin.snoc_last, lam]
        have hpiv_id : ∀ x : F, x * piv⁻¹ * piv = x := fun x ↦ by
          rw [mul_assoc]
          dsimp [piv]
          rw [inv_mul_cancel₀ heCol_last, mul_one]
        have hsum : ∑ r : Fin m, a' r * G r.castSucc (eCol (Fin.last n')) =
            (∑ r : Fin m, a' r * (G r.castSucc (eCol (Fin.last n')) * piv⁻¹)) * piv := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← mul_assoc, hpiv_id]
        rw [hsum]
        dsimp [piv]
        ring
      have hcast_col : ∀ j : Fin n', (a ᵥ* G) (eCol j.castSucc) = (a' ᵥ* G') j := by
        intro j
        simp only [G', a, Matrix.vecMul, dotProduct, Matrix.of_apply, Fin.sum_univ_castSucc,
          Fin.snoc_castSucc, Fin.snoc_last, lam]
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      have hne_last : ∀ col : Fin (minSepLength F s), (a ᵥ* G) col ≠ 0 →
          eCol.symm col ≠ Fin.last n' := by
        intro col hcol heq
        have hcol_eq : col = eCol (Fin.last n') := eCol.symm.injective (by simp [heq])
        rw [hcol_eq] at hcol
        exact hcol hlast_col
      simp only [hammingNorm]
      refine Finset.card_bij
        (fun col hcol ↦ (eCol.symm col).castPred
          (hne_last col (Finset.mem_filter.mp hcol).2)) ?_ ?_ ?_
      · intro col hcol
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcol ⊢
        rw [← hcast_col]
        have hcol_eq : eCol ((eCol.symm col).castPred (hne_last col hcol)).castSucc = col := by
          rw [Fin.castSucc_castPred, eCol.apply_symm_apply]
        rwa [hcol_eq]
      · intro col₁ hcol₁ col₂ hcol₂ heq
        have h1 := congrArg Fin.castSucc heq
        rw [Fin.castSucc_castPred, Fin.castSucc_castPred] at h1
        exact eCol.symm.injective h1
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨eCol j.castSucc, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcast_col j]
        exact hj
    rw [hnorm_eq] at hle
    exact hle
  have hmin_le : minSepLength F (Fin.init s) ≤ n' := Nat.sInf_le ⟨G', hli', hsep'⟩
  omega

/-- Lemma `lem:vangils-bounds` (2): shortening bound
`j + n_q(s_1, ..., s_{m-j}) ≤ n_q(s_1, ..., s_m)` for `j ≤ m`. -/
theorem le_minSepLength_drop_last {m : ℕ} (s : Fin m → ℕ) {j : ℕ} (hjm : j ≤ m) :
    j + minSepLength F (fun i : Fin (m - j) ↦ s ⟨i.1, by omega⟩) ≤ minSepLength F s := by
  induction j generalizing m with
  | zero =>
    have heq : (fun i : Fin (m - 0) ↦ s ⟨i.1, by omega⟩) = s := by
      ext i
      rfl
    rw [zero_add, heq]
  | succ j ih =>
    cases m with
    | zero => omega
    | succ m' =>
      have hstep := one_add_minSepLength_init_le (F := F) s
      have hrec := ih (Fin.init s) (by omega)
      have hsub : m' + 1 - (j + 1) = m' - j := Nat.succ_sub_succ_eq_sub m' j
      have hmin_eq : minSepLength F (fun i : Fin (m' - j) ↦ Fin.init s ⟨i.1, by omega⟩) =
          minSepLength F (fun i : Fin (m' + 1 - (j + 1)) ↦ s ⟨i.1, by omega⟩) := by
        congr 1
        · exact hsub.symm
        · refine (Fin.heq_fun_iff hsub.symm).mpr fun i ↦ ?_
          simp [Fin.init]
      rw [hmin_eq] at hrec
      omega

end VanGils

section AdaptedBasis

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]

private lemma exists_adapted_basis {k l : ℕ} (hk : Module.finrank F V = k)
    {f : V →ₗ[F] (Fin l → F)} (hf : Function.Surjective f) :
    ∃ B : Module.Basis (Fin k) F V,
      LinearMap.ker f = Submodule.span F (B '' { i : Fin k | l ≤ i.1 }) := by
  classical
  by_cases hk0 : k = 0
  · subst hk0
    have hsubV : Subsingleton V := Module.finrank_zero_iff.mp hk
    have hsubL : Subsingleton (Fin l → F) := hf.subsingleton
    have hl0 : l = 0 := by
      by_contra hne
      have : Nonempty (Fin l) := ⟨⟨0, Nat.pos_of_ne_zero hne⟩⟩
      have : Nontrivial (Fin l → F) := Function.nontrivial
      exact false_of_nontrivial_of_subsingleton (Fin l → F)
    subst hl0
    exact ⟨Module.Basis.empty _, Subsingleton.elim _ _⟩
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hf
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Module.finrank_pi, Fintype.card_fin, hk] at hrk
  have hlk : l ≤ k := by omega
  have hdim_ker : Module.finrank F (LinearMap.ker f) = k - l := by omega
  let Bker : Module.Basis (Fin (k - l)) F (LinearMap.ker f) :=
    (Module.finBasis F (LinearMap.ker f)).reindex (finCongr hdim_ker)
  let u : Fin l → V := fun i ↦ (hf (Pi.single i 1)).choose
  have hu : ∀ i : Fin l, f (u i) = Pi.single i 1 := fun i ↦ (hf (Pi.single i 1)).choose_spec
  let b : Fin k → V := fun i ↦
    if hi : i.1 < l then u ⟨i.1, hi⟩ else (Bker ⟨i.1 - l, by have := i.2; omega⟩ : V)
  have hli : LinearIndependent F b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hlow : ∀ i : Fin k, (hi : i.1 < l) → c i = 0 := by
      intro i hi
      have hfc := congrArg f hc
      rw [map_sum, map_zero] at hfc
      have hcol := congr_fun hfc ⟨i.1, hi⟩
      rw [Finset.sum_apply] at hcol
      have hterm : ∀ j : Fin k, (f (c j • b j)) ⟨i.1, hi⟩ = if j = i then c i else 0 := by
        intro j
        have hj_lt := j.2
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hj : j.1 < l
        · have hbj : b j = u ⟨j.1, hj⟩ := by simp only [b, hj, ↓reduceDIte]
          rw [hbj, hu ⟨j.1, hj⟩, Pi.single_apply]
          by_cases hji : j = i
          · subst hji
            simp
          · have hne : (⟨i.1, hi⟩ : Fin l) ≠ ⟨j.1, hj⟩ := fun h ↦
              hji (Fin.ext (congrArg Fin.val h).symm)
            simp [hne, hji]
        · have hbj : b j = (Bker ⟨j.1 - l, by omega⟩ : V) := by simp only [b, hj, ↓reduceDIte]
          have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
          have hmem : (Bker ⟨j.1 - l, by omega⟩ : V) ∈ LinearMap.ker f :=
            (Bker ⟨j.1 - l, by omega⟩).2
          rw [LinearMap.mem_ker] at hmem
          simp [hbj, hji, hmem]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcol
      exact hcol
    have hhigh : ∀ j : Fin (k - l), c ⟨l + j.1, by have := j.2; omega⟩ = 0 := by
      have hker_sum : ∑ j : Fin (k - l), c ⟨l + j.1, by have := j.2; omega⟩ • (Bker j : V) = 0 := by
        have hsplit : ∑ i : Fin k, c i • b i =
            ∑ j : Fin (k - l), c ⟨l + j.1, by have := j.2; omega⟩ • (Bker j : V) := by
          have heq : (Finset.univ : Finset (Fin k)) =
              (Finset.univ.filter (fun i : Fin k ↦ i.1 < l)) ∪
              (Finset.univ.image (fun j : Fin (k - l) ↦
                (⟨l + j.1, by have := j.2; omega⟩ : Fin k))) := by
            ext i
            have hi_lt := i.2
            simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
              Finset.mem_image]
            refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
            by_cases hi : i.1 < l
            · exact Or.inl hi
            · exact Or.inr ⟨⟨i.1 - l, by omega⟩, Fin.ext (by dsimp; omega)⟩
          rw [heq, Finset.sum_union]
          · have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < l), c i • b i = 0 := by
              refine Finset.sum_eq_zero fun i hi ↦ ?_
              have hlt : i.1 < l := (Finset.mem_filter.mp hi).2
              rw [hlow i hlt, zero_smul]
            rw [hzero, zero_add, Finset.sum_image]
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hnot : ¬ (l + j.1 < l) := by omega
              simp [b, hnot]
            · intro j₁ _ j₂ _ h
              exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
          · rw [Finset.disjoint_left]
            intro i hi₁ hi₂
            have hlt : i.1 < l := (Finset.mem_filter.mp hi₁).2
            rcases Finset.mem_image.mp hi₂ with ⟨j, _, rfl⟩
            dsimp at hlt
            omega
        rw [← hsplit, hc]
      have hsub : (∑ j : Fin (k - l), c ⟨l + j.1, by have := j.2; omega⟩ • Bker j :
          LinearMap.ker f) = 0 := by
        ext
        simpa using hker_sum
      have hli_ker := Bker.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli_ker
      exact hli_ker _ hsub
    intro i
    have hi_lt := i.2
    by_cases hi : i.1 < l
    · exact hlow i hi
    · have heq : i = ⟨l + (i.1 - l), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]
      exact hhigh ⟨i.1 - l, by omega⟩
  have hne_k : Nonempty (Fin k) := ⟨⟨0, hkpos⟩⟩
  let B : Module.Basis (Fin k) F V :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hk])
  refine ⟨B, ?_⟩
  apply le_antisymm
  · intro v hv
    obtain ⟨w, rfl⟩ : ∃ w : LinearMap.ker f, (w : V) = v := ⟨⟨v, hv⟩, rfl⟩
    have hrep : w = ∑ j : Fin (k - l), Bker.equivFun w j • Bker j := by
      simp [Module.Basis.equivFun_apply]
    have hval : (w : V) = ∑ j : Fin (k - l),
        Bker.equivFun w j • B ⟨l + j.1, by have := j.2; omega⟩ := by
      conv_lhs => rw [hrep]
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hnot : ¬ (l + j.1 < l) := by omega
      have hBj : B ⟨l + j.1, by have := j.2; omega⟩ = (Bker j : V) := by
        have h1 : B ⟨l + j.1, by have := j.2; omega⟩ = b ⟨l + j.1, by have := j.2; omega⟩ := by
          simp [B]
        rw [h1]
        simp only [b, hnot, ↓reduceDIte]
        congr 2
        ext
        dsimp
        omega
      rw [hBj, Submodule.coe_smul]
    rw [hval]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨⟨l + j.1, by have := j.2; omega⟩, ?_, rfl⟩
    dsimp
    omega
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hnot : ¬ (i.1 < l) := not_lt.mpr hi
    have hBi : B i = b i := by simp [B]
    rw [SetLike.mem_coe, hBi]
    simp only [b, hnot, ↓reduceDIte]
    exact (Bker ⟨i.1 - l, by have := i.2; omega⟩).2

end AdaptedBasis

section FreeExactAndRankOne

variable {F : Type*} [Field F] [DecidableEq F]
variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]

/-- Theorem `thm:free-exact` (existence equivalence): for a surjective linear map
`f : V →ₗ[F] (Fin l → F)` on a `k`-dimensional space `V` and `1 ≤ d`, a linear encoding of
redundancy `r` achieves separation `≥ d` if and only if an `[r + l, l, ≥ d]_q` linear code
exists. -/
theorem exists_linearEncoding_sep_iff_hasLinearCodeParams {k l : ℕ}
    (hk : Module.finrank F V = k) {f : V →ₗ[F] (Fin l → F)} (hf : Function.Surjective f)
    {d : ℕ} (hd : 1 ≤ d) (r : ℕ) :
    (∃ Enc : V →ₗ[F] (Fin (k + r) → F), IsEncoding Enc ∧ (d : ℕ∞) ≤ funcSepDist Enc f) ↔
      TauCeti.HasLinearCodeParams F (r + l) l d := by
  have hlk : l ≤ k := by
    by_cases hk0 : k = 0
    · subst hk0
      have hsubV : Subsingleton V := Module.finrank_zero_iff.mp hk
      have hsubL : Subsingleton (Fin l → F) := hf.subsingleton
      by_contra hne
      have : Nonempty (Fin l) := ⟨⟨0, by omega⟩⟩
      have : Nontrivial (Fin l → F) := Function.nontrivial
      exact false_of_nontrivial_of_subsingleton (Fin l → F)
    · have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hf
      have hrk := LinearMap.finrank_range_add_finrank_ker f
      rw [hrange, finrank_top, Module.finrank_pi, Fintype.card_fin, hk] at hrk
      omega
  have hk_eq : l + (k - l) = k := Nat.add_sub_of_le hlk
  have hkr_eq : (r + l) + (k - l) = k + r := by omega
  obtain ⟨B, hB⟩ := exists_adapted_basis hk hf
  constructor
  · rintro ⟨Enc, hEnc, hsep⟩
    let G : Matrix (Fin k) (Fin (k + r)) F := genMatrix B Enc
    have hli : LinearIndependent F G.row := linearIndependent_row_genMatrix B hEnc
    rw [funcSepDist_eq_iInf_matrixInputSep hEnc f B hB, le_iInf₂_iff] at hsep
    let s : Fin (l + (k - l)) → ℕ :=
      Fin.append (fun _ : Fin l ↦ d) (fun _ : Fin (k - l) ↦ 1)
    let eRows : Fin (l + (k - l)) ≃ Fin k := finCongr hk_eq
    let G₀ : Matrix (Fin (l + (k - l))) (Fin (k + r)) F := G.submatrix eRows id
    have hli₀ : LinearIndependent F G₀.row := hli.comp eRows eRows.injective
    have hhas : HasSepVectorParams F (k + r) s := by
      refine ⟨G₀, hli₀, fun idx ↦ ?_⟩
      rw [le_matrixInputSep_iff]
      revert idx
      refine Fin.addCases ?_ ?_
      · intro i a hai
        have hai_e : (a ∘ eRows.symm) (eRows (Fin.castAdd (k - l) i)) ≠ 0 := by
          simpa [Equiv.symm_apply_apply] using hai
        have hle := (le_matrixInputSep_iff G (eRows (Fin.castAdd (k - l) i)) d).mp
          (hsep _ (by simp [eRows])) (a ∘ eRows.symm) hai_e
        have hvec : (a ∘ eRows.symm) ᵥ* G = a ᵥ* G₀ := by
          ext col
          simp only [G₀, Matrix.vecMul, dotProduct, Function.comp_apply, Matrix.submatrix_apply,
            id_eq]
          exact (eRows.sum_comp (fun y ↦ (a ∘ eRows.symm) y * G y col)).symm
        rw [hvec] at hle
        simpa [s, Fin.append_left] using hle
      · intro j a hai
        have ha_ne : a ≠ 0 := fun h ↦ hai (congr_fun h (Fin.natAdd l j))
        have hprod_ne : a ᵥ* G₀ ≠ 0 := by
          rw [Fintype.linearIndependent_iff] at hli₀
          intro hzero
          have hsum : ∑ x : Fin (l + (k - l)), a x • G₀.row x = 0 := by
            ext col
            simpa [Matrix.vecMul, dotProduct, mul_comm] using congr_fun hzero col
          exact ha_ne (funext fun x ↦ hli₀ a hsum x)
        have hpos : 1 ≤ hammingNorm (a ᵥ* G₀) := hammingNorm_pos_iff.mpr hprod_ne
        simpa [s, Fin.append_right] using hpos
    have hmin_le : minSepLength F s ≤ k + r := Nat.sInf_le hhas
    have hdrop := le_minSepLength_drop_last (F := F) s (j := k - l) (by omega)
    have heq_l : l + (k - l) - (k - l) = l := by omega
    have hinit_eq : (fun i : Fin (l + (k - l) - (k - l)) ↦ s ⟨i.1, by omega⟩) =
        (fun _ : Fin (l + (k - l) - (k - l)) ↦ d) := by
      ext i
      have hi : i.1 < l := by omega
      have hidx : (⟨i.1, by omega⟩ : Fin (l + (k - l))) = Fin.castAdd (k - l) ⟨i.1, hi⟩ :=
        Fin.ext rfl
      rw [hidx]
      simp only [s, Fin.append_left]
    rw [hinit_eq, minSepLength_const_eq_minLinearCodeLength _ d hd] at hdrop
    have hlen : TauCeti.minLinearCodeLength F l d ≤ r + l := by
      rw [heq_l] at hdrop
      omega
    have hmem : TauCeti.HasLinearCodeParams F (TauCeti.minLinearCodeLength F l d) l d :=
      TauCeti.exists_of_minLinearCodeLength_eq rfl
    exact hmem.mono_length hlen
  · intro hparams
    rcases TauCeti.hasLinearCodeParams_iff.mp hparams with ⟨C, hdim, hdist⟩
    obtain ⟨G₁', hG₁', hli₁'⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
    let G₁ : Matrix (Fin l) (Fin (r + l)) F := G₁'.submatrix (finCongr hdim.symm) id
    have hli₁ : LinearIndependent F G₁.row :=
      hli₁'.comp (finCongr hdim.symm) (finCongr hdim.symm).injective
    let eRows : Fin k ≃ Fin (l + (k - l)) := finCongr hk_eq.symm
    let eCols : Fin (k + r) ≃ Fin ((r + l) + (k - l)) := finCongr hkr_eq.symm
    let Bmat : Matrix (Fin l ⊕ Fin (k - l)) (Fin (r + l) ⊕ Fin (k - l)) F :=
      Matrix.fromBlocks G₁ 0 0 (1 : Matrix (Fin (k - l)) (Fin (k - l)) F)
    let G : Matrix (Fin k) (Fin (k + r)) F :=
      Bmat.submatrix (eRows.trans finSumFinEquiv.symm) (eCols.trans finSumFinEquiv.symm)
    let Enc : V →ₗ[F] (Fin (k + r) → F) :=
      { toFun := fun v ↦ B.equivFun v ᵥ* G
        map_add' := fun u v ↦ by
          rw [map_add, Matrix.add_vecMul]
        map_smul' := fun c v ↦ by
          rw [map_smul, RingHom.id_apply, Matrix.smul_vecMul] }
    have hG_enc : genMatrix B Enc = G := by
      ext i j
      simp [Enc, genMatrix_apply, Matrix.vecMul, dotProduct, Module.Basis.equivFun_apply,
        Finsupp.single_apply]
    have hliG : LinearIndependent F G.row := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      let a' : Fin (l + (k - l)) → F := a ∘ eRows.symm
      have ha'₁ : ∀ i : Fin l, a' (Fin.castAdd (k - l) i) = 0 := by
        rw [Fintype.linearIndependent_iff] at hli₁
        refine fun i ↦ hli₁ (fun x ↦ a' (Fin.castAdd (k - l) x)) ?_ i
        ext col
        have hcol := congr_fun ha (eCols.symm (finSumFinEquiv (Sum.inl col)))
        simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul,
          Pi.zero_apply, G, Matrix.submatrix_apply, Equiv.trans_apply,
          Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hcol
        have hsum := eRows.symm.sum_comp
          (fun y ↦ a y * Bmat (finSumFinEquiv.symm (eRows y)) (Sum.inl col))
        rw [← hsum] at hcol
        simp only [Equiv.apply_symm_apply] at hcol
        rw [Fin.sum_univ_add] at hcol
        simpa [a', Bmat, Matrix.vecMul, dotProduct] using hcol
      have ha'₂ : ∀ j : Fin (k - l), a' (Fin.natAdd l j) = 0 := by
        intro j
        have hcol := congr_fun ha (eCols.symm (finSumFinEquiv (Sum.inr j)))
        simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul,
          Pi.zero_apply, G, Matrix.submatrix_apply, Equiv.trans_apply,
          Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hcol
        have hsum := eRows.symm.sum_comp
          (fun y ↦ a y * Bmat (finSumFinEquiv.symm (eRows y)) (Sum.inr j))
        rw [← hsum] at hcol
        simp only [Equiv.apply_symm_apply] at hcol
        rw [Fin.sum_univ_add] at hcol
        simpa [a', Bmat, Matrix.one_apply] using hcol
      intro idx
      have hidx : a' (eRows idx) = 0 := Fin.addCases ha'₁ ha'₂ (eRows idx)
      simpa [a'] using hidx
    have hEnc : IsEncoding Enc := by
      rw [isEncoding_iff, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      rw [Fintype.linearIndependent_iff] at hliG
      have hsum : ∑ i : Fin k, B.equivFun v i • G.row i = 0 := by
        ext col
        simpa [Enc, Matrix.vecMul, dotProduct, mul_comm] using congr_fun hv col
      have hcoord : B.equivFun v = 0 := funext fun i ↦ hliG (B.equivFun v) hsum i
      exact B.equivFun.injective (hcoord.trans (map_zero B.equivFun).symm)
    refine ⟨Enc, hEnc, ?_⟩
    rw [funcSepDist_eq_iInf_matrixInputSep hEnc f B hB, hG_enc, le_iInf₂_iff]
    intro i hi
    rw [le_matrixInputSep_iff]
    intro a hai
    let a₁ : Fin l → F := fun r ↦ a ⟨r.1, by omega⟩
    have ha₁ : a₁ ≠ 0 := fun h ↦ hai (congr_fun h ⟨i.1, hi⟩)
    have hc₁_ne : a₁ ᵥ* G₁ ≠ 0 := by
      rw [Fintype.linearIndependent_iff] at hli₁
      intro hzero
      have hsum : ∑ r : Fin l, a₁ r • G₁.row r = 0 := by
        ext col
        simpa [Matrix.vecMul, dotProduct, mul_comm] using congr_fun hzero col
      exact ha₁ (funext fun r ↦ hli₁ a₁ hsum r)
    have hc₁_mem : a₁ ᵥ* G₁ ∈ C := by
      have hmem : a₁ ᵥ* G₁ ∈ G₁.generatedBy := Matrix.mem_generatedBy_iff.mpr ⟨a₁, rfl⟩
      have hgen : G₁.generatedBy = C := by
        obtain ⟨hsubC, hmemC⟩ := (TauCeti.LinearCode.isGeneratorMatrix_iff_forall).mp hG₁'
        let e : Fin l ≃ Fin (Module.finrank F C) := finCongr hdim.symm
        ext x
        simp only [Matrix.mem_generatedBy_iff]
        constructor
        · rintro ⟨b, rfl⟩
          convert hmemC (b ∘ e.symm) using 1
          ext col
          simp only [G₁, Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq,
            Function.comp_apply]
          have hs := e.symm.sum_comp (fun r : Fin l ↦ b r * G₁' (e r) col)
          simpa [e] using hs.symm
        · intro hx
          obtain ⟨b, rfl⟩ := hsubC x hx
          refine ⟨b ∘ e, ?_⟩
          ext col
          simp only [G₁, Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq,
            Function.comp_apply]
          have hs := e.sum_comp (fun y : Fin (Module.finrank F C) ↦ b y * G₁' y col)
          simpa [e] using hs
      rwa [hgen] at hmem
    have hd_le : d ≤ hammingNorm (a₁ ᵥ* G₁) := hdist (a₁ ᵥ* G₁) hc₁_mem hc₁_ne
    have hsub : (Finset.univ.filter (fun col : Fin (r + l) ↦ (a₁ ᵥ* G₁) col ≠ 0)).image
        (fun col : Fin (r + l) ↦ eCols.symm (finSumFinEquiv (Sum.inl col))) ⊆
        Finset.univ.filter (fun col : Fin (k + r) ↦ (a ᵥ* G) col ≠ 0) := by
      intro col hcol
      rcases Finset.mem_image.mp hcol with ⟨c₁, hc₁, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ ⊢
      change ∑ y : Fin k, a y * Bmat (finSumFinEquiv.symm (eRows y))
        (finSumFinEquiv.symm (eCols (eCols.symm (finSumFinEquiv (Sum.inl c₁))))) ≠ 0
      rw [eCols.apply_symm_apply, finSumFinEquiv.symm_apply_apply]
      have hsum := eRows.symm.sum_comp
        (fun y ↦ a y * Bmat (finSumFinEquiv.symm (eRows y)) (Sum.inl c₁))
      rw [← hsum]
      simp only [Equiv.apply_symm_apply]
      rw [Fin.sum_univ_add]
      have hcast_eq : ∀ x : Fin l, eRows.symm (Fin.castAdd (k - l) x) = ⟨x.1, by omega⟩ :=
        fun _ ↦ Fin.ext rfl
      simpa [a₁, Bmat, Matrix.vecMul, dotProduct, hcast_eq] using hc₁
    calc
      d ≤ hammingNorm (a₁ ᵥ* G₁) := hd_le
      _ = ((Finset.univ.filter (fun col : Fin (r + l) ↦ (a₁ ᵥ* G₁) col ≠ 0)).image
            (fun col : Fin (r + l) ↦ eCols.symm (finSumFinEquiv (Sum.inl col)))).card := by
            rw [Finset.card_image_of_injective]
            · simp [hammingNorm]
            · intro c₁ c₂ h
              exact Sum.inl.inj (finSumFinEquiv.injective (eCols.symm.injective h))
      _ ≤ (Finset.univ.filter (fun col : Fin (k + r) ↦ (a ᵥ* G) col ≠ 0)).card :=
            Finset.card_le_card hsub
      _ = hammingNorm (a ᵥ* G) := by simp [hammingNorm]

/-- Theorem `thm:free-exact`: `r_f^{free,lin}(d) = N_q^{lin}(l, d) - l` for any surjective
linear function `f : V →ₗ[F] (Fin l → F)` and `1 ≤ d`. -/
theorem optFreeLinRedundancy_eq {k l : ℕ} (hk : Module.finrank F V = k)
    {f : V →ₗ[F] (Fin l → F)} (hf : Function.Surjective f) {d : ℕ} (hd : 1 ≤ d) :
    optFreeLinRedundancy (k := k) f d = TauCeti.minLinearCodeLength F l d - l := by
  simp only [optFreeLinRedundancy_def,
    exists_linearEncoding_sep_iff_hasLinearCodeParams hk hf hd]
  have hmem : TauCeti.HasLinearCodeParams F (TauCeti.minLinearCodeLength F l d) l d :=
    TauCeti.exists_of_minLinearCodeLength_eq rfl
  have hl_le : l ≤ TauCeti.minLinearCodeLength F l d := by
    rcases TauCeti.hasLinearCodeParams_iff.mp hmem with ⟨C, hdim, _⟩
    calc
      l = Module.finrank F C := hdim.symm
      _ ≤ Module.finrank F (Fin (TauCeti.minLinearCodeLength F l d) → F) := Submodule.finrank_le C
      _ = TauCeti.minLinearCodeLength F l d := by rw [Module.finrank_pi, Fintype.card_fin]
  have hadd : TauCeti.minLinearCodeLength F l d - l + l = TauCeti.minLinearCodeLength F l d :=
    Nat.sub_add_cancel hl_le
  have hmem' : TauCeti.HasLinearCodeParams F (TauCeti.minLinearCodeLength F l d - l + l) l d := by
    rwa [hadd]
  apply le_antisymm
  · exact Nat.sInf_le hmem'
  · refine le_csInf ⟨TauCeti.minLinearCodeLength F l d - l, hmem'⟩ ?_
    rintro r hr
    have hle : TauCeti.minLinearCodeLength F l d ≤ r + l :=
      TauCeti.minLinearCodeLength_le_of_exists hr
    omega

/-- Corollary `cor:systematic-lower`: `r_{f,E}^{sys,lin}(d) ≥ N_q^{lin}(l, d) - l`. -/
theorem minLinearCodeLength_sub_le_optSysLinRedundancy {k l : ℕ} (hk : Module.finrank F V = k)
    (E : Module.Basis (Fin k) F V) {f : V →ₗ[F] (Fin l → F)} (hf : Function.Surjective f)
    {d : ℕ} (hd : 1 ≤ d) :
    TauCeti.minLinearCodeLength F l d - l ≤ optSysLinRedundancy E f d := by
  rw [← optFreeLinRedundancy_eq hk hf hd]
  exact optFreeLinRedundancy_le_optSysLinRedundancy E f d

/-- Corollary `cor:rank-one-coordinate`: for a surjective linear function
`f : V →ₗ[F] (Fin 1 → F)` and `1 ≤ d`, `r_{f,E}^{sys,lin}(d) = d - 1`. -/
theorem optSysLinRedundancy_rank_one {k : ℕ} (hk : Module.finrank F V = k)
    (E : Module.Basis (Fin k) F V) {f : V →ₗ[F] (Fin 1 → F)} (hf : Function.Surjective f)
    {d : ℕ} (hd : 1 ≤ d) :
    optSysLinRedundancy E f d = d - 1 := by
  apply le_antisymm
  · let Enc : V →ₗ[F] (Fin (k + (d - 1)) → F) :=
      { toFun := fun v ↦ Fin.append (E.equivFun v) (fun _ : Fin (d - 1) ↦ f v 0)
        map_add' := fun u v ↦ by
          ext idx
          refine Fin.addCases ?_ ?_ idx
          · intro i; simp [Fin.append_left]
          · intro j; simp [Fin.append_right]
        map_smul' := fun c v ↦ by
          ext idx
          refine Fin.addCases ?_ ?_ idx
          · intro i; simp [Fin.append_left]
          · intro j; simp [Fin.append_right] }
    have hSys : IsSystematic E Enc := ⟨fun v _ ↦ f v 0, fun _ ↦ rfl⟩
    refine optSysLinRedundancy_le_of_exists hSys.isEncoding hSys ?_
    rw [le_funcSepDist_iff]
    intro u v huv
    have h0 : f u 0 ≠ f v 0 := fun h ↦ huv (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h)
    have huv_ne : u ≠ v := fun h ↦ huv (congrArg f h)
    have hdist1 : 1 ≤ hammingDist (E.equivFun u) (E.equivFun v) :=
      hammingDist_pos.mpr (fun h ↦ huv_ne (E.equivFun.injective h))
    have hdist2 : hammingDist (fun _ : Fin (d - 1) ↦ f u 0) (fun _ : Fin (d - 1) ↦ f v 0) =
        d - 1 := by
      simp [hammingDist, h0]
    change d ≤ hammingDist (Fin.append (E.equivFun u) (fun _ : Fin (d - 1) ↦ f u 0))
      (Fin.append (E.equivFun v) (fun _ : Fin (d - 1) ↦ f v 0))
    rw [hammingDist_append, hdist2]
    omega
  · have hlow := minLinearCodeLength_sub_le_optSysLinRedundancy hk E hf hd
    have hN : d ≤ TauCeti.minLinearCodeLength F 1 d := by
      have hmem : TauCeti.HasLinearCodeParams F (TauCeti.minLinearCodeLength F 1 d) 1 d :=
        TauCeti.exists_of_minLinearCodeLength_eq rfl
      rcases TauCeti.hasLinearCodeParams_iff.mp hmem with ⟨C, hdim, hdist⟩
      have hne : C ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hdim
        omega
      obtain ⟨c, hcC, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      calc
        d ≤ hammingNorm c := hdist c hcC hc0
        _ ≤ TauCeti.minLinearCodeLength F 1 d := by
            simpa using hammingNorm_le_card_fintype (x := c)
    omega

/-- Corollary `cor:rank-one-fcc-optimal`: for a surjective linear function
`f : V →ₗ[F] (Fin 1 → F)` and `t : ℕ`, `r_f(k, t) = 2t`, attained by a systematic linear
encoding. -/
theorem optFCCRedundancy_rank_one {k : ℕ} (hk : Module.finrank F V = k)
    (E : Module.Basis (Fin k) F V) {f : V →ₗ[F] (Fin 1 → F)} (hf : Function.Surjective f)
    (t : ℕ) :
    optFCCRedundancy E f t = 2 * t ∧
      ∃ Enc : V →ₗ[F] (Fin (k + 2 * t) → F), IsFunctionCorrectingCode E f t Enc := by
  have hup : optFCCRedundancy E f t ≤ 2 * t := by
    calc
      optFCCRedundancy E f t ≤ optSysLinRedundancy E f (2 * t + 1) :=
        optFCCRedundancy_le_optSysLinRedundancy E f t
      _ = (2 * t + 1) - 1 := optSysLinRedundancy_rank_one hk E hf (by omega)
      _ = 2 * t := by omega
  have hlow : 2 * t ≤ optFCCRedundancy E f t := by
    obtain ⟨r₀, Enc₀, hEnc₀, hSys₀, hsep₀⟩ := exists_sysLinearEncoding_sep E f (2 * t + 1)
    have hne : { r : ℕ | ∃ Enc : V → (Fin (k + r) → F),
        IsFunctionCorrectingCode E f t Enc }.Nonempty :=
      ⟨r₀, Enc₀, (isFunctionCorrectingCode_iff E f t Enc₀).mpr ⟨hSys₀, hsep₀⟩⟩
    refine le_csInf hne ?_
    rintro r ⟨Enc, hSys, hsep⟩
    rcases hSys with ⟨p, hp⟩
    obtain ⟨v₁, hv₁⟩ := hf (fun _ ↦ 1)
    have hf_ne : f v₁ ≠ f 0 := by
      rw [hv₁, map_zero]
      intro h
      exact one_ne_zero (congr_fun h 0)
    have hex : ∃ i₀ : Fin k, f (E i₀) ≠ f 0 := by
      by_contra hall
      push Not at hall
      apply hf_ne
      have hv_sum : v₁ = ∑ i : Fin k, E.equivFun v₁ i • E i := by
        simp [Module.Basis.equivFun_apply]
      rw [hv_sum, map_sum, map_zero]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [map_smul, hall i, map_zero, smul_zero]
    rcases hex with ⟨i₀, hi₀⟩
    have hdist_ge : 2 * t + 1 ≤ hammingDist (Enc (E i₀)) (Enc 0) := hsep (E i₀) 0 hi₀
    rw [hp (E i₀), hp 0, hammingDist_append] at hdist_ge
    have h1 : hammingDist (E.equivFun (E i₀)) (E.equivFun 0) = 1 := by
      rw [map_zero, hammingDist_zero_right]
      have heq_single : E.equivFun (E i₀) = Pi.single i₀ (1 : F) := by
        ext j
        simp [Pi.single_apply, eq_comm]
      rw [heq_single]
      have hsupp : Finset.univ.filter
          (fun x : Fin k ↦ (Pi.single i₀ (1 : F) : Fin k → F) x ≠ 0) = {i₀} := by
        ext x
        simp [Pi.single_apply, eq_comm]
      rw [hammingNorm, hsupp, Finset.card_singleton]
    have h2 : hammingDist (p (E i₀)) (p 0) ≤ r := by
      simpa using hammingDist_le_card_fintype (x := p (E i₀)) (y := p 0)
    omega
  refine ⟨le_antisymm hup hlow, ?_⟩
  let Enc : V →ₗ[F] (Fin (k + 2 * t) → F) :=
    { toFun := fun v ↦ Fin.append (E.equivFun v) (fun _ : Fin (2 * t) ↦ f v 0)
      map_add' := fun u v ↦ by
        ext idx
        refine Fin.addCases ?_ ?_ idx
        · intro i; simp [Fin.append_left]
        · intro j; simp [Fin.append_right]
      map_smul' := fun c v ↦ by
        ext idx
        refine Fin.addCases ?_ ?_ idx
        · intro i; simp [Fin.append_left]
        · intro j; simp [Fin.append_right] }
  have hSys : IsSystematic E Enc := ⟨fun v _ ↦ f v 0, fun _ ↦ rfl⟩
  refine ⟨Enc, (isFunctionCorrectingCode_iff E f t Enc).mpr ⟨hSys, ?_⟩⟩
  rw [le_funcSepDist_iff]
  intro u v huv
  have h0 : f u 0 ≠ f v 0 := fun h ↦ huv (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h)
  have huv_ne : u ≠ v := fun h ↦ huv (congrArg f h)
  have hdist1 : 1 ≤ hammingDist (E.equivFun u) (E.equivFun v) :=
    hammingDist_pos.mpr (fun h ↦ huv_ne (E.equivFun.injective h))
  have hdist2 : hammingDist (fun _ : Fin (2 * t) ↦ f u 0) (fun _ : Fin (2 * t) ↦ f v 0) =
      2 * t := by
    simp [hammingDist, h0]
  change 2 * t + 1 ≤ hammingDist (Fin.append (E.equivFun u) (fun _ : Fin (2 * t) ↦ f u 0))
    (Fin.append (E.equivFun v) (fun _ : Fin (2 * t) ↦ f v 0))
  rw [hammingDist_append, hdist2]
  omega

end FreeExactAndRankOne

end

end Papers.arxiv_2608_29389
