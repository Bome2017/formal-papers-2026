module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Jankovec and Wolfgang Poiger,
   "Pointed Modal Abelian Logic, Algebraically", arXiv:2606.31882
   (EPTCS 447, 2026, pp. 518-531, doi:10.4204/EPTCS.447.29), https://arxiv.org/abs/2606.31882.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31882.Defs

/-!
# Pointed Abelian $\ell$-Groups and Maximal $\ell$-Ideal Theory (`arXiv:2606.31882`)

Section 2 theory of pointed Abelian $\ell$-groups for Filip Jankovec and Wolfgang Poiger,
*"Pointed Modal Abelian Logic, Algebraically"* (`arXiv:2606.31882`, EPTCS 447, 2026, pp. 518–531):
strong unit equivalences for negative and general units, fundamental Abelian $\ell$-group
identities, generated $\ell$-ideal closures and joins, infinitesimal characterization of the
radical, and the correspondence between maximal $\ell$-ideals and pointed homomorphisms into
$\mathbb{R}_{-1}$.

## Main declarations

- `isPointedStrongUnit_iff_isNegStrongUnit_of_nonpos`,
  `isPointedStrongUnit_iff_isStrongOrderUnit_neg`,
  `IsPointedStrongUnit.isStrongOrderUnit_abs`, `isPointedStrongUnit_neg_one_real`:
  equivalences between pointed strong units, negative strong units `(SU-)`, standard strong order
  units on `-p` and `|p|`, and the real unit `-1 : ℝ`.
- `eq_inf_zero_add_sup_zero`, `sup_sub_zero_inf_sup_sub_zero`, `sup_add_right_eq_sup`,
  `sub_inf_eq_sub_sup_zero`, `abs_add_le_abs_add_abs`: fundamental identities in Abelian
  $\ell$-groups.
- `latticeIdealClosure_eq_sInf`, `latticeIdealClosure_coe`,
  `mem_latticeIdealClosure_union_iff`, `mem_latticeIdealClosure_coe_union_iff`,
  `sup_eq_latticeIdealClosure_union`, `isLatticeIdeal_sup`, `latticeIdealClosure_union`,
  `mem_latticeIdealClosure_insert_principal_iff`, `exists_abs_le_add_nsmul_of_notMem`:
  $\ell$-ideal closure characterization, joins of $\ell$-ideals, and maximal $\ell$-ideal join
  bounds.
- `isInfinitesimal_iff_neg`, `isInfinitesimal_iff_two_pow_neg`,
  `mem_radical_iff_isInfinitesimal`: negative infinitesimal criteria and characterization of
  the radical `radical A` via infinitesimals.
- `PointedLatticeAddMonoidHom.isMaximalLatticeIdeal_ker`,
  `isMaximalLatticeIdeal_iff_exists_pointedHom_real`,
  `PointedLatticeAddMonoidHom.nonempty_real`: correspondence between maximal $\ell$-ideals and
  kernels of pointed homomorphisms into `(ℝ, -1)`, and nonemptiness when `p ≠ 0`.

## Source correspondence (`main.tex`)

- `\label{def:StrongUnit}`, `\label{e:StrongUnitGeneral}`, `\label{e:StrongUnitNegative}`:
  `isPointedStrongUnit_iff_isNegStrongUnit_of_nonpos`,
  `isPointedStrongUnit_iff_isStrongOrderUnit_neg`,
  `IsPointedStrongUnit.isStrongOrderUnit_abs`, `isPointedStrongUnit_neg_one_real`
- `\label{l:identities}`: `eq_inf_zero_add_sup_zero`, `sup_sub_zero_inf_sup_sub_zero`,
  `sup_add_right_eq_sup`, `sub_inf_eq_sub_sup_zero`, `abs_add_le_abs_add_abs`
- `\label{e:generated ideal}`: `latticeIdealClosure_eq_sInf`,
  `latticeIdealClosure_coe`, `mem_latticeIdealClosure_union_iff`,
  `mem_latticeIdealClosure_coe_union_iff`,
  `sup_eq_latticeIdealClosure_union`, `isLatticeIdeal_sup`,
  `latticeIdealClosure_union`, `mem_latticeIdealClosure_insert_principal_iff`
- `\label{e:ideal-join}`: `exists_abs_le_add_nsmul_of_notMem`
- `\label{e:infinitesimalGen}`, `\label{e:infinitesimalNegative}`:
  `isInfinitesimal_iff_neg`, `isInfinitesimal_iff_two_pow_neg`
- `\label{l:infinitesimal}`: `mem_radical_iff_isInfinitesimal`
- `\label{l:max ideal correspondence}`: `PointedLatticeAddMonoidHom.isMaximalLatticeIdeal_ker`,
  `isMaximalLatticeIdeal_iff_exists_pointedHom_real`,
  `PointedLatticeAddMonoidHom.nonempty_real`
-/

@[expose] public section

namespace Papers.arxiv_2606_31882

open Order AddSubgroup
open scoped Papers.arxiv_2606_31882

/-! ### Strong Unit Equivalences -/

section StrongUnits

variable {A : Type*} [AddGroup A] [Lattice A] [AddLeftMono A] [AddRightMono A]

/-- For a nonpositive element `p ≤ 0` of a lattice-ordered group, the pointed strong unit
condition `(SU)` coincides with the negative strong unit condition `(SU-)`. -/
theorem isPointedStrongUnit_iff_isNegStrongUnit_of_nonpos {p : A} (hp : p ≤ 0) :
    IsPointedStrongUnit p ↔ IsNegStrongUnit p := by
  rw [isPointedStrongUnit_iff, isNegStrongUnit_iff]
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨z, hz⟩ := h (-a)
    have hneg : (-z) • p ≤ a := by
      rw [neg_zsmul]
      exact neg_le.mp hz
    cases hk : -z with
    | ofNat n =>
      exact ⟨n, by simpa [hk] using hneg⟩
    | negSucc m =>
      have h0 : 0 ≤ (-z) • p := by
        rw [hk, negSucc_zsmul]
        exact neg_nonneg.mpr (nsmul_nonpos hp (m + 1))
      exact ⟨0, by simpa using h0.trans hneg⟩
  · obtain ⟨n, hn⟩ := h (-a)
    exact ⟨-(n : ℤ), by simpa [neg_zsmul] using le_neg.mp hn⟩

/-- For a nonpositive element `p ≤ 0` of a lattice-ordered group, `p` is a pointed strong unit if
and only if `-p` is a standard strong order unit. -/
theorem isPointedStrongUnit_iff_isStrongOrderUnit_neg {p : A} (hp : p ≤ 0) :
    IsPointedStrongUnit p ↔ IsStrongOrderUnit (-p) := by
  rw [isPointedStrongUnit_iff_isNegStrongUnit_of_nonpos hp, isNegStrongUnit_iff,
    isStrongOrderUnit_iff_exists_le]
  refine ⟨fun h ↦ ⟨neg_nonneg.mpr hp, fun a ↦ ?_⟩, fun ⟨_, h⟩ a ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h (-a)
    exact ⟨n, by simpa [nsmul_neg] using le_neg.mp hn⟩
  · obtain ⟨n, hn⟩ := h (-a)
    exact ⟨n, by simpa [nsmul_neg] using neg_le.mp hn⟩

/-- If `p` is a pointed strong unit in a lattice-ordered group, then `|p|` is a standard strong
order unit. -/
theorem IsPointedStrongUnit.isStrongOrderUnit_abs {p : A} (hp : IsPointedStrongUnit p) :
    IsStrongOrderUnit |p| := by
  rw [isStrongOrderUnit_iff_exists_le]
  refine ⟨abs_nonneg p, fun a ↦ ?_⟩
  obtain ⟨z, hz⟩ := isPointedStrongUnit_iff.mp hp a
  exact ⟨z.natAbs, hz.trans ((le_abs_self (z • p)).trans_eq (abs_zsmul_of_addGroup z p))⟩

end StrongUnits

/-- `-1 : ℝ` is a pointed strong unit of `ℝ`. -/
theorem isPointedStrongUnit_neg_one_real : IsPointedStrongUnit (-1 : ℝ) := by
  rw [isPointedStrongUnit_iff]
  intro a
  obtain ⟨n, hn⟩ := exists_nat_ge a
  exact ⟨-(n : ℤ), by simpa using hn⟩

/-! ### Abelian $\ell$-Group Identities -/

section AbelianLGroupIdentities

variable {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]

/-- Decomposition of any element `a` of an Abelian $\ell$-group as `(a ⊓ 0) + (a ⊔ 0)`. -/
theorem eq_inf_zero_add_sup_zero (a : A) : a = a ⊓ 0 + a ⊔ 0 := by
  calc a = a⁺ - a⁻ := (posPart_sub_negPart a).symm
    _ = -a⁻ + a⁺ := by rw [sub_eq_add_neg, add_comm]
    _ = a ⊓ 0 + a ⊔ 0 := by rw [negPart_def, neg_sup, neg_zero, neg_neg, posPart_def]

/-- Orthogonal positive parts of differences: `((a - b) ⊔ 0) ⊓ ((b - a) ⊔ 0) = 0`. -/
theorem sup_sub_zero_inf_sup_sub_zero (a b : A) : ((a - b) ⊔ 0) ⊓ ((b - a) ⊔ 0) = 0 := by
  simpa [posPart_def, negPart_def, neg_sub] using posPart_inf_negPart_eq_zero (a - b)

/-- Right translation distributes over binary suprema in an Abelian $\ell$-group. -/
theorem sup_add_right_eq_sup (a b c : A) : (a ⊔ b) + c = (a + c) ⊔ (b + c) :=
  sup_add a b c

/-- Identity `(a - b) ⊔ 0 = a - a ⊓ b` in an Abelian $\ell$-group. -/
theorem sub_inf_eq_sub_sup_zero (a b : A) : (a - b) ⊔ 0 = a - a ⊓ b := by
  rw [← sub_self a, sup_comm, ← sub_inf]

/-- Triangle inequality `|a + b| ≤ |a| + |b|` in an Abelian $\ell$-group. -/
theorem abs_add_le_abs_add_abs (a b : A) : |a + b| ≤ |a| + |b| :=
  abs_add_le a b

end AbelianLGroupIdentities

/-! ### Generated $\ell$-Ideals and Ideal Joins -/

section IdealClosure

variable {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]

/-- The $\ell$-ideal closure `latticeIdealClosure S` equals the intersection of all $\ell$-ideals
containing `S`. -/
theorem latticeIdealClosure_eq_sInf (S : Set A) :
    latticeIdealClosure S = sInf {I : AddSubgroup A | IsLatticeIdeal A I ∧ S ⊆ (I : Set A)} := by
  refine le_antisymm ?_ (sInf_le ⟨inferInstance, subset_latticeIdealClosure S⟩)
  refine le_sInf fun I ⟨hI, hSI⟩ ↦ ?_
  let _ : IsLatticeIdeal A I := hI
  exact latticeIdealClosure_le_iff.mpr hSI

/-- Every $\ell$-ideal `I` equals the $\ell$-ideal closure of its underlying set. -/
@[simp] theorem latticeIdealClosure_coe (I : AddSubgroup A) [IsLatticeIdeal A I] :
    latticeIdealClosure (I : Set A) = I :=
  le_antisymm (latticeIdealClosure_le_iff.mpr Set.Subset.rfl)
    (subset_latticeIdealClosure (I : Set A))

omit [IsOrderedAddMonoid A] in
private lemma list_split_union (S T : Set A) :
    ∀ l : List A, (∀ b ∈ l, b ∈ S ∪ T) →
      ∃ l₁ l₂ : List A, (∀ b ∈ l₁, b ∈ S) ∧ (∀ c ∈ l₂, c ∈ T) ∧
        (l.map abs).sum = (l₁.map abs).sum + (l₂.map abs).sum
  | [], _ => ⟨[], [], fun _ h ↦ False.elim (List.not_mem_nil h),
      fun _ h ↦ False.elim (List.not_mem_nil h), by simp⟩
  | b :: bs, hb => by
    obtain ⟨l₁, l₂, hl₁, hl₂, hsum⟩ :=
      list_split_union S T bs fun c hc ↦ hb c (List.mem_cons_of_mem b hc)
    rcases hb b List.mem_cons_self with hS | hT
    · refine ⟨b :: l₁, l₂, fun c hc ↦ ?_, hl₂, ?_⟩
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact hS
        · exact hl₁ c hc'
      · simp [hsum, add_assoc]
    · refine ⟨l₁, b :: l₂, hl₁, fun c hc ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact hT
        · exact hl₂ c hc'
      · simp [hsum, add_left_comm]

private lemma list_map_abs_sum_nonneg : ∀ l : List A, 0 ≤ (l.map abs).sum
  | [] => by simp
  | b :: bs => by
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (abs_nonneg b) (list_map_abs_sum_nonneg bs)

/-- Membership in `latticeIdealClosure (S ∪ T)` is equivalent to bounding `|x| ≤ |y| + |z|` by
elements `y ∈ latticeIdealClosure S` and `z ∈ latticeIdealClosure T`. -/
theorem mem_latticeIdealClosure_union_iff {S T : Set A} {x : A} :
    x ∈ latticeIdealClosure (S ∪ T) ↔
      ∃ y ∈ latticeIdealClosure S, ∃ z ∈ latticeIdealClosure T, |x| ≤ |y| + |z| := by
  constructor
  · intro hx
    rw [mem_latticeIdealClosure_iff] at hx
    obtain ⟨l, hl, hxl⟩ := hx
    obtain ⟨l₁, l₂, hl₁, hl₂, hsum⟩ := list_split_union S T l hl
    refine ⟨(l₁.map abs).sum, mem_latticeIdealClosure_iff.mpr ⟨l₁, hl₁, ?_⟩,
      (l₂.map abs).sum, mem_latticeIdealClosure_iff.mpr ⟨l₂, hl₂, ?_⟩, ?_⟩
    · rw [abs_of_nonneg (list_map_abs_sum_nonneg l₁)]
    · rw [abs_of_nonneg (list_map_abs_sum_nonneg l₂)]
    · rw [abs_of_nonneg (list_map_abs_sum_nonneg l₁),
        abs_of_nonneg (list_map_abs_sum_nonneg l₂), ← hsum]
      exact hxl
  · rintro ⟨y, hy, z, hz, hxyz⟩
    obtain ⟨l₁, hl₁, hyl₁⟩ :=
      mem_latticeIdealClosure_iff.mp (IsConvexLatticeSubgroup.abs_mem hy)
    obtain ⟨l₂, hl₂, hzl₂⟩ :=
      mem_latticeIdealClosure_iff.mp (IsConvexLatticeSubgroup.abs_mem hz)
    rw [abs_abs] at hyl₁ hzl₂
    refine mem_latticeIdealClosure_iff.mpr ⟨l₁ ++ l₂, fun b hb ↦ ?_, ?_⟩
    · rcases List.mem_append.mp hb with hb₁ | hb₂
      · exact Or.inl (hl₁ b hb₁)
      · exact Or.inr (hl₂ b hb₂)
    · rw [List.map_append, List.sum_append]
      exact hxyz.trans (add_le_add hyl₁ hzl₂)

/-- Membership in `latticeIdealClosure ((I : Set A) ∪ (J : Set A))` for two $\ell$-ideals `I` and
`J` is equivalent to `∃ i ∈ I, ∃ j ∈ J, |x| ≤ |i| + |j|`. -/
theorem mem_latticeIdealClosure_coe_union_iff {I J : AddSubgroup A}
    [IsLatticeIdeal A I] [IsLatticeIdeal A J] {x : A} :
    x ∈ latticeIdealClosure ((I : Set A) ∪ (J : Set A)) ↔
      ∃ i ∈ I, ∃ j ∈ J, |x| ≤ |i| + |j| := by
  rw [mem_latticeIdealClosure_union_iff, latticeIdealClosure_coe I, latticeIdealClosure_coe J]

/-- The subgroup join `I ⊔ J` of two $\ell$-ideals equals `latticeIdealClosure (I ∪ J)`. -/
theorem sup_eq_latticeIdealClosure_union (I J : AddSubgroup A)
    [IsLatticeIdeal A I] [IsLatticeIdeal A J] :
    I ⊔ J = latticeIdealClosure ((I : Set A) ∪ (J : Set A)) := by
  refine le_antisymm (sup_le ?_ ?_) (fun x hx ↦ ?_)
  · exact fun x hx ↦ subset_latticeIdealClosure ((I : Set A) ∪ (J : Set A)) (Or.inl hx)
  · exact fun x hx ↦ subset_latticeIdealClosure ((I : Set A) ∪ (J : Set A)) (Or.inr hx)
  · obtain ⟨i, hi, j, hj, hxij⟩ := mem_latticeIdealClosure_coe_union_iff.mp hx
    have hpos : x⁺ ≤ |i| + |j| :=
      (sup_le (le_abs_self x) (abs_nonneg x)).trans hxij
    have hneg : x⁻ ≤ |i| + |j| :=
      (sup_le (neg_le_abs x) (abs_nonneg x)).trans hxij
    obtain ⟨u₁, v₁, hu₁0, hu₁i, hv₁0, hv₁j, hpos_eq⟩ :=
      exists_add_of_nonneg_of_le_add (posPart_nonneg x) (abs_nonneg i) (abs_nonneg j) hpos
    obtain ⟨u₂, v₂, hu₂0, hu₂i, hv₂0, hv₂j, hneg_eq⟩ :=
      exists_add_of_nonneg_of_le_add (negPart_nonneg x) (abs_nonneg i) (abs_nonneg j) hneg
    have hmem_pos : x⁺ ∈ I ⊔ J := by
      rw [hpos_eq]
      exact (I ⊔ J).add_mem
        ((le_sup_left : I ≤ I ⊔ J) (IsConvexLatticeSubgroup.mem_of_nonneg_of_le hu₁0 hu₁i
          (IsConvexLatticeSubgroup.abs_mem hi)))
        ((le_sup_right : J ≤ I ⊔ J) (IsConvexLatticeSubgroup.mem_of_nonneg_of_le hv₁0 hv₁j
          (IsConvexLatticeSubgroup.abs_mem hj)))
    have hmem_neg : x⁻ ∈ I ⊔ J := by
      rw [hneg_eq]
      exact (I ⊔ J).add_mem
        ((le_sup_left : I ≤ I ⊔ J) (IsConvexLatticeSubgroup.mem_of_nonneg_of_le hu₂0 hu₂i
          (IsConvexLatticeSubgroup.abs_mem hi)))
        ((le_sup_right : J ≤ I ⊔ J) (IsConvexLatticeSubgroup.mem_of_nonneg_of_le hv₂0 hv₂j
          (IsConvexLatticeSubgroup.abs_mem hj)))
    rw [← posPart_sub_negPart x]
    exact (I ⊔ J).sub_mem hmem_pos hmem_neg

/-- The subgroup join `I ⊔ J` of two $\ell$-ideals of an Abelian $\ell$-group is an
$\ell$-ideal. -/
theorem isLatticeIdeal_sup (I J : AddSubgroup A)
    [IsLatticeIdeal A I] [IsLatticeIdeal A J] : IsLatticeIdeal A (I ⊔ J) := by
  rw [sup_eq_latticeIdealClosure_union I J]
  infer_instance

/-- The join of two generated $\ell$-ideals `latticeIdealClosure S ⊔ latticeIdealClosure T` equals
`latticeIdealClosure (S ∪ T)`. -/
theorem latticeIdealClosure_union (S T : Set A) :
    latticeIdealClosure (S ∪ T) = latticeIdealClosure S ⊔ latticeIdealClosure T := by
  have := isLatticeIdeal_sup (latticeIdealClosure S) (latticeIdealClosure T)
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · refine latticeIdealClosure_le_iff.mpr (Set.union_subset ?_ ?_)
    · exact (subset_latticeIdealClosure S).trans (le_sup_left : latticeIdealClosure S ≤ _)
    · exact (subset_latticeIdealClosure T).trans (le_sup_right : latticeIdealClosure T ≤ _)
  · exact latticeIdealClosure_le_iff.mpr
      (Set.subset_union_left.trans (subset_latticeIdealClosure (S ∪ T)))
  · exact latticeIdealClosure_le_iff.mpr
      (Set.subset_union_right.trans (subset_latticeIdealClosure (S ∪ T)))

/-- Membership in the $\ell$-ideal generated by `(I : Set A) ∪ {a}` for an $\ell$-ideal `I` is
equivalent to `∃ n : ℕ, ∃ i ∈ I, |x| ≤ i + n • |a|`. -/
theorem mem_latticeIdealClosure_insert_principal_iff {I : AddSubgroup A}
    [IsLatticeIdeal A I] {a x : A} :
    x ∈ latticeIdealClosure ((I : Set A) ∪ {a}) ↔ ∃ n : ℕ, ∃ i ∈ I, |x| ≤ i + n • |a| := by
  constructor
  · intro hx
    rw [mem_latticeIdealClosure_union_iff, latticeIdealClosure_coe I] at hx
    obtain ⟨y, hy, z, hz, hxyz⟩ := hx
    obtain ⟨l, hl, hzl⟩ := mem_latticeIdealClosure_iff.mp hz
    have hsum : (l.map abs).sum = l.length • |a| := by
      clear hzl
      induction l with
      | nil => simp
      | cons b bs ih =>
        have hba : b = a := Set.mem_singleton_iff.mp (hl b List.mem_cons_self)
        have hbs : ∀ c ∈ bs, c ∈ ({a} : Set A) := fun c hc ↦ hl c (List.mem_cons_of_mem b hc)
        simp only [List.map_cons, List.sum_cons, List.length_cons, hba, ih hbs, succ_nsmul,
          add_comm]
    refine ⟨l.length, |y|, IsConvexLatticeSubgroup.abs_mem hy, ?_⟩
    exact hxyz.trans (add_le_add le_rfl (hzl.trans_eq hsum))
  · rintro ⟨n, i, hi, hxi⟩
    refine mem_latticeIdealClosure_iff.mpr ⟨i :: List.replicate n a, fun b hb ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hb with rfl | hrep
      · exact Or.inl hi
      · exact Or.inr (List.eq_of_mem_replicate hrep)
    · have hrep : ((List.replicate n a).map abs).sum = n • |a| := by
        clear hxi
        induction n with
        | zero => simp
        | succ k ih =>
          simp only [List.replicate_succ, List.map_cons, List.sum_cons, ih, succ_nsmul, add_comm]
      simp only [List.map_cons, List.sum_cons, hrep]
      exact hxi.trans (add_le_add (le_abs_self i) le_rfl)

/-- If `M` is a maximal $\ell$-ideal of `A` and `a ∉ M`, then every `x : A` satisfies
`|x| ≤ i + n • |a|` for some `n : ℕ` and `i ∈ M`. -/
theorem exists_abs_le_add_nsmul_of_notMem (M : AddSubgroup A)
    [hM : IsMaximalLatticeIdeal A M] {a : A} (ha : a ∉ M) (x : A) :
    ∃ n : ℕ, ∃ i ∈ M, |x| ≤ i + n • |a| := by
  let J := latticeIdealClosure ((M : Set A) ∪ {a})
  have hMJ : M ≤ J := fun m hm ↦ subset_latticeIdealClosure ((M : Set A) ∪ {a}) (Or.inl hm)
  have haJ : a ∈ J := subset_latticeIdealClosure ((M : Set A) ∪ {a}) (Or.inr rfl)
  have hJ_top : J = ⊤ := (hM.eq_or_eq_top hMJ).resolve_left fun hEq ↦ ha (hEq ▸ haJ)
  have hxJ : x ∈ J := hJ_top ▸ trivial
  exact mem_latticeIdealClosure_insert_principal_iff.mp hxJ

end IdealClosure

/-! ### Infinitesimals and the Radical -/

section Infinitesimals

variable {A : Type*} [AddGroup A] [Lattice A] [AddLeftMono A] [AddRightMono A]

/-- Negative-cone characterization `(INF-)` of infinitesimals: for `p ≤ 0` and `a ≤ 0`, `a` is
infinitesimal relative to `p` iff `0 ≤ n • a - p` for all `n : ℕ`. -/
theorem isInfinitesimal_iff_neg {p a : A} (hp : p ≤ 0) (ha : a ≤ 0) :
    IsInfinitesimal p a ↔ ∀ n : ℕ, 0 ≤ n • a - p := by
  rw [isInfinitesimal_iff, abs_of_nonpos ha, abs_of_nonpos hp]
  refine ⟨fun h n ↦ ?_, fun h n ↦ ?_⟩
  · have h1 : -(n • a) ≤ -p := by simpa [nsmul_neg] using h n
    exact sub_nonneg.mpr (neg_le_neg_iff.mp h1)
  · have h1 : p ≤ n • a := sub_nonneg.mp (h n)
    simpa [nsmul_neg] using neg_le_neg_iff.mpr h1

/-- Dyadic-power characterization of negative infinitesimals: for `p ≤ 0` and `a ≤ 0`, `a` is
infinitesimal relative to `p` iff `0 ≤ 2 ^ k • a - p` for all `k : ℕ`. -/
theorem isInfinitesimal_iff_two_pow_neg {p a : A} (hp : p ≤ 0) (ha : a ≤ 0) :
    IsInfinitesimal p a ↔ ∀ k : ℕ, 0 ≤ 2 ^ k • a - p := by
  rw [isInfinitesimal_iff_neg hp ha]
  refine ⟨fun h k ↦ h (2 ^ k), fun h n ↦ ?_⟩
  have hle : (2 ^ n) • a ≤ n • a := by
    have hnat : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
    exact neg_le_neg_iff.mp (by
      simpa [nsmul_neg] using nsmul_le_nsmul_left (neg_nonneg.mpr ha) hnat)
  exact (h n).trans (sub_le_sub_right hle p)

end Infinitesimals

/-- Characterization of the radical of a strongly pointed Abelian $\ell$-group: an element `a : A`
belongs to `radical A` if and only if it is infinitesimal relative to the pointed strong unit `p`.
-/
theorem mem_radical_iff_isInfinitesimal {A : Type*} [AddCommGroup A] [Lattice A]
    [IsOrderedAddMonoid A] {p : A} (hp : IsPointedStrongUnit p) (a : A) :
    a ∈ radical A ↔ IsInfinitesimal p a := by
  rw [mem_radical_iff, isInfinitesimal_iff]
  constructor
  · intro ha
    by_contra hnot
    push Not at hnot
    obtain ⟨n, hn⟩ := hnot
    set u : A := (n • |a| - |p|) ⊔ 0
    have hu_pos : u ≠ 0 := fun hu0 ↦ hn <| by
      have hle : n • |a| - |p| ≤ 0 := sup_eq_right.mp hu0
      exact sub_nonpos.mp hle
    have hu_not_bot : u ∉ (⊥ : AddSubgroup A) := by rwa [AddSubgroup.mem_bot]
    obtain ⟨P, hP, _, huP⟩ := exists_isPrimeLatticeIdeal_notMem hu_not_bot
    obtain ⟨M, hM, hPM, hpM⟩ :=
      exists_isMaximalLatticeIdeal_of_isStrongOrderUnit_of_ne_top
        hp.isStrongOrderUnit_abs hP.ne_top
    have haM : a ∈ M := ha M hM
    have hnaM : n • |a| ∈ M :=
      M.nsmul_mem (IsConvexLatticeSubgroup.abs_mem haM) n
    have hu_le : u ≤ n • |a| := by
      refine sup_le (sub_le_self _ (abs_nonneg p)) (nsmul_nonneg (abs_nonneg a) n)
    have huM : u ∈ M :=
      IsConvexLatticeSubgroup.mem_of_nonneg_of_le le_sup_right hu_le hnaM
    have horth : u ⊓ ((|p| - n • |a|) ⊔ 0) = 0 := by
      simpa [u, neg_sub] using sup_sub_zero_inf_sup_sub_zero (n • |a|) |p|
    have hotherP : (|p| - n • |a|) ⊔ 0 ∈ P := (hP.mem_or_mem_of_inf_eq_zero horth).resolve_left huP
    have hotherM : (|p| - n • |a|) ⊔ 0 ∈ M := hPM hotherP
    have hdiff_eq : (|p| - n • |a|) ⊔ 0 - u = |p| - n • |a| := by
      have hu_neg : -u = (|p| - n • |a|) ⊓ 0 := by
        simp [u, neg_sup, neg_sub]
      rw [sub_eq_add_neg, hu_neg, add_comm]
      exact (eq_inf_zero_add_sup_zero (|p| - n • |a|)).symm
    have hdiffM : |p| - n • |a| ∈ M := hdiff_eq ▸ M.sub_mem hotherM huM
    have hpM_mem : |p| ∈ M := by
      simpa [sub_add_cancel] using M.add_mem hdiffM hnaM
    exact hpM hpM_mem
  · intro hinf M hM
    by_contra haM
    obtain ⟨n, i, hiM, hpi⟩ := exists_abs_le_add_nsmul_of_notMem M haM p
    have hinf1 : (n + 1) • |a| ≤ |p| := hinf (n + 1)
    have ha_le : |a| ≤ |p| - n • |a| := by
      rw [succ_nsmul, add_comm] at hinf1
      exact le_sub_iff_add_le.mpr hinf1
    have hle_i : |a| ≤ i := ha_le.trans (sub_le_iff_le_add.mpr hpi)
    have ha_abs_M : |a| ∈ M :=
      IsConvexLatticeSubgroup.mem_of_nonneg_of_le (abs_nonneg a) hle_i hiM
    exact haM (IsConvexLatticeSubgroup.abs_mem_iff.mp ha_abs_M)

/-! ### Maximal $\ell$-Ideal Correspondence -/

section MaximalIdealCorrespondence

/-- The kernel of any pointed $\ell$-group homomorphism `v : PointedLatticeAddMonoidHom A ℝ p (-1)`
is a maximal $\ell$-ideal of `A`. -/
theorem PointedLatticeAddMonoidHom.isMaximalLatticeIdeal_ker {A : Type*} [AddCommGroup A]
    [Lattice A] [IsOrderedAddMonoid A] {p : A} (v : PointedLatticeAddMonoidHom A ℝ p (-1)) :
    IsMaximalLatticeIdeal A (v : A →+ ℝ).ker := by
  have hker : (v.toLatticeAddMonoidHom : A →+ ℝ).ker = (v : A →+ ℝ).ker := by
    ext x
    rfl
  rw [← hker]
  refine v.toLatticeAddMonoidHom.isMaximalLatticeIdeal_ker_of_ne_zero ⟨p, ?_⟩
  change v p ≠ 0
  rw [v.map_point]
  norm_num

/-- In a strongly negatively pointed Abelian $\ell$-group `(A, p)` (`p ≤ 0`), an `AddSubgroup`
`I` is a maximal $\ell$-ideal if and only if `I` is the kernel of a pointed $\ell$-group
homomorphism `v : PointedLatticeAddMonoidHom A ℝ p (-1)`. -/
theorem isMaximalLatticeIdeal_iff_exists_pointedHom_real {A : Type*} [AddCommGroup A]
    [Lattice A] [IsOrderedAddMonoid A] {p : A} (hp0 : p ≤ 0)
    (hp : IsPointedStrongUnit p) {I : AddSubgroup A} :
    IsMaximalLatticeIdeal A I ↔
      ∃ v : PointedLatticeAddMonoidHom A ℝ p (-1), (v : A →+ ℝ).ker = I := by
  constructor
  · intro hI
    have hu : IsStrongOrderUnit (-p) :=
      (isPointedStrongUnit_iff_isStrongOrderUnit_neg hp0).mp hp
    obtain ⟨f, ⟨hf_ker, hf_neg⟩, _⟩ :=
      IsMaximalLatticeIdeal.existsUnique_latticeAddMonoidHom_real_of_isStrongOrderUnit
        hu I
    have hfp : f p = -1 := by
      have hneg : -f p = 1 := by simpa [map_neg] using hf_neg
      exact neg_eq_iff_eq_neg.mp hneg
    refine ⟨⟨f, hfp⟩, ?_⟩
    rw [← hf_ker]
    ext x
    rfl
  · rintro ⟨v, rfl⟩
    exact PointedLatticeAddMonoidHom.isMaximalLatticeIdeal_ker v

/-- Every nontrivial strongly negatively pointed Abelian $\ell$-group `(A, p)` (`p ≤ 0`, `p ≠ 0`)
admits at least one pointed $\ell$-group homomorphism into `(ℝ, -1)`. -/
theorem PointedLatticeAddMonoidHom.nonempty_real {A : Type*} [AddCommGroup A] [Lattice A]
    [IsOrderedAddMonoid A] {p : A} (hp0 : p ≤ 0) (hp : IsPointedStrongUnit p)
    (hpne : p ≠ 0) :
    Nonempty (PointedLatticeAddMonoidHom A ℝ p (-1)) := by
  let _ : Nontrivial A := ⟨⟨p, 0, hpne⟩⟩
  have hu : IsStrongOrderUnit (-p) :=
    (isPointedStrongUnit_iff_isStrongOrderUnit_neg hp0).mp hp
  obtain ⟨M, hM, _⟩ := exists_isMaximalLatticeIdeal_of_isStrongOrderUnit hu
  obtain ⟨v, _⟩ :=
    (isMaximalLatticeIdeal_iff_exists_pointedHom_real hp0 hp).mp hM
  exact ⟨v⟩

end MaximalIdealCorrespondence

end Papers.arxiv_2606_31882
