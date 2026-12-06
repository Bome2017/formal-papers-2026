module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Andrey Mamontov, Sergey Shpectorov, and Victor
Zhelyabin, "Radicals in primitive axial algebras", arXiv:2602.11984 (v1),
https://arxiv.org/abs/2602.11984. Original paper copyright (c) 2026 Andrey Mamontov, Sergey
Shpectorov, Victor Zhelyabin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md.
-/
public import Papers.arxiv_2602_11984.HullKernelTopology
public import Papers.arxiv_2602_11984.IdealComplementSemisimplicity

/-!
# Main Radical Inclusion, Applications to Jordan and Majorana Algebras, and Non-Annihilation Graph

Synthesis of the main radical inclusion theorem $R(A) \subseteq J(A) \subseteq A^\perp$, its
applications to quotients by $A^\perp$, simplicity criteria, algebras of Jordan type $\eta$, and
Majorana algebras, together with the non-annihilation graph $\Delta$ on generating axes:

1. **Semisimplicity modulo $A^\perp$ and main radical inclusions (Theorem 1.1 & Corollary 7.1)**:
   for any primitive $\mathcal{F}$-axial algebra $(A, X)$ equipped with a Frobenius form $B$, the
   quotient $A / A^\perp$ is semisimple (an internal direct sum of simple primitive
   $\mathcal{F}$-axial block ideals), $J(A / A^\perp) = 0$, $J(A) \subseteq A^\perp$, and hence
   $R(A) \subseteq J(A) \subseteq A^\perp$, with equality $R(A) = J(A) = A^\perp$ whenever
   $B(a, a) \neq 0$ for all $a \in X$.
2. **Simplicity modulo $A^\perp$ when $0 \notin \mathcal{F}$ or $0 \notin 0 \star 0$
   (Corollary 7.2)**: if $0 \notin \mathcal{F}$ or $0 \notin 0 \star 0$ and $B \neq 0$, then
   $A / A^\perp$ has a unique block and is simple (while $B = 0$ yields the zero quotient).
3. **Algebras of Jordan type $\eta$ and Majorana algebras (Corollaries 7.3--7.4)**:
   every primitive axial algebra of Jordan type $\eta$ satisfies $R(A) = J(A) = A^\perp$ with
   $A / A^\perp$ semisimple via the Hall--Segev--Shpectorov Frobenius form, and every Majorana
   algebra decomposes as an internal direct sum of simple Majorana block ideals.
4. **Non-annihilation graph $\Delta$ and structural equivalences (Section 9)**:
   the simple graph $\Delta$ on $X$ with adjacency $a \neq b \wedge a b \neq 0$, the equivalence
   $R(A) = J(A) \iff J(A) \cap X = \emptyset$, indecomposability iff simplicity when $A^\perp = 0$
   (in particular for Majorana algebras), and containment of connected components of $\Delta$ within
   summands of any internal direct sum decomposition.

## Main declarations

- **Main theorem & quotient by $A^\perp$**:
  `Papers.arxiv_2602_11984.semisimple_quotient_frobeniusRadical`,
  `Papers.arxiv_2602_11984.jacobsonRadical_quotient_frobeniusRadical_eq_bot`,
  `Papers.arxiv_2602_11984.jacobsonRadical_le_frobeniusRadicalIdeal`,
  `Papers.arxiv_2602_11984.axialRadical_le_jacobsonRadical_and_le_frobeniusRadicalIdeal`,
  `Papers.arxiv_2602_11984.axialRadical_eq_jacobsonRadical_eq_frobeniusRadicalIdeal`.
- **Simplicity criterion, Jordan type, and Majorana semisimplicity**:
  `Papers.arxiv_2602_11984.isSimple_quotient_frobeniusRadical`,
  `Papers.arxiv_2602_11984.subsingleton_or_isSimple_quotient_frobeniusRadical`,
  `Papers.arxiv_2602_11984.not_forall_isSimple_quotient_frobeniusRadical`,
  `Papers.arxiv_2602_11984.jordanFusionLaw_radicals_eq_and_semisimple`,
  `Papers.arxiv_2602_11984.isMajoranaAlgebra_semisimple`.
- **Non-annihilation graph & Section 9 equivalences**:
  `Papers.arxiv_2602_11984.nonAnnihilationGraph`,
  `Papers.arxiv_2602_11984.nonAnnihilationGraph_def`,
  `Papers.arxiv_2602_11984.nonAnnihilationGraph_adj_iff`,
  `Papers.arxiv_2602_11984.exists_nonzero_frobeniusForm_iff_exists_block_nonzero_frobeniusForm`,
  `Papers.arxiv_2602_11984.axialRadical_eq_jacobsonRadical_iff_disjoint`,
  `Papers.arxiv_2602_11984.isIndecomposable_iff_isSimple_of_frobeniusRadical_eq_bot`,
  `Papers.arxiv_2602_11984.isIndecomposable_iff_isSimple_of_isMajoranaAlgebra`,
  `Papers.arxiv_2602_11984.nonAnnihilationGraph_not_adj_of_isInternal`,
  `Papers.arxiv_2602_11984.exists_mem_of_reachable_nonAnnihilationGraph`,
  `Papers.arxiv_2602_11984.exists_mem_of_connectedComponent_nonAnnihilationGraph`.
- **Intended-domain witnesses (`Ryba2D` and `AxialAlgebra.Matsuo3C`)**:
  `Papers.arxiv_2602_11984.Ryba2D.radicals_eq_bot_and_isSimple_quotient`,
  `Papers.arxiv_2602_11984.Ryba2D.nonAnnihilationGraph_adj_a0_a1`,
  `Papers.arxiv_2602_11984.matsuo3C_jordanFusionLaw_radicals_eq`,
  `Papers.arxiv_2602_11984.matsuo3C_majorana_semisimple`.

## Source correspondence

- `Radical.tex` (`arXiv:2602.11984v1`, Sections 1, 7, and 9):
  - Section 1, Theorem 1.1 (lines 98--101) & non-singular equality (lines 103--105):
    `Papers.arxiv_2602_11984.axialRadical_le_jacobsonRadical_and_le_frobeniusRadicalIdeal`,
    `Papers.arxiv_2602_11984.axialRadical_eq_jacobsonRadical_eq_frobeniusRadicalIdeal`.
  - Section 7, Corollary 7.1 (lines 598--601):
    `Papers.arxiv_2602_11984.semisimple_quotient_frobeniusRadical`,
    `Papers.arxiv_2602_11984.jacobsonRadical_quotient_frobeniusRadical_eq_bot`,
    `Papers.arxiv_2602_11984.jacobsonRadical_le_frobeniusRadicalIdeal`.
  - Section 7, Corollary 7.2 (lines 610--613):
    `Papers.arxiv_2602_11984.isSimple_quotient_frobeniusRadical`,
    `Papers.arxiv_2602_11984.subsingleton_or_isSimple_quotient_frobeniusRadical`,
    `Papers.arxiv_2602_11984.not_forall_isSimple_quotient_frobeniusRadical`.
  - Section 7, Corollary 7.3 (lines 649--652):
    `Papers.arxiv_2602_11984.jordanFusionLaw_radicals_eq_and_semisimple`,
    `Papers.arxiv_2602_11984.matsuo3C_jordanFusionLaw_radicals_eq`.
  - Section 7, Corollary 7.4 (lines 690--692):
    `Papers.arxiv_2602_11984.isMajoranaAlgebra_semisimple`,
    `Papers.arxiv_2602_11984.matsuo3C_majorana_semisimple`.
  - Section 9, Definition 9.4 (lines 835--839) & remarks (lines 810--811, 815--818, 850--856):
    `Papers.arxiv_2602_11984.nonAnnihilationGraph`,
    `Papers.arxiv_2602_11984.exists_nonzero_frobeniusForm_iff_exists_block_nonzero_frobeniusForm`,
    `Papers.arxiv_2602_11984.axialRadical_eq_jacobsonRadical_iff_disjoint`,
    `Papers.arxiv_2602_11984.isIndecomposable_iff_isSimple_of_frobeniusRadical_eq_bot`,
    `Papers.arxiv_2602_11984.isIndecomposable_iff_isSimple_of_isMajoranaAlgebra`,
    `Papers.arxiv_2602_11984.nonAnnihilationGraph_not_adj_of_isInternal`,
    `Papers.arxiv_2602_11984.exists_mem_of_reachable_nonAnnihilationGraph`,
    `Papers.arxiv_2602_11984.exists_mem_of_connectedComponent_nonAnnihilationGraph`,
    `Papers.arxiv_2602_11984.Ryba2D.radicals_eq_bot_and_isSimple_quotient`,
    `Papers.arxiv_2602_11984.Ryba2D.nonAnnihilationGraph_adj_a0_a1`.

## Formalization Notes

- **Zero Frobenius form in Section 7, Corollary 7.2 (`Radical.tex`, lines 610--613)**:
  Section 2 (`Radical.tex`, lines 107 and 236--239) permits the zero Frobenius form $B = 0$,
  for which $A^\perp = A$ and the quotient $A / A^\perp = \{0\}$ fails `NonAssocAlgebra.IsSimple`.
  `Papers.arxiv_2602_11984.not_forall_isSimple_quotient_frobeniusRadical` refutes the literal
  unguarded statement on `Ryba2D`, `Papers.arxiv_2602_11984.isSimple_quotient_frobeniusRadical`
  proves simplicity under the sharp guard `B ≠ 0`, and
  `Papers.arxiv_2602_11984.subsingleton_or_isSimple_quotient_frobeniusRadical` establishes the
  unconditional dichotomy `Subsingleton (A ⧸ frobeniusRadicalIdeal hB) ∨ IsSimple K (A ⧸ ...)`.
-/

public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2602_11984

private theorem isScalarTower_of_comm {K A : Type*} [CommRing K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A] :
    IsScalarTower K A A :=
  ⟨fun r x y ↦ by change (r • x) * y = r • (x * y); rw [mul_comm, mul_smul_comm, mul_comm]⟩

/-! ### 1. Semisimplicity modulo $A^\perp$ and main radical inclusions (Theorem 1.1 & Corollary 7.1)
-/

section MainAndModuloFrobeniusRadical
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]

/-- For any primitive $\mathcal{F}$-axial algebra `(A, X)` equipped with a Frobenius form `B`,
the quotient `A ⧸ frobeniusRadicalIdeal hB` decomposes as the internal direct sum of its simple
primitive $\mathcal{F}$-axial block ideals. -/
theorem semisimple_quotient_frobeniusRadical {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B)
    {instDec : DecidableEq
      (Quotient (axisEquivSetoid K (quotientAxes (frobeniusRadicalIdeal hB) X)))} :
    (∀ ⦃c c' : Quotient (axisEquivSetoid K (quotientAxes (frobeniusRadicalIdeal hB) X))⦄,
      c ≠ c' → ∀ ⦃x y : A ⧸ frobeniusRadicalIdeal hB⦄,
        x ∈ blockOfClass K (quotientAxes (frobeniusRadicalIdeal hB) X) c →
        y ∈ blockOfClass K (quotientAxes (frobeniusRadicalIdeal hB) X) c' → x * y = 0) ∧
    (∀ c : Quotient (axisEquivSetoid K (quotientAxes (frobeniusRadicalIdeal hB) X)),
      AxialAlgebra.IsPrimitiveAxialAlgebra K F
        {x : ↥(blockOfClass K (quotientAxes (frobeniusRadicalIdeal hB) X) c) |
          ∃ hx : (x : A ⧸ frobeniusRadicalIdeal hB) ∈
            quotientAxes (frobeniusRadicalIdeal hB) X,
          Quotient.mk
            (axisEquivSetoid K (quotientAxes (frobeniusRadicalIdeal hB) X))
            ⟨(x : A ⧸ frobeniusRadicalIdeal hB), hx⟩ = c} ∧
      NonAssocAlgebra.IsSimple K
        ↥(blockOfClass K (quotientAxes (frobeniusRadicalIdeal hB) X) c)) ∧
    DirectSum.IsInternal
      (fun c : Quotient (axisEquivSetoid K (quotientAxes (frobeniusRadicalIdeal hB) X)) ↦
        (blockOfClass K (quotientAxes (frobeniusRadicalIdeal hB) X) c).toSubmodule) :=
  semisimple_of_frobeniusRadical_eq_bot
    (isPrimitiveAxialAlgebra_quotient hAX (frobeniusRadicalIdeal hB))
    (isFrobeniusForm_frobeniusQuotientForm (frobeniusRadicalIdeal hB) hB
      (toSubmodule_frobeniusRadicalIdeal hB).le)
    (frobeniusRadical_frobeniusQuotientForm_eq_bot (frobeniusRadicalIdeal hB) hB
      (toSubmodule_frobeniusRadicalIdeal hB))

/-- For any primitive $\mathcal{F}$-axial algebra `(A, X)` equipped with a Frobenius form `B`,
the Jacobson radical of `A ⧸ frobeniusRadicalIdeal hB` is trivial (`⊥`). -/
theorem jacobsonRadical_quotient_frobeniusRadical_eq_bot {F : AxialAlgebra.FusionLaw K}
    {X : Set A} (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X)
    {B : LinearMap.BilinForm K A} (hB : AxialAlgebra.IsFrobeniusForm B) :
    NonAssocAlgebra.jacobsonRadical K (A ⧸ frobeniusRadicalIdeal hB) = ⊥ :=
  jacobsonRadical_eq_bot_of_frobeniusRadical_eq_bot
    (isPrimitiveAxialAlgebra_quotient hAX (frobeniusRadicalIdeal hB))
    (isFrobeniusForm_frobeniusQuotientForm (frobeniusRadicalIdeal hB) hB
      (toSubmodule_frobeniusRadicalIdeal hB).le)
    (frobeniusRadical_frobeniusQuotientForm_eq_bot (frobeniusRadicalIdeal hB) hB
      (toSubmodule_frobeniusRadicalIdeal hB))

/-- For any primitive $\mathcal{F}$-axial algebra `(A, X)` equipped with a Frobenius form `B`,
the Jacobson radical `jacobsonRadical K A` is contained in `frobeniusRadicalIdeal hB`. -/
theorem jacobsonRadical_le_frobeniusRadicalIdeal {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) :
    NonAssocAlgebra.jacobsonRadical K A ≤ frobeniusRadicalIdeal hB := by
  set I := frobeniusRadicalIdeal hB
  intro x hx
  have hmk : I.mkQ x ∈ NonAssocAlgebra.jacobsonRadical K (A ⧸ I) := by
    rw [NonAssocAlgebra.jacobsonRadical_def, NonAssocAlgebra.Ideal.mem_sInf]
    intro N hN
    set M := N.comap I.mkQ
    have hIM : I ≤ M := fun y hy ↦ by
      rw [NonAssocAlgebra.Ideal.mem_comap, NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mpr hy]
      exact N.zero_mem
    have hIso : I.quotientOrderIso ⟨M, hIM⟩ = N := by
      ext q; obtain ⟨z, rfl⟩ := I.mkQ_surjective q
      change I.mkQ z ∈ M.toSubmodule.map I.toSubmodule.mkQ ↔ I.mkQ z ∈ N
      rw [Submodule.mem_map]
      refine ⟨?_, fun hz ↦ ⟨z, hz, rfl⟩⟩
      rintro ⟨w, hw, hwz⟩
      have hsub : z - w ∈ I := NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mp (sub_eq_zero.mpr hwz.symm)
      have hz' : I.mkQ z = I.mkQ w := sub_eq_zero.mp
        (by rw [← map_sub]; exact NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mpr hsub)
      rw [hz']; exact hw
    have hM : M.IsMaximal :=
      (NonAssocAlgebra.Ideal.isMaximal_quotientOrderIso_iff hIM).mp (hIso ▸ hN)
    change x ∈ M
    exact NonAssocAlgebra.jacobsonRadical_le_of_isMaximal hM hx
  rw [jacobsonRadical_quotient_frobeniusRadical_eq_bot hAX hB, NonAssocAlgebra.Ideal.mem_bot] at hmk
  exact NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mp hmk

/-- **Main theorem** (Theorem 1.1): if `(A, X)` is a primitive $\mathcal{F}$-axial algebra
equipped with a Frobenius form `B` (possibly zero), then
`axialRadical K X ≤ jacobsonRadical K A ≤ frobeniusRadicalIdeal hB`. -/
theorem axialRadical_le_jacobsonRadical_and_le_frobeniusRadicalIdeal
    {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) :
    axialRadical K X ≤ NonAssocAlgebra.jacobsonRadical K A ∧
      NonAssocAlgebra.jacobsonRadical K A ≤ frobeniusRadicalIdeal hB :=
  ⟨axialRadical_le_jacobsonRadical hAX, jacobsonRadical_le_frobeniusRadicalIdeal hAX hB⟩

/-- When all generating axes `a ∈ X` are non-singular (`B a a ≠ 0`) for a Frobenius form `B` on a
primitive $\mathcal{F}$-axial algebra `(A, X)`, the three radicals coincide:
`axialRadical K X = jacobsonRadical K A = frobeniusRadicalIdeal hB`. -/
theorem axialRadical_eq_jacobsonRadical_eq_frobeniusRadicalIdeal
    {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) {B : LinearMap.BilinForm K A}
    (hB : AxialAlgebra.IsFrobeniusForm B) (hns : ∀ a ∈ X, B a a ≠ 0) :
    axialRadical K X = NonAssocAlgebra.jacobsonRadical K A ∧
      NonAssocAlgebra.jacobsonRadical K A = frobeniusRadicalIdeal hB := by
  obtain ⟨hRJ, hJB⟩ := axialRadical_le_jacobsonRadical_and_le_frobeniusRadicalIdeal hAX hB
  have hRB := axialRadical_eq_frobeniusRadicalIdeal_of_forall_ne_zero hAX hB hns
  exact ⟨le_antisymm hRJ (hRB ▸ hJB), le_antisymm hJB (hRB ▸ hRJ)⟩

end MainAndModuloFrobeniusRadical

/-! ### 2. Simplicity modulo $A^\perp$ when $0 \notin \mathcal{F}$ or $0 \notin 0 \star 0$
(Corollary 7.2) -/

section SimplicityModuloFrobeniusRadical
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]

private theorem exists_mem_of_isAxialAlgebra_of_nontrivial' {B : Type*}
    [NonUnitalNonAssocCommRing B] [Module K B] [SMulCommClass K B B] [Nontrivial B]
    {F : AxialAlgebra.FusionLaw K} {Y : Set B} (hBY : AxialAlgebra.IsAxialAlgebra K F Y) :
    ∃ a : B, a ∈ Y := by
  by_contra hemp; push Not at hemp; obtain ⟨u, hu0⟩ := exists_ne (0 : B)
  exact hu0 <| hBY.induction (motive := fun w ↦ w = 0) (fun a ha ↦ (hemp a ha).elim) rfl
    (fun _ _ h₁ h₂ ↦ by rw [h₁, h₂, add_zero]) (fun _ _ h₁ _ ↦ by rw [h₁, zero_mul])
    (fun _ _ h₁ ↦ by rw [h₁, smul_zero]) u

/-- Suppose that either `0 ∉ F.carrier` or `0 ∉ F.star 0 0`. If a primitive $\mathcal{F}$-axial
algebra `(A, X)` admits a nonzero Frobenius form `B ≠ 0`, then `A ⧸ frobeniusRadicalIdeal hB` is
a simple `K`-algebra. -/
theorem isSimple_quotient_frobeniusRadical {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X)
    (h0 : (0 : K) ∉ F.carrier ∨ (0 : K) ∉ F.star 0 0)
    {B : LinearMap.BilinForm K A} (hB : AxialAlgebra.IsFrobeniusForm B) (hBne : B ≠ 0) :
    NonAssocAlgebra.IsSimple K (A ⧸ frobeniusRadicalIdeal hB) := by
  let _ : IsScalarTower K (A ⧸ frobeniusRadicalIdeal hB) (A ⧸ frobeniusRadicalIdeal hB) :=
    isScalarTower_of_comm
  set I := frobeniusRadicalIdeal hB
  set X' := quotientAxes I X
  have hI_le : I.toSubmodule ≤ AxialAlgebra.frobeniusRadical B :=
    (toSubmodule_frobeniusRadicalIdeal hB).le
  set B' := frobeniusQuotientForm I hB hI_le
  have hB'ne : B' ≠ 0 := (frobeniusQuotientForm_ne_zero_iff I hB hI_le).mpr hBne
  have hnt : Nontrivial (A ⧸ I) := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    exact hB'ne (LinearMap.BilinForm.ext fun u v ↦ by
      rw [Subsingleton.elim u 0]; simp)
  have hAX' : AxialAlgebra.IsPrimitiveAxialAlgebra K F X' := isPrimitiveAxialAlgebra_quotient hAX I
  have hB' : AxialAlgebra.IsFrobeniusForm B' := isFrobeniusForm_frobeniusQuotientForm I hB hI_le
  have hnd' : AxialAlgebra.frobeniusRadical B' = ⊥ :=
    frobeniusRadical_frobeniusQuotientForm_eq_bot I hB (toSubmodule_frobeniusRadicalIdeal hB)
  obtain ⟨x₀, hx₀⟩ := exists_mem_of_isAxialAlgebra_of_nontrivial' (K := K) hAX'.isAxialAlgebra
  let c₀ : Quotient (axisEquivSetoid K X') := Quotient.mk (axisEquivSetoid K X') ⟨x₀, hx₀⟩
  have huniq : ∀ c : Quotient (axisEquivSetoid K X'), c = c₀ := by
    intro c
    refine Quotient.inductionOn c fun ⟨x, hx⟩ ↦ ?_
    by_contra hne
    have hmul0 : x₀ * x = 0 :=
      mul_eq_zero_of_mem_blockOfClass_of_frobeniusRadical_eq_bot hAX' hB' hnd' (Ne.symm hne)
        (by rw [blockOfClass_mk]; exact self_mem_axialBlock x₀)
        (by rw [blockOfClass_mk]; exact self_mem_axialBlock x)
    have h00 := zero_mem_and_zero_mem_star_of_mul_eq_zero (hAX'.isPrimitiveAxis hx₀).isAxis
      (hAX'.isPrimitiveAxis hx).isAxis.ne_zero (hAX'.isPrimitiveAxis hx).isAxis.mul_self hmul0
    rcases h0 with hnot | hnot
    · exact hnot h00.1
    · exact hnot h00.2
  have htop : blockOfClass K X' c₀ = ⊤ := by
    rw [eq_top_iff, ← biSup_blockOfClass_eq_top (K := K) hAX'.isAxialAlgebra]
    exact iSup_le fun c ↦ by rw [huniq c]
  have hS : NonAssocAlgebra.IsSimple K ↥(blockOfClass K X' c₀) :=
    isSimple_blockOfClass_of_frobeniusRadical_eq_bot hAX' hB' hnd' c₀
  let e : (A ⧸ I) ≃ₙₐ[K] ↥(blockOfClass K X' c₀) :=
    { toFun := fun u ↦ ⟨u, htop ▸ NonAssocAlgebra.Ideal.mem_top u⟩
      invFun := fun u ↦ (u : A ⧸ I)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (NonAssocAlgebra.isSimple_congr e).mpr hS

/-- Unconditional dichotomy for Corollary 7.2: if `0 ∉ F.carrier` or `0 ∉ F.star 0 0` and `(A, X)`
is a primitive $\mathcal{F}$-axial algebra equipped with a Frobenius form `B`, then either
`A ⧸ frobeniusRadicalIdeal hB` is subsingleton (when `B = 0`) or simple (when `B ≠ 0`). -/
theorem subsingleton_or_isSimple_quotient_frobeniusRadical {F : AxialAlgebra.FusionLaw K}
    {X : Set A} (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X)
    (h0 : (0 : K) ∉ F.carrier ∨ (0 : K) ∉ F.star 0 0)
    {B : LinearMap.BilinForm K A} (hB : AxialAlgebra.IsFrobeniusForm B) :
    Subsingleton (A ⧸ frobeniusRadicalIdeal hB) ∨
      NonAssocAlgebra.IsSimple K (A ⧸ frobeniusRadicalIdeal hB) := by
  by_cases hB0 : B = 0
  · left; refine ⟨fun u v ↦ ?_⟩
    obtain ⟨x, rfl⟩ := (frobeniusRadicalIdeal hB).mkQ_surjective u
    obtain ⟨y, rfl⟩ := (frobeniusRadicalIdeal hB).mkQ_surjective v
    have htop : frobeniusRadicalIdeal hB = ⊤ := (frobeniusRadicalIdeal_eq_top_iff hB).mpr hB0
    rw [NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mpr (htop ▸ NonAssocAlgebra.Ideal.mem_top x),
      NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mpr (htop ▸ NonAssocAlgebra.Ideal.mem_top y)]
  · right; exact isSimple_quotient_frobeniusRadical hAX h0 hB hB0

end SimplicityModuloFrobeniusRadical

/-- Counterexample to the literal unguarded statement of Corollary 7.2
(`Radical.tex`, lines 610--613): when `B = 0` is admitted as a Frobenius form, `A ⧸ A^\perp` is
the zero algebra `{0}` and fails `NonAssocAlgebra.IsSimple`, as witnessed on
`(Ryba2D, Ryba2D.axes)` with `B = 0`. -/
theorem not_forall_isSimple_quotient_frobeniusRadical :
    ¬ (∀ {K A : Type} [Field K] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
        {F : AxialAlgebra.FusionLaw K} {X : Set A},
        AxialAlgebra.IsPrimitiveAxialAlgebra K F X →
        ((0 : K) ∉ F.carrier ∨ (0 : K) ∉ F.star 0 0) →
        ∀ {B : LinearMap.BilinForm K A} (hB : AxialAlgebra.IsFrobeniusForm B),
          NonAssocAlgebra.IsSimple K (A ⧸ frobeniusRadicalIdeal hB)) := by
  intro h
  have hB : AxialAlgebra.IsFrobeniusForm (0 : LinearMap.BilinForm ℚ Ryba2D) :=
    Ryba2D.not_isSimple_quotient_top.1
  have hS : NonAssocAlgebra.IsSimple ℚ (Ryba2D ⧸ frobeniusRadicalIdeal hB) :=
    h Ryba2D.isPrimitiveAxialAlgebra (Or.inl zero_notMem_rybaFusionLaw) hB
  have htop : frobeniusRadicalIdeal hB = ⊤ :=
    (frobeniusRadicalIdeal_eq_top_iff hB).mpr rfl
  have hzero : ∀ w : Ryba2D ⧸ frobeniusRadicalIdeal hB, w = 0 := fun w ↦ by
    obtain ⟨z, rfl⟩ := (frobeniusRadicalIdeal hB).mkQ_surjective w
    exact NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mpr
      (htop ▸ NonAssocAlgebra.Ideal.mem_top z)
  obtain ⟨u, v, huv⟩ := (NonAssocAlgebra.isNonZeroMul_iff _).mp hS.1
  exact huv (hzero (u * v))

/-! ### 3. Algebras of Jordan type $\eta$ and Majorana algebras (Corollaries 7.3--7.4) -/

section JordanAndMajoranaCorollaries

/-- **Corollary 7.3**: if `(A, X)` is a primitive axial algebra of Jordan type
`AxialAlgebra.jordanFusionLaw η hη0 hη1`, then with respect to the unique normalized
Hall--Segev--Shpectorov Frobenius form `B = AxialAlgebra.jordanFrobeniusForm hAX`, the three
radicals coincide (`R(A) = J(A) = A^\perp`) and `A ⧸ A^\perp` is semisimple. -/
theorem jordanFusionLaw_radicals_eq_and_semisimple {K A : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {η : K} {hη0 : η ≠ 0} {hη1 : η ≠ 1} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K
      (AxialAlgebra.jordanFusionLaw η hη0 hη1).toFusionLaw X)
    {instDec : DecidableEq
      (Quotient (axisEquivSetoid K
        (quotientAxes
          (frobeniusRadicalIdeal (AxialAlgebra.isFrobeniusForm_jordanFrobeniusForm hAX)) X)))} :
    let hB := AxialAlgebra.isFrobeniusForm_jordanFrobeniusForm hAX
    axialRadical K X = NonAssocAlgebra.jacobsonRadical K A ∧
      NonAssocAlgebra.jacobsonRadical K A = frobeniusRadicalIdeal hB ∧
      ((∀ ⦃c c' : Quotient (axisEquivSetoid K (quotientAxes (frobeniusRadicalIdeal hB) X))⦄,
          c ≠ c' → ∀ ⦃x y : A ⧸ frobeniusRadicalIdeal hB⦄,
            x ∈ blockOfClass K (quotientAxes (frobeniusRadicalIdeal hB) X) c →
            y ∈ blockOfClass K (quotientAxes (frobeniusRadicalIdeal hB) X) c' → x * y = 0) ∧
        (∀ c : Quotient (axisEquivSetoid K (quotientAxes (frobeniusRadicalIdeal hB) X)),
          AxialAlgebra.IsPrimitiveAxialAlgebra K
            (AxialAlgebra.jordanFusionLaw η hη0 hη1).toFusionLaw
            {x : ↥(blockOfClass K (quotientAxes (frobeniusRadicalIdeal hB) X) c) |
              ∃ hx : (x : A ⧸ frobeniusRadicalIdeal hB) ∈
                quotientAxes (frobeniusRadicalIdeal hB) X,
              Quotient.mk
                (axisEquivSetoid K (quotientAxes (frobeniusRadicalIdeal hB) X))
                ⟨(x : A ⧸ frobeniusRadicalIdeal hB), hx⟩ = c} ∧
          NonAssocAlgebra.IsSimple K
            ↥(blockOfClass K (quotientAxes (frobeniusRadicalIdeal hB) X) c)) ∧
        DirectSum.IsInternal
          (fun c : Quotient (axisEquivSetoid K (quotientAxes (frobeniusRadicalIdeal hB) X)) ↦
            (blockOfClass K (quotientAxes (frobeniusRadicalIdeal hB) X) c).toSubmodule)) := by
  intro hB
  have hns : ∀ a ∈ X, AxialAlgebra.jordanFrobeniusForm hAX a a ≠ 0 := fun a ha ↦ by
    rw [AxialAlgebra.jordanFrobeniusForm_self_eq_one_of_mem hAX ha]
    exact one_ne_zero
  obtain ⟨hRJ, hJB⟩ := axialRadical_eq_jacobsonRadical_eq_frobeniusRadicalIdeal hAX hB hns
  exact ⟨hRJ, hJB, semisimple_quotient_frobeniusRadical hAX hB⟩

/-- **Corollary 7.4**: every Majorana algebra `(A, X, B)` is semisimple as an internal direct sum
of simple Majorana block ideals. -/
theorem isMajoranaAlgebra_semisimple {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] {X : Set A} {B : LinearMap.BilinForm ℝ A}
    (hM : AxialAlgebra.IsMajoranaAlgebra X B)
    {instDec : DecidableEq (Quotient (axisEquivSetoid ℝ X))} :
    (∀ c : Quotient (axisEquivSetoid ℝ X),
      NonAssocAlgebra.IsSimple ℝ ↥(blockOfClass ℝ X c) ∧
      AxialAlgebra.IsMajoranaAlgebra
        {x : ↥(blockOfClass ℝ X c) | (x : A) ∈ X}
        (restrictBilinForm (blockOfClass ℝ X c) B)) ∧
    DirectSum.IsInternal
      (fun c : Quotient (axisEquivSetoid ℝ X) ↦ (blockOfClass ℝ X c).toSubmodule) := by
  have hAX : AxialAlgebra.IsPrimitiveAxialAlgebra ℝ AxialAlgebra.majoranaFusionLaw.toFusionLaw X :=
    AxialAlgebra.isPrimitiveAxialAlgebra_iff.mpr
      ⟨fun _ ha ↦ hM.isPrimitiveAxis ha, hM.adjoin_eq_top⟩
  refine ⟨fun c ↦ ?_,
    isInternal_blockOfClass_of_frobeniusRadical_eq_bot hAX hM.isFrobeniusForm
      hM.frobeniusRadical_eq_bot⟩
  refine ⟨isSimple_blockOfClass_of_frobeniusRadical_eq_bot hAX hM.isFrobeniusForm
      hM.frobeniusRadical_eq_bot c, ?_⟩
  have hblockAX := isPrimitiveAxialAlgebra_blockOfClass_of_frobeniusRadical_eq_bot hAX
    hM.isFrobeniusForm hM.frobeniusRadical_eq_bot c
  exact isMajoranaAlgebra_ideal_subtype hM hblockAX.adjoin_eq_top

end JordanAndMajoranaCorollaries

/-! ### 4. Non-annihilation graph $\Delta$ and structural equivalences (Section 9) -/

section NonAnnihilationGraphDef
variable {A : Type*} [NonUnitalNonAssocCommRing A]

/-- **Definition 9.4**: the non-annihilation simple graph $\Delta$ on `X : Set A`, in which
distinct vertices `a, b ∈ X` are adjacent if and only if `(a : A) * (b : A) ≠ 0`. -/
def nonAnnihilationGraph (X : Set A) : SimpleGraph X where
  Adj (a b : X) := (a : A) ≠ (b : A) ∧ (a : A) * (b : A) ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [mul_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unfolding characterization of `Papers.arxiv_2602_11984.nonAnnihilationGraph`. -/
theorem nonAnnihilationGraph_def (X : Set A) :
    nonAnnihilationGraph X =
      { Adj := fun a b ↦ (a : A) ≠ (b : A) ∧ (a : A) * (b : A) ≠ 0
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [mul_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp, grind =] theorem nonAnnihilationGraph_adj_iff {X : Set A} {a b : X} :
    (nonAnnihilationGraph X).Adj a b ↔ (a : A) ≠ (b : A) ∧ (a : A) * (b : A) ≠ 0 := by rfl

end NonAnnihilationGraphDef

section Section9Equivalences
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A]

/-- In any internal direct sum `A = ⨁ j, I j` of two-sided ideals, axes lying in distinct
summands `I j₁` and `I j₂` (`j₁ ≠ j₂`) annihilate one another and are not adjacent in
`nonAnnihilationGraph`. -/
theorem nonAnnihilationGraph_not_adj_of_isInternal {J : Type*} [DecidableEq J]
    {I : J → NonAssocAlgebra.Ideal K A}
    (hI : DirectSum.IsInternal fun j ↦ (I j).toSubmodule)
    {X : Set A} {j₁ j₂ : J} (hj : j₁ ≠ j₂) {a b : X}
    (ha : (a : A) ∈ I j₁) (hb : (b : A) ∈ I j₂) :
    ¬ (nonAnnihilationGraph X).Adj a b := fun hadj ↦
  hadj.2 (NonAssocAlgebra.OrthogonalSum.mul_eq_zero_of_isInternal_of_ne hI hj ha hb)

section Section9Axial
variable [SMulCommClass K A A]

private lemma squareSubmodule_eq_top_of_isSimple {K S : Type*} [CommSemiring K]
    [NonUnitalNonAssocSemiring S] [Module K S] (hS : NonAssocAlgebra.IsSimple K S) :
    NonAssocAlgebra.squareSubmodule K S = ⊤ := by
  have hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K (NonAssocAlgebra.squareSubmodule K S) :=
    NonAssocAlgebra.lowerPower_two K S ▸
      NonAssocAlgebra.isTwoSidedIdealSubmodule_lowerPower K S 2
  have hS' := (NonAssocAlgebra.isSimple_iff K S).mp hS
  refine (hS'.2 _ hI).resolve_left fun hbot ↦ ?_
  obtain ⟨x, y, hxy⟩ := (NonAssocAlgebra.isNonZeroMul_iff S).mp hS'.1
  exact hxy ((Submodule.mem_bot K).mp (hbot ▸ NonAssocAlgebra.mul_mem_squareSubmodule x y))

/-- Section 9 Frobenius-form factor equivalence (`Radical.tex`, lines 815--818): a primitive
$\mathcal{F}$-axial algebra `(A, X)` admits a nonzero Frobenius form if and only if at least one
simple block ideal `blockOfClass K (quotientAxes (NonAssocAlgebra.jacobsonRadical K A) X) c` of
`A ⧸ NonAssocAlgebra.jacobsonRadical K A` admits a nonzero Frobenius form. -/
theorem exists_nonzero_frobeniusForm_iff_exists_block_nonzero_frobeniusForm
    {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) :
    (∃ B : LinearMap.BilinForm K A, AxialAlgebra.IsFrobeniusForm B ∧ B ≠ 0) ↔
      ∃ c : Quotient
          (axisEquivSetoid K (quotientAxes (NonAssocAlgebra.jacobsonRadical K A) X)),
        ∃ Bc : LinearMap.BilinForm K
            ↥(blockOfClass K (quotientAxes (NonAssocAlgebra.jacobsonRadical K A) X) c),
          AxialAlgebra.IsFrobeniusForm Bc ∧ Bc ≠ 0 := by
  set J := NonAssocAlgebra.jacobsonRadical K A
  set Xbar := quotientAxes J X
  set I := blockOfClass K Xbar
  constructor
  · rintro ⟨B, hB, hBne⟩
    have hle : J.toSubmodule ≤ AxialAlgebra.frobeniusRadical B :=
      (NonAssocAlgebra.Ideal.toSubmodule_le_toSubmodule.mpr
        (jacobsonRadical_le_frobeniusRadicalIdeal hAX hB)).trans
        (toSubmodule_frobeniusRadicalIdeal hB).le
    set Bbar := frobeniusQuotientForm J hB hle
    have hBbar : AxialAlgebra.IsFrobeniusForm Bbar :=
      isFrobeniusForm_frobeniusQuotientForm J hB hle
    have hBbar_ne : Bbar ≠ 0 := (frobeniusQuotientForm_ne_zero_iff J hB hle).mpr hBne
    have hAXbar : AxialAlgebra.IsPrimitiveAxialAlgebra K F Xbar :=
      isPrimitiveAxialAlgebra_quotient hAX J
    by_contra hno
    push Not at hno
    have hrestrict : ∀ c, restrictBilinForm (I c) Bbar = 0 := fun c ↦
      hno c (restrictBilinForm (I c) Bbar) (isFrobeniusForm_restrictBilinForm (I c) hBbar)
    have hblock_zero : ∀ c₁ c₂, ∀ u ∈ I c₁, ∀ v ∈ I c₂, Bbar u v = 0 := by
      intro c₁ c₂ u hu v hv
      have hsq : NonAssocAlgebra.squareSubmodule K ↥(I c₁) = ⊤ :=
        squareSubmodule_eq_top_of_isSimple (isSimple_quotient_jacobsonRadical_block hAX c₁)
      have hu_mem : (⟨u, hu⟩ : ↥(I c₁)) ∈
          Submodule.span K {z : ↥(I c₁) | ∃ x y : ↥(I c₁), z = x * y} := by
        have hmem : (⟨u, hu⟩ : ↥(I c₁)) ∈ NonAssocAlgebra.squareSubmodule K ↥(I c₁) :=
          hsq ▸ Submodule.mem_top
        rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_def] at hmem
        simpa only [Submodule.mem_top, true_and] using hmem
      refine Submodule.span_induction (p := fun w _ ↦ Bbar (w.1 : A ⧸ J) v = 0)
        ?_ (by simp only [ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply])
        (fun _ _ _ _ h₁ h₂ ↦ by
          simp only [AddMemClass.coe_add, map_add, LinearMap.add_apply, h₁, h₂, add_zero])
        (fun r _ _ h₁ ↦ by
          simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, h₁, smul_zero]) hu_mem
      rintro _ ⟨x, y, rfl⟩
      change Bbar ((x : A ⧸ J) * (y : A ⧸ J)) v = 0
      by_cases hc : c₁ = c₂
      · subst hc
        have h0 := LinearMap.BilinForm.ext_iff.mp (hrestrict c₁) (x * y) ⟨v, hv⟩
        simpa only [restrictBilinForm_apply, MulMemClass.coe_mul, LinearMap.zero_apply] using h0
      · rw [hBbar.mul_left (x : A ⧸ J) (y : A ⧸ J) v,
          mul_eq_zero_of_mem_blockOfClass_of_jacobsonRadical_eq_bot
            hAXbar NonAssocAlgebra.jacobsonRadical_quotient_eq_bot hc y.2 hv,
          map_zero]
    have htop : (⨆ c, (I c).toSubmodule) = ⊤ := by
      simpa only [← NonAssocAlgebra.Ideal.toSubmodule_iSup, NonAssocAlgebra.Ideal.toSubmodule_top]
        using congrArg NonAssocAlgebra.Ideal.toSubmodule
          (biSup_blockOfClass_eq_top hAXbar.isAxialAlgebra)
    have hBbar0 : Bbar = 0 := by
      refine LinearMap.BilinForm.ext fun u v ↦ ?_
      simp only [LinearMap.zero_apply]
      have hu_sup : u ∈ ⨆ c, (I c).toSubmodule := htop ▸ Submodule.mem_top
      have hv_sup : v ∈ ⨆ c, (I c).toSubmodule := htop ▸ Submodule.mem_top
      refine Submodule.iSup_induction (fun c ↦ (I c).toSubmodule)
        (motive := fun u' ↦ Bbar u' v = 0) hu_sup ?_ (by simp)
        fun u₁ u₂ h₁ h₂ ↦ by simp [h₁, h₂]
      intro c₁ u' hu'
      refine Submodule.iSup_induction (fun c ↦ (I c).toSubmodule)
        (motive := fun v' ↦ Bbar u' v' = 0) hv_sup ?_ (by simp)
        fun v₁ v₂ h₁ h₂ ↦ by simp [h₁, h₂]
      intro c₂ v' hv'
      exact hblock_zero c₁ c₂ u' hu' v' hv'
    exact hBbar_ne hBbar0
  · rintro ⟨c, Bc, hBc, hBc_ne⟩
    classical
    have hInt := isInternal_quotient_jacobsonRadical_block (instDec := inferInstance) hAX
    let ψ : A →ₙₐ[K] ↥(I c) :=
      ((NonAssocAlgebra.OrthogonalSum.eval K c).comp
        (NonAssocAlgebra.OrthogonalSum.internalEquiv hInt).symm.toNonUnitalAlgHom).comp J.mkQ
    have hψ_surj : Function.Surjective ψ := fun z ↦ by
      obtain ⟨x, hx⟩ := J.mkQ_surjective
        (NonAssocAlgebra.OrthogonalSum.internalEquiv hInt
          (NonAssocAlgebra.OrthogonalSum.single K c z))
      refine ⟨x, ?_⟩
      change NonAssocAlgebra.OrthogonalSum.eval K c
        ((NonAssocAlgebra.OrthogonalSum.internalEquiv hInt).symm (J.mkQ x)) = z
      rw [hx, NonUnitalAlgEquiv.symm_apply_apply]
      exact DFinsupp.single_eq_same
    let B : LinearMap.BilinForm K A :=
      Bc.compl₁₂ (NonAssocAlgebra.Ideal.homToLinearMap ψ)
        (NonAssocAlgebra.Ideal.homToLinearMap ψ)
    refine ⟨B, AxialAlgebra.isFrobeniusForm_iff.mpr
      ⟨⟨fun x y ↦ hBc.isSymm.eq (ψ x) (ψ y)⟩, fun x y z ↦ ?_⟩, fun hB0 ↦ hBc_ne ?_⟩
    · change Bc (ψ (x * y)) (ψ z) = Bc (ψ x) (ψ (y * z))
      rw [map_mul ψ, map_mul ψ]
      exact hBc.mul_left (ψ x) (ψ y) (ψ z)
    · refine LinearMap.BilinForm.ext fun u v ↦ ?_
      obtain ⟨x, rfl⟩ := hψ_surj u
      obtain ⟨y, rfl⟩ := hψ_surj v
      have hxy := LinearMap.BilinForm.ext_iff.mp hB0 x y
      simpa only [B, LinearMap.compl₁₂_apply,
        NonAssocAlgebra.Ideal.homToLinearMap_apply, LinearMap.zero_apply] using hxy

/-- Equivalence noted in Section 9 (lines 809--811): in a primitive $\mathcal{F}$-axial algebra
`(A, X)`, `axialRadical K X = jacobsonRadical K A` holds if and only if `jacobsonRadical K A`
contains no generating axes from `X`. -/
theorem axialRadical_eq_jacobsonRadical_iff_disjoint {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X) :
    axialRadical K X = NonAssocAlgebra.jacobsonRadical K A ↔
      Disjoint (NonAssocAlgebra.jacobsonRadical K A : Set A) X :=
  ⟨fun hEq ↦ hEq ▸ disjoint_axialRadical fun _ ha ↦ hAX.isPrimitiveAxis ha,
    fun hdisj ↦ le_antisymm (axialRadical_le_jacobsonRadical hAX)
      ((le_axialRadical_iff fun _ ha ↦ hAX.isPrimitiveAxis ha).mpr hdisj)⟩

/-- When a primitive $\mathcal{F}$-axial algebra `(A, X)` admits a Frobenius form `B` with trivial
radical (`frobeniusRadical B = ⊥`), `A` is indecomposable if and only if `A` is simple. -/
theorem isIndecomposable_iff_isSimple_of_frobeniusRadical_eq_bot {F : AxialAlgebra.FusionLaw K}
    {X : Set A} (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X)
    {B : LinearMap.BilinForm K A} (hB : AxialAlgebra.IsFrobeniusForm B)
    (hnd : AxialAlgebra.frobeniusRadical B = ⊥) :
    NonAssocAlgebra.IsIndecomposable K A ↔ NonAssocAlgebra.IsSimple K A := by
  refine ⟨fun hind ↦ ?_, fun hS ↦ ?_⟩
  · obtain ⟨a, haX, hblock⟩ := exists_axialBlock_eq_top_of_isIndecomposable hAX.isAxialAlgebra hind
    let c₀ : Quotient (axisEquivSetoid K X) := Quotient.mk (axisEquivSetoid K X) ⟨a, haX⟩
    have hc₀ : blockOfClass K X c₀ = ⊤ := by rwa [blockOfClass_mk]
    have hS_block : NonAssocAlgebra.IsSimple K ↥(blockOfClass K X c₀) :=
      isSimple_blockOfClass_of_frobeniusRadical_eq_bot hAX hB hnd c₀
    let _ : IsScalarTower K A A := isScalarTower_of_comm
    let e : A ≃ₙₐ[K] ↥(blockOfClass K X c₀) :=
      { toFun := fun u ↦ ⟨u, hc₀ ▸ NonAssocAlgebra.Ideal.mem_top u⟩
        invFun := fun u ↦ (u : A)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact (NonAssocAlgebra.isSimple_congr e).mpr hS_block
  · rw [NonAssocAlgebra.isIndecomposable_iff]
    intro hsum
    obtain ⟨x, y, hxy⟩ := (NonAssocAlgebra.isNonZeroMul_iff A).mp hS.1
    let _ : Nontrivial A := ⟨⟨x * y, 0, hxy⟩⟩
    obtain ⟨a, haX⟩ := exists_mem_of_isAxialAlgebra_of_nontrivial' (K := K) hAX.isAxialAlgebra
    have ha := hAX.isPrimitiveAxis haX
    obtain ⟨I, haI⟩ := exists_mem_of_iSup_eq_top ha hsum
    obtain ⟨hlt, haI'⟩ := (mem_iSup_ideal_iff_of_isPrimitiveAxis ha _).mp haI
    rcases ((NonAssocAlgebra.isSimple_iff K A).mp hS).2 I.toSubmodule
      I.isTwoSidedIdealSubmodule_toSubmodule with hbot | htop
    · exact ha.ne_zero
        ((Submodule.mem_bot K).mp (hbot ▸ NonAssocAlgebra.Ideal.mem_toSubmodule.mpr haI'))
    · exact hlt.ne (NonAssocAlgebra.Ideal.toSubmodule_injective
        (htop.trans NonAssocAlgebra.Ideal.toSubmodule_top.symm))

/-- Section 9 non-annihilation graph reachability containment (`Radical.tex`, lines 850--851):
in any internal direct sum `A = ⨁ j, I j` of two-sided ideals, any two generating axes `a, b ∈ X`
reachable from one another in `nonAnnihilationGraph X` belong to a common summand `I j`. -/
theorem exists_mem_of_reachable_nonAnnihilationGraph {J : Type*} [DecidableEq J]
    {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X)
    {I : J → NonAssocAlgebra.Ideal K A}
    (hI : DirectSum.IsInternal fun j ↦ (I j).toSubmodule)
    {a b : X} (hreach : (nonAnnihilationGraph X).Reachable a b) :
    ∃ j : J, (a : A) ∈ I j ∧ (b : A) ∈ I j := by
  have htop : (⨆ j, I j) = ⊤ := NonAssocAlgebra.Ideal.toSubmodule_injective (by
    rw [NonAssocAlgebra.Ideal.toSubmodule_iSup, NonAssocAlgebra.Ideal.toSubmodule_top]
    exact hI.submodule_iSup_eq_top)
  have hadj_mem : ∀ {j : J} {u v : X}, (nonAnnihilationGraph X).Adj u v →
      (u : A) ∈ I j → (v : A) ∈ I j := fun {j u v} hadj hu ↦ by
    obtain ⟨j', hv⟩ := exists_mem_of_iSup_eq_top (hAX.isPrimitiveAxis v.2) htop
    by_cases hj : j = j'
    · exact hj ▸ hv
    · exact (nonAnnihilationGraph_not_adj_of_isInternal hI hj hu hv hadj).elim
  obtain ⟨j₀, ha_mem⟩ := exists_mem_of_iSup_eq_top (hAX.isPrimitiveAxis a.2) htop
  obtain ⟨w⟩ := hreach
  have hwalk : ∀ {u v : X}, (nonAnnihilationGraph X).Walk u v →
      (u : A) ∈ I j₀ → (v : A) ∈ I j₀ := by
    intro u v w'
    induction w' with
    | nil => exact id
    | cons hadj _ ih => exact fun hu ↦ ih (hadj_mem hadj hu)
  exact ⟨j₀, ha_mem, hwalk w ha_mem⟩

/-- Every connected component of `nonAnnihilationGraph X` is contained within a single summand
`I j` of any internal direct sum decomposition `A = ⨁ j, I j` of two-sided ideals. -/
theorem exists_mem_of_connectedComponent_nonAnnihilationGraph {J : Type*} [DecidableEq J]
    {F : AxialAlgebra.FusionLaw K} {X : Set A}
    (hAX : AxialAlgebra.IsPrimitiveAxialAlgebra K F X)
    {I : J → NonAssocAlgebra.Ideal K A}
    (hI : DirectSum.IsInternal fun j ↦ (I j).toSubmodule)
    {a b : X}
    (hcomp : (nonAnnihilationGraph X).connectedComponentMk a =
      (nonAnnihilationGraph X).connectedComponentMk b) :
    ∃ j : J, (a : A) ∈ I j ∧ (b : A) ∈ I j :=
  exists_mem_of_reachable_nonAnnihilationGraph hAX hI
    (SimpleGraph.ConnectedComponent.eq.mp hcomp)

end Section9Axial

end Section9Equivalences

/-- Equivalence noted in Section 9 (lines 855--856): a Majorana algebra is indecomposable if and
only if it is simple. -/
theorem isIndecomposable_iff_isSimple_of_isMajoranaAlgebra {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    {X : Set A} {B : LinearMap.BilinForm ℝ A} (hM : AxialAlgebra.IsMajoranaAlgebra X B) :
    NonAssocAlgebra.IsIndecomposable ℝ A ↔ NonAssocAlgebra.IsSimple ℝ A :=
  isIndecomposable_iff_isSimple_of_frobeniusRadical_eq_bot
    (AxialAlgebra.isPrimitiveAxialAlgebra_iff.mpr
      ⟨fun _ ha ↦ hM.isPrimitiveAxis ha, hM.adjoin_eq_top⟩)
    hM.isFrobeniusForm hM.frobeniusRadical_eq_bot

/-! ### 5. Non-degenerate intended-domain witnesses -/

namespace Ryba2D

/-- Intended-domain witness on `Ryba2D`: with respect to `Ryba2D.frobeniusForm`, the axial,
Jacobson, and Frobenius radicals coincide and vanish (`R(A) = J(A) = A^\perp = ⊥`), and
`Ryba2D ⧸ A^\perp` is simple. -/
theorem radicals_eq_bot_and_isSimple_quotient :
    axialRadical ℚ axes = ⊥ ∧
      NonAssocAlgebra.jacobsonRadical ℚ Ryba2D = ⊥ ∧
      frobeniusRadicalIdeal isFrobeniusForm = ⊥ ∧
      NonAssocAlgebra.IsSimple ℚ (Ryba2D ⧸ frobeniusRadicalIdeal isFrobeniusForm) := by
  have hns : ∀ a ∈ axes, frobeniusForm a a ≠ 0 := by
    rintro a (rfl | rfl) <;> rw [frobeniusForm_apply] <;>
      simp only [a0_x, a0_y, a1_x, a1_y] <;> norm_num
  obtain ⟨hRJ, hJB⟩ :=
    axialRadical_eq_jacobsonRadical_eq_frobeniusRadicalIdeal isPrimitiveAxialAlgebra
      isFrobeniusForm hns
  have hBbot : frobeniusRadicalIdeal isFrobeniusForm = ⊥ :=
    NonAssocAlgebra.Ideal.toSubmodule_injective (by
      rw [toSubmodule_frobeniusRadicalIdeal, frobeniusRadical_eq_bot,
        NonAssocAlgebra.Ideal.toSubmodule_bot])
  refine ⟨hRJ.trans (hJB.trans hBbot), hJB.trans hBbot, hBbot,
    isSimple_quotient_frobeniusRadical isPrimitiveAxialAlgebra
      (Or.inl zero_notMem_rybaFusionLaw) isFrobeniusForm frobeniusForm_ne_zero⟩

/-- Intended-domain witness on `Ryba2D`: the two distinct primitive axes `a0` and `a1` are
adjacent in `nonAnnihilationGraph axes`. -/
theorem nonAnnihilationGraph_adj_a0_a1 :
    (nonAnnihilationGraph axes).Adj ⟨a0, Set.mem_insert a0 {a1}⟩
      ⟨a1, Set.mem_insert_of_mem a0 (Set.mem_singleton a1)⟩ := by
  rw [nonAnnihilationGraph_adj_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hx := congrArg x h
    rw [a0_x, a1_x] at hx
    norm_num at hx
  · have hx := congrArg x h
    rw [mul_x, a0_x, a0_y, a1_x, a1_y] at hx
    norm_num at hx

end Ryba2D

/-- Intended-domain witness for Corollary 7.3 on the 3-dimensional Matsuo algebra
`AxialAlgebra.Matsuo3C ℚ (1 / 4 : ℚ)` of Jordan type `1 / 4`: the axial, Jacobson, and
Frobenius radicals coincide and vanish (`R(A) = J(A) = A^\perp = ⊥`). -/
theorem matsuo3C_jordanFusionLaw_radicals_eq :
    let hη0 : (1 / 4 : ℚ) ≠ 0 := by norm_num
    let hη1 : (1 / 4 : ℚ) ≠ 1 := by norm_num
    let hAX := AxialAlgebra.Matsuo3C.isPrimitiveAxialAlgebra (K := ℚ) hη0 hη1
    let hB := AxialAlgebra.isFrobeniusForm_jordanFrobeniusForm hAX
    axialRadical ℚ
        ({AxialAlgebra.Matsuo3C.a0, AxialAlgebra.Matsuo3C.a1,
          AxialAlgebra.Matsuo3C.a2} : Set (AxialAlgebra.Matsuo3C ℚ (1 / 4 : ℚ))) =
      NonAssocAlgebra.jacobsonRadical ℚ (AxialAlgebra.Matsuo3C ℚ (1 / 4 : ℚ)) ∧
    NonAssocAlgebra.jacobsonRadical ℚ (AxialAlgebra.Matsuo3C ℚ (1 / 4 : ℚ)) =
      frobeniusRadicalIdeal hB ∧
    frobeniusRadicalIdeal hB = ⊥ := by
  classical
  intro hη0 hη1 hAX hB
  obtain ⟨hRJ, hJB, -⟩ :=
    jordanFusionLaw_radicals_eq_and_semisimple (instDec := Classical.decEq _) hAX
  refine ⟨hRJ, hJB, (frobeniusRadicalIdeal_eq_bot_iff hB).mpr ?_⟩
  rw [AxialAlgebra.Matsuo3C.jordanFrobeniusForm_eq_frobeniusForm hη0 hη1]
  exact (AxialAlgebra.Matsuo3C.nondegenerate_frobeniusForm_iff (K := ℚ)
    (η := (1 / 4 : ℚ))).mpr ⟨by norm_num, by norm_num⟩

/-- Intended-domain witness for Corollary 7.4 and Section 9 on the Sakuma `2A` Majorana algebra
`AxialAlgebra.Matsuo3C ℝ (1 / 4 : ℝ)`: it decomposes as an internal direct sum of simple
Majorana block ideals and is indecomposable (being simple). -/
theorem matsuo3C_majorana_semisimple :
    let _ := Classical.decEq
      (Quotient (axisEquivSetoid ℝ
        ({AxialAlgebra.Matsuo3C.a0, AxialAlgebra.Matsuo3C.a1,
          AxialAlgebra.Matsuo3C.a2} : Set (AxialAlgebra.Matsuo3C ℝ (1 / 4 : ℝ)))))
    let X : Set (AxialAlgebra.Matsuo3C ℝ (1 / 4 : ℝ)) :=
      {AxialAlgebra.Matsuo3C.a0, AxialAlgebra.Matsuo3C.a1, AxialAlgebra.Matsuo3C.a2}
    ((∀ c : Quotient (axisEquivSetoid ℝ X),
      NonAssocAlgebra.IsSimple ℝ ↥(blockOfClass ℝ X c) ∧
      AxialAlgebra.IsMajoranaAlgebra
        {x : ↥(blockOfClass ℝ X c) | (x : AxialAlgebra.Matsuo3C ℝ (1 / 4 : ℝ)) ∈ X}
        (restrictBilinForm (blockOfClass ℝ X c) AxialAlgebra.Matsuo3C.frobeniusForm)) ∧
    DirectSum.IsInternal
      (fun c : Quotient (axisEquivSetoid ℝ X) ↦ (blockOfClass ℝ X c).toSubmodule)) ∧
    NonAssocAlgebra.IsIndecomposable ℝ (AxialAlgebra.Matsuo3C ℝ (1 / 4 : ℝ)) :=
  ⟨isMajoranaAlgebra_semisimple (instDec := Classical.decEq _)
      AxialAlgebra.Matsuo3C.isMajoranaAlgebra_one_fourth,
    (isIndecomposable_iff_isSimple_of_isMajoranaAlgebra
      AxialAlgebra.Matsuo3C.isMajoranaAlgebra_one_fourth).mpr
      AxialAlgebra.Matsuo3C.isSimple_one_fourth⟩

end Papers.arxiv_2602_11984
