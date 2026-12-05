module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lesniewski, "Consistent histories
   and the ultrametric on infinite tensor products", arXiv:2609.37375 (v1),
   https://arxiv.org/abs/2609.37375. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37375.Basic
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic

/-!
# Universe-Polymorphic Iterated Register Tensor Products and Single-Site Operators

This module constructs the finite-$N$ cumulative register Hilbert tensor product spaces
$\bigotimes_{m < N} \mathcal{H}_{\mathrm{reg}}$ shared by the repeated registration collision model
(Section 2), the von Neumann infinite tensor product construction (Section 4), and Helstrom optimal
record discrimination (Section 6) in Andrew Lesniewski, *"Consistent histories and the ultrametric
on infinite tensor products of Hilbert spaces"* (`arXiv:2609.37375v1`).

## Main declarations

* `EmptyRegister`, `emptyUnit`: universe-polymorphic one-dimensional empty register line
  $\mathbb{C}$ serving as the $N = 0$ base of the iterated tensor product.
* `IteratedRegister H N`: the $N$-step cumulative register tensor product space
  $\bigotimes_{m < N} \mathcal{H}_{\mathrm{reg}}$.
* `iteratedVec`, `iteratedRecordVec`, `inner_iteratedVec`, `norm_iteratedVec`: product vectors
  $\bigotimes_{m < N} v_m$ and cumulative record vectors
  $R_N(\boldsymbol{\Omega}) = \bigotimes_{m < N} r(\Omega_m)$.
* `BranchStructure.branchVec`, `inner_branchVec`: branch vectors
  $\Psi_{\boldsymbol{\Omega}, N} = c_{\boldsymbol{\Omega}, N} R_N(\boldsymbol{\Omega})$ and the
  Gell-Mann--Hartle inner product identity
  $\langle \Psi_{\boldsymbol{\Theta}, N}, \Psi_{\boldsymbol{\Omega}, N}\rangle =
  \mathcal{D}_N(\boldsymbol{\Omega}, \boldsymbol{\Theta})$ (Definition 2.3).
* `iteratedSiteOp`: bounded single-site operator action $B_{(m)}^{(N)}$ on `IteratedRegister H N`,
  together with norm bounds, multiplicativity, linearity, commutativity at distinct sites, and
  adjoint compatibility.

## Source correspondence

* Section 2, Definition 2.3 (`\label{def:branch}`, Equations `\eqref{eq:branch-vec}`--
  `\eqref{eq:offdiag}`) and Definition 2.4.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_37375

open scoped Real ComplexInnerProductSpace BigOperators TensorProduct

universe u

/-- The one-dimensional empty register line $\mathbb{C}$ in universe `u`, serving as the
$N = 0$ base of the iterated register tensor product. -/
structure EmptyRegister : Type u where
  /-- Lifted complex amplitude. -/
  val : ULift.{u, 0} ℂ

namespace EmptyRegister

/-- Extract the underlying complex scalar of an element of `EmptyRegister`. -/
def toComplex (x : EmptyRegister.{u}) : ℂ := x.val.down

/-- Lift a complex scalar into `EmptyRegister`. -/
def ofComplex (z : ℂ) : EmptyRegister.{u} := ⟨⟨z⟩⟩

@[ext]
theorem ext {x y : EmptyRegister.{u}} (h : x.toComplex = y.toComplex) : x = y := by
  rcases x with ⟨⟨a⟩⟩
  rcases y with ⟨⟨b⟩⟩
  cases h
  rfl

@[simp] theorem toComplex_ofComplex (z : ℂ) : (ofComplex.{u} z).toComplex = z := rfl
@[simp] theorem ofComplex_toComplex (x : EmptyRegister.{u}) : ofComplex x.toComplex = x := rfl

instance : Add EmptyRegister.{u} := ⟨fun x y => ofComplex (x.toComplex + y.toComplex)⟩
instance : Zero EmptyRegister.{u} := ⟨ofComplex 0⟩
instance : Neg EmptyRegister.{u} := ⟨fun x => ofComplex (-x.toComplex)⟩
instance : Sub EmptyRegister.{u} := ⟨fun x y => ofComplex (x.toComplex - y.toComplex)⟩
instance : SMul ℂ EmptyRegister.{u} := ⟨fun c x => ofComplex (c * x.toComplex)⟩
instance : SMul ℝ EmptyRegister.{u} := ⟨fun r x => ofComplex ((r : ℂ) * x.toComplex)⟩

@[simp] theorem toComplex_add (x y : EmptyRegister.{u}) :
    (x + y).toComplex = x.toComplex + y.toComplex := rfl
@[simp] theorem toComplex_zero : (0 : EmptyRegister.{u}).toComplex = 0 := rfl
@[simp] theorem toComplex_neg (x : EmptyRegister.{u}) : (-x).toComplex = -x.toComplex := rfl
@[simp] theorem toComplex_sub (x y : EmptyRegister.{u}) :
    (x - y).toComplex = x.toComplex - y.toComplex := rfl
@[simp] theorem toComplex_smul (c : ℂ) (x : EmptyRegister.{u}) :
    (c • x).toComplex = c * x.toComplex := rfl
@[simp] theorem toComplex_rsmul (r : ℝ) (x : EmptyRegister.{u}) :
    (r • x).toComplex = (r : ℂ) * x.toComplex := rfl

instance : AddCommGroup EmptyRegister.{u} where
  add_assoc x y z := by ext; simp [add_assoc]
  zero_add x := by ext; simp
  add_zero x := by ext; simp
  neg_add_cancel x := by ext; simp
  add_comm x y := by ext; simp [add_comm]
  sub_eq_add_neg x y := by ext; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

noncomputable instance : Norm EmptyRegister.{u} := ⟨fun x => ‖x.toComplex‖⟩
noncomputable instance : Inner ℂ EmptyRegister.{u} :=
  ⟨fun x y => inner ℂ x.toComplex y.toComplex⟩

theorem norm_def (x : EmptyRegister.{u}) : ‖x‖ = ‖x.toComplex‖ := rfl
theorem inner_def (x y : EmptyRegister.{u}) :
    ⟪x, y⟫ = inner ℂ x.toComplex y.toComplex := rfl

noncomputable instance : Dist EmptyRegister.{u} := ⟨fun x y => dist x.toComplex y.toComplex⟩

theorem dist_def (x y : EmptyRegister.{u}) : dist x y = dist x.toComplex y.toComplex := rfl

noncomputable instance : NormedAddCommGroup EmptyRegister.{u} where
  dist_self x := dist_self x.toComplex
  dist_comm x y := dist_comm x.toComplex y.toComplex
  dist_triangle x y z := dist_triangle x.toComplex y.toComplex z.toComplex
  dist_eq x y := by
    rw [dist_def, norm_def, toComplex_add, toComplex_neg, ← sub_eq_neg_add,
      dist_comm, dist_eq_norm]
  eq_of_dist_eq_zero {x y} h := by
    ext
    exact eq_of_dist_eq_zero (by simpa [dist_def] using h)

instance : Module ℂ EmptyRegister.{u} where
  one_smul x := by ext; simp
  mul_smul c d x := by ext; simp [mul_assoc]
  smul_zero c := by ext; simp
  smul_add c x y := by ext; simp [mul_add]
  add_smul c d x := by ext; simp [add_mul]
  zero_smul x := by ext; simp

instance : IsScalarTower ℝ ℂ EmptyRegister.{u} where
  smul_assoc r c x := by ext; simp [Complex.real_smul, mul_assoc]

noncomputable instance : InnerProductSpace ℂ EmptyRegister.{u} where
  norm_smul_le c x := by
    rw [norm_def, norm_def, toComplex_smul, norm_mul]
  norm_sq_eq_re_inner x := by
    rw [norm_def, inner_def]
    exact norm_sq_eq_re_inner (𝕜 := ℂ) x.toComplex
  conj_inner_symm x y := by
    rw [inner_def, inner_def]
    exact inner_conj_symm x.toComplex y.toComplex
  add_left x y z := by
    rw [inner_def, inner_def, inner_def, toComplex_add]
    exact inner_add_left x.toComplex y.toComplex z.toComplex
  smul_left x y c := by
    rw [inner_def, inner_def, toComplex_smul]
    exact inner_smul_left x.toComplex y.toComplex c

/-- The canonical linear isometric equivalence identifying `EmptyRegister.{u}` with `ℂ`. -/
noncomputable def toComplexEquiv : EmptyRegister.{u} ≃ₗᵢ[ℂ] ℂ where
  toFun := toComplex
  invFun := ofComplex
  left_inv := ofComplex_toComplex
  right_inv := toComplex_ofComplex
  map_add' := toComplex_add
  map_smul' c x := by simp
  norm_map' _ := rfl

noncomputable instance : CompleteSpace EmptyRegister.{u} :=
  Metric.complete_of_cauchySeq_tendsto fun s hs => by
    have hs' : CauchySeq (fun n => (s n).toComplex) := by
      rw [Metric.cauchySeq_iff] at hs ⊢
      simpa [dist_def] using hs
    rcases cauchySeq_tendsto_of_complete hs' with ⟨z, hz⟩
    refine ⟨ofComplex z, ?_⟩
    rw [Metric.tendsto_atTop] at hz ⊢
    intro ε hε
    rcases hz ε hε with ⟨N, hN⟩
    exact ⟨N, fun n hn => by simpa [dist_def] using hN n hn⟩

end EmptyRegister

/-- The canonical unit vector $1$ of the empty register line `EmptyRegister`. -/
def emptyUnit : EmptyRegister.{u} := EmptyRegister.ofComplex 1

@[simp]
theorem EmptyRegister.toComplex_emptyUnit : (emptyUnit : EmptyRegister.{u}).toComplex = 1 := rfl

@[simp]
theorem norm_emptyUnit : ‖(emptyUnit : EmptyRegister.{u})‖ = 1 := by
  rw [EmptyRegister.norm_def, EmptyRegister.toComplex_emptyUnit, norm_one]

theorem inner_emptyUnit_self : ⟪(emptyUnit : EmptyRegister.{u}), emptyUnit⟫ = 1 := by
  rw [EmptyRegister.inner_def, EmptyRegister.toComplex_emptyUnit]
  simp

section IteratedRegisters

variable {X : Type*} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (H) in
/-- Recursive bundle of the $N$-step cumulative register tensor product Hilbert space
$\bigotimes_{n < N} \mathcal{H}_{\mathrm{reg}}$ together with its normed group and complex inner
product space instances. -/
@[reducible]
noncomputable def iteratedRegisterBundle :
    ℕ → Σ' (E : Type u) (iN : NormedAddCommGroup E),
      @InnerProductSpace ℂ E _ iN.toSeminormedAddCommGroup :=
  Nat.rec
    ⟨EmptyRegister.{u}, inferInstance, inferInstance⟩
    (fun _ prev =>
      let E := prev.1
      let iN : NormedAddCommGroup E := prev.2.1
      let iI : @InnerProductSpace ℂ E _ iN.toSeminormedAddCommGroup := prev.2.2
      ⟨@TensorProduct ℂ _ E H iN.toAddCommGroup.toAddCommMonoid _ iI.toModule _,
       @TensorProduct.instNormedAddCommGroup ℂ E H _ iN iI _ _,
       @TensorProduct.instInnerProductSpace ℂ E H _ iN iI _ _⟩)

variable (H) in
/-- The $N$-step cumulative register tensor product Hilbert space
$\bigotimes_{n < N} \mathcal{H}_{\mathrm{reg}}$, equal to `EmptyRegister` at $N = 0$ and
$\bigl(\bigotimes_{n < N} \mathcal{H}_{\mathrm{reg}}\bigr) \otimes_{\mathbb{C}}
\mathcal{H}_{\mathrm{reg}}$ at step $N + 1$. -/
abbrev IteratedRegister (n : ℕ) : Type u :=
  (iteratedRegisterBundle H n).1

noncomputable instance instNormedAddCommGroupIteratedRegister (n : ℕ) :
    NormedAddCommGroup (IteratedRegister H n) :=
  (iteratedRegisterBundle H n).2.1

noncomputable instance instInnerProductSpaceIteratedRegister (n : ℕ) :
    InnerProductSpace ℂ (IteratedRegister H n) :=
  (iteratedRegisterBundle H n).2.2

/-- The $N$-step tensor product vector $\bigotimes_{m < N} v_m$ in `IteratedRegister H N`
for an arbitrary sequence $v : \mathbb{N} \to \mathcal{H}_{\mathrm{reg}}$. -/
noncomputable def iteratedVec (v : ℕ → H) (N : ℕ) : IteratedRegister H N :=
  Nat.rec (motive := fun n => IteratedRegister H n) emptyUnit (fun n prev => prev ⊗ₜ[ℂ] v n) N

@[simp]
theorem iteratedVec_zero (v : ℕ → H) : iteratedVec v 0 = (emptyUnit : EmptyRegister.{u}) :=
  rfl

@[simp]
theorem iteratedVec_succ (v : ℕ → H) (N : ℕ) :
    iteratedVec v (N + 1) = iteratedVec v N ⊗ₜ[ℂ] v N :=
  rfl

theorem iteratedVec_congr {v w : ℕ → H} {N : ℕ} (h : ∀ m < N, v m = w m) :
    iteratedVec v N = iteratedVec w N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [iteratedVec_succ, iteratedVec_succ, ih (fun m hm => h m (Nat.lt_succ_of_lt hm)),
      h N (Nat.lt_succ_self N)]

/-- The inner product of two $N$-step product vectors factorizes as
$\langle \bigotimes_{m < N} v_m, \bigotimes_{m < N} w_m\rangle =
\prod_{m < N} \langle v_m, w_m\rangle$. -/
theorem inner_iteratedVec (v w : ℕ → H) (N : ℕ) :
    ⟪iteratedVec v N, iteratedVec w N⟫ = ∏ m ∈ Finset.range N, ⟪v m, w m⟫ := by
  induction N with
  | zero =>
    change ⟪(emptyUnit : EmptyRegister.{u}), emptyUnit⟫ = 1
    simp
  | succ N ih =>
    rw [iteratedVec_succ, iteratedVec_succ]
    change ⟪iteratedVec v N ⊗ₜ[ℂ] v N, iteratedVec w N ⊗ₜ[ℂ] w N⟫ = _
    rw [TensorProduct.inner_tmul, ih, Finset.prod_range_succ]

/-- Every $N$-step product of unit vectors has norm $1$. -/
@[simp]
theorem norm_iteratedVec {v : ℕ → H} (hv : ∀ m, ‖v m‖ = 1) (N : ℕ) :
    ‖iteratedVec v N‖ = 1 := by
  induction N with
  | zero => exact norm_emptyUnit
  | succ N ih =>
    rw [iteratedVec_succ]
    change ‖iteratedVec v N ⊗ₜ[ℂ] v N‖ = 1
    rw [TensorProduct.norm_tmul, ih, hv N, mul_one]

/-- The $N$-step product record vector $R_N(\boldsymbol{\Omega}) = \bigotimes_{m < N} r(\Omega_m)$
in `IteratedRegister H N`. -/
noncomputable def iteratedRecordVec (r : RecordFamily X H) (Ω : History X) (N : ℕ) :
    IteratedRegister H N :=
  iteratedVec (fun m => r.vec (Ω m)) N

@[simp]
theorem iteratedRecordVec_zero (r : RecordFamily X H) (Ω : History X) :
    iteratedRecordVec r Ω 0 = (emptyUnit : EmptyRegister.{u}) :=
  rfl

@[simp]
theorem iteratedRecordVec_succ (r : RecordFamily X H) (Ω : History X) (N : ℕ) :
    iteratedRecordVec r Ω (N + 1) =
      (iteratedRecordVec r Ω N) ⊗ₜ[ℂ] (r.vec (Ω N)) :=
  rfl

/-- The inner product of two $N$-step product record vectors factorizes into the product of
per-step record overlaps:
$\langle R_N(\boldsymbol{\Theta}), R_N(\boldsymbol{\Omega})\rangle =
\prod_{m < N} \langle r(\Theta_m), r(\Omega_m)\rangle$. -/
theorem inner_iteratedRecordVec (r : RecordFamily X H) (Θ Ω : History X) (N : ℕ) :
    ⟪iteratedRecordVec r Θ N, iteratedRecordVec r Ω N⟫ =
      ∏ m ∈ Finset.range N, ⟪r.vec (Θ m), r.vec (Ω m)⟫ :=
  inner_iteratedVec _ _ N

/-- Every $N$-step product record vector $R_N(\boldsymbol{\Omega})$ has unit norm. -/
@[simp]
theorem norm_iteratedRecordVec (r : RecordFamily X H) (Ω : History X) (N : ℕ) :
    ‖iteratedRecordVec r Ω N‖ = 1 :=
  norm_iteratedVec (fun m => r.norm_vec (Ω m)) N

/-- The modulus of the inner product of two $N$-step cumulative record vectors equals the
cumulative fidelity $q_N = \prod_{m < N} F_m(\boldsymbol{\Omega}, \boldsymbol{\Theta})$. -/
theorem norm_inner_iteratedRecordVec (r : RecordFamily X H) (Ω Θ : History X) (N : ℕ) :
    ‖⟪iteratedRecordVec r Θ N, iteratedRecordVec r Ω N⟫‖ = r.cumulativeFidelity Ω Θ N := by
  rw [inner_iteratedRecordVec, norm_prod, r.cumulativeFidelity_def]
  refine Finset.prod_congr rfl fun m _ => ?_
  exact pureFidelity_comm (r.vec (Θ m)) (r.vec (Ω m))

/-- The $N$-step branch vector $\Psi_{\boldsymbol{\Omega}, N} = c_{\boldsymbol{\Omega}, N}
R_N(\boldsymbol{\Omega})$ associated with a `BranchStructure`. -/
noncomputable def BranchStructure.branchVec (B : BranchStructure X H) (Ω : History X) (N : ℕ) :
    IteratedRegister H N :=
  B.amplitude Ω N • iteratedRecordVec B.record Ω N

/-- The inner product of branch vectors reproduces the Gell-Mann--Hartle decoherence functional
$\langle \Psi_{\boldsymbol{\Theta}, N}, \Psi_{\boldsymbol{\Omega}, N}\rangle =
\mathcal{D}_N(\boldsymbol{\Omega}, \boldsymbol{\Theta})$. -/
theorem inner_branchVec (B : BranchStructure X H) (Ω Θ : History X) (N : ℕ) :
    ⟪B.branchVec Θ N, B.branchVec Ω N⟫ = B.decoherenceFunctional Ω Θ N := by
  rw [BranchStructure.branchVec, BranchStructure.branchVec, inner_smul_left, inner_smul_right,
    inner_iteratedRecordVec, BranchStructure.decoherenceFunctional_def]
  ring

/-- Isometric embedding $\Psi \mapsto \Psi \otimes v$ appending a unit vector $v \in H$ to an
$N$-step register tensor. -/
noncomputable def iteratedExtendOne {v : H} (hv : ‖v‖ = 1) (N : ℕ) :
    IteratedRegister H N →ₗᵢ[ℂ] IteratedRegister H (N + 1) where
  toLinearMap := (TensorProduct.mk ℂ (IteratedRegister H N) H).flip v
  norm_map' Ψ := by
    change ‖Ψ ⊗ₜ[ℂ] v‖ = ‖Ψ‖
    rw [TensorProduct.norm_tmul, hv, mul_one]

theorem iteratedExtendOne_apply {v : H} (hv : ‖v‖ = 1) (N : ℕ) (Ψ : IteratedRegister H N) :
    iteratedExtendOne hv N Ψ = Ψ ⊗ₜ[ℂ] v :=
  rfl

/-- Action of a single-site operator $B \in \mathcal{B}(\mathcal{H}_{\mathrm{reg}})$ at
register index $m$ on the $N$-step iterated register space `IteratedRegister H N` (acting as $1$
when $N \le m$). -/
noncomputable def iteratedSiteOp (m : ℕ) (B : H →L[ℂ] H) (N : ℕ) :
    IteratedRegister H N →L[ℂ] IteratedRegister H N :=
  Nat.rec (motive := fun n =>
      @ContinuousLinearMap ℂ ℂ _ _ (RingHom.id ℂ)
        (IteratedRegister H n)
        (instNormedAddCommGroupIteratedRegister n).toUniformSpace.toTopologicalSpace
        (instNormedAddCommGroupIteratedRegister n).toAddCommMonoid
        (IteratedRegister H n)
        (instNormedAddCommGroupIteratedRegister n).toUniformSpace.toTopologicalSpace
        (instNormedAddCommGroupIteratedRegister n).toAddCommMonoid
        (instInnerProductSpaceIteratedRegister n).toModule
        (instInnerProductSpaceIteratedRegister n).toModule)
    (1 : IteratedRegister H 0 →L[ℂ] IteratedRegister H 0)
    (fun n prev =>
      if m = n then B.lTensor (IteratedRegister H n)
      else if m < n then prev.rTensor H
      else (1 : IteratedRegister H (n + 1) →L[ℂ] IteratedRegister H (n + 1)))
    N

@[simp]
theorem iteratedSiteOp_zero (m : ℕ) (B : H →L[ℂ] H) :
    iteratedSiteOp m B 0 = 1 :=
  rfl

theorem iteratedSiteOp_succ (m : ℕ) (B : H →L[ℂ] H) (N : ℕ) :
    iteratedSiteOp m B (N + 1) =
      if m = N then B.lTensor (IteratedRegister H N)
      else if m < N then (iteratedSiteOp m B N).rTensor H
      else 1 :=
  rfl

theorem iteratedSiteOp_of_le {m N : ℕ} (B : H →L[ℂ] H) (hNm : N ≤ m) :
    iteratedSiteOp m B N = 1 := by
  cases N with
  | zero => rfl
  | succ N =>
    rw [iteratedSiteOp_succ]
    have h1 : m ≠ N := by omega
    have h2 : ¬ m < N := by omega
    simp [h1, h2]

@[simp]
theorem iteratedSiteOp_succ_self (N : ℕ) (B : H →L[ℂ] H) :
    iteratedSiteOp N B (N + 1) = B.lTensor (IteratedRegister H N) := by
  rw [iteratedSiteOp_succ]
  simp

theorem iteratedSiteOp_succ_of_lt {m N : ℕ} (hm : m < N) (B : H →L[ℂ] H) :
    iteratedSiteOp m B (N + 1) = (iteratedSiteOp m B N).rTensor H := by
  rw [iteratedSiteOp_succ]
  have hne : m ≠ N := Nat.ne_of_lt hm
  simp [hne, hm]

/-- Norm bound on `iteratedSiteOp`: for $m < N$, $\|B_{(m)}^{(N)}\| \le \|B\|$. -/
theorem norm_iteratedSiteOp_le {m N : ℕ} (hm : m < N) (B : H →L[ℂ] H) :
    ‖iteratedSiteOp m B N‖ ≤ ‖B‖ := by
  induction N with
  | zero => exact (Nat.not_lt_zero m hm).elim
  | succ N ih =>
    by_cases hEq : m = N
    · subst hEq
      rw [iteratedSiteOp_succ_self]
      exact ContinuousLinearMap.norm_lTensor_le (IteratedRegister H m) B
    · have hmN : m < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp hm) hEq
      rw [iteratedSiteOp_succ_of_lt hmN]
      exact (ContinuousLinearMap.norm_rTensor_le H (iteratedSiteOp m B N)).trans (ih hmN)

/-- Action of `iteratedSiteOp m B N` on a product vector when $m < N$: it applies $B$ at
site $m$ and leaves all other sites unchanged. -/
theorem iteratedSiteOp_apply_iteratedVec (m : ℕ) (B : H →L[ℂ] H) (v : ℕ → H) {N : ℕ}
    (hm : m < N) :
    iteratedSiteOp m B N (iteratedVec v N) =
      iteratedVec (Function.update v m (B (v m))) N := by
  induction N with
  | zero => exact (Nat.not_lt_zero m hm).elim
  | succ N ih =>
    by_cases hEq : m = N
    · subst hEq
      rw [iteratedSiteOp_succ_self, iteratedVec_succ, iteratedVec_succ]
      change (B.lTensor (IteratedRegister H m)) (iteratedVec v m ⊗ₜ[ℂ] v m) = _
      rw [ContinuousLinearMap.lTensor_tmul]
      have hcongr : iteratedVec (Function.update v m (B (v m))) m = iteratedVec v m :=
        iteratedVec_congr fun k hk => Function.update_of_ne (Nat.ne_of_lt hk) _ _
      simp [hcongr]
    · have hmN : m < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp hm) hEq
      rw [iteratedSiteOp_succ_of_lt hmN, iteratedVec_succ, iteratedVec_succ]
      change ((iteratedSiteOp m B N).rTensor H) (iteratedVec v N ⊗ₜ[ℂ] v N) = _
      rw [ContinuousLinearMap.rTensor_tmul, ih hmN, Function.update_of_ne (Ne.symm hEq)]

theorem iteratedSiteOp_one {m N : ℕ} (hm : m < N) :
    iteratedSiteOp m (1 : H →L[ℂ] H) N = 1 := by
  induction N with
  | zero => exact (Nat.not_lt_zero m hm).elim
  | succ N ih =>
    by_cases hEq : m = N
    · subst hEq
      rw [iteratedSiteOp_succ_self]
      exact ContinuousLinearMap.lTensor_one (IteratedRegister H m)
    · have hmN : m < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp hm) hEq
      rw [iteratedSiteOp_succ_of_lt hmN, ih hmN]
      exact ContinuousLinearMap.rTensor_one H

theorem iteratedSiteOp_mul {m N : ℕ} (hm : m < N) (B₁ B₂ : H →L[ℂ] H) :
    iteratedSiteOp m (B₁ * B₂) N = iteratedSiteOp m B₁ N * iteratedSiteOp m B₂ N := by
  induction N with
  | zero => exact (Nat.not_lt_zero m hm).elim
  | succ N ih =>
    by_cases hEq : m = N
    · subst hEq
      rw [iteratedSiteOp_succ_self, iteratedSiteOp_succ_self, iteratedSiteOp_succ_self]
      exact ContinuousLinearMap.lTensor_mul (IteratedRegister H m) B₁ B₂
    · have hmN : m < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp hm) hEq
      rw [iteratedSiteOp_succ_of_lt hmN, iteratedSiteOp_succ_of_lt hmN,
        iteratedSiteOp_succ_of_lt hmN, ih hmN]
      exact ContinuousLinearMap.rTensor_mul H (iteratedSiteOp m B₁ N) (iteratedSiteOp m B₂ N)

theorem iteratedSiteOp_add {m N : ℕ} (hm : m < N) (B₁ B₂ : H →L[ℂ] H) :
    iteratedSiteOp m (B₁ + B₂) N = iteratedSiteOp m B₁ N + iteratedSiteOp m B₂ N := by
  induction N with
  | zero => exact (Nat.not_lt_zero m hm).elim
  | succ N ih =>
    by_cases hEq : m = N
    · subst hEq
      rw [iteratedSiteOp_succ_self, iteratedSiteOp_succ_self, iteratedSiteOp_succ_self]
      exact ContinuousLinearMap.lTensor_add (IteratedRegister H m) B₁ B₂
    · have hmN : m < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp hm) hEq
      rw [iteratedSiteOp_succ_of_lt hmN, iteratedSiteOp_succ_of_lt hmN,
        iteratedSiteOp_succ_of_lt hmN, ih hmN]
      exact ContinuousLinearMap.rTensor_add H (iteratedSiteOp m B₁ N) (iteratedSiteOp m B₂ N)

theorem iteratedSiteOp_smul {m N : ℕ} (hm : m < N) (c : ℂ) (B : H →L[ℂ] H) :
    iteratedSiteOp m (c • B) N = c • iteratedSiteOp m B N := by
  induction N with
  | zero => exact (Nat.not_lt_zero m hm).elim
  | succ N ih =>
    by_cases hEq : m = N
    · subst hEq
      rw [iteratedSiteOp_succ_self, iteratedSiteOp_succ_self]
      exact ContinuousLinearMap.lTensor_smul (IteratedRegister H m) c B
    · have hmN : m < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp hm) hEq
      rw [iteratedSiteOp_succ_of_lt hmN, iteratedSiteOp_succ_of_lt hmN, ih hmN]
      exact ContinuousLinearMap.rTensor_smul H c (iteratedSiteOp m B N)

/-- Single-site operators at distinct register indices commute on every truncation `N`. -/
theorem iteratedSiteOp_comm {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) (B₁ B₂ : H →L[ℂ] H) (N : ℕ) :
    iteratedSiteOp m₁ B₁ N * iteratedSiteOp m₂ B₂ N =
      iteratedSiteOp m₂ B₂ N * iteratedSiteOp m₁ B₁ N := by
  induction N with
  | zero =>
    rw [iteratedSiteOp_zero, iteratedSiteOp_zero]
  | succ N ih =>
    by_cases h₁ : m₁ < N + 1 <;> by_cases h₂ : m₂ < N + 1
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp h₁) with h₁' | h₁' <;>
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp h₂) with h₂' | h₂'
      · exact (hne (h₁'.trans h₂'.symm)).elim
      · subst h₁'
        rw [iteratedSiteOp_succ_self, iteratedSiteOp_succ_of_lt h₂']
        ext x
        change B₁.lTensor _ ((iteratedSiteOp m₂ B₂ m₁).rTensor H x) =
          (iteratedSiteOp m₂ B₂ m₁).rTensor H (B₁.lTensor _ x)
        rw [← ContinuousLinearMap.comp_apply, ContinuousLinearMap.lTensor_comp_rTensor,
          ← ContinuousLinearMap.comp_apply, ContinuousLinearMap.rTensor_comp_lTensor]
      · subst h₂'
        rw [iteratedSiteOp_succ_self, iteratedSiteOp_succ_of_lt h₁']
        ext x
        change (iteratedSiteOp m₁ B₁ m₂).rTensor H (B₂.lTensor _ x) =
          B₂.lTensor _ ((iteratedSiteOp m₁ B₁ m₂).rTensor H x)
        rw [← ContinuousLinearMap.comp_apply, ContinuousLinearMap.rTensor_comp_lTensor,
          ← ContinuousLinearMap.comp_apply, ContinuousLinearMap.lTensor_comp_rTensor]
      · rw [iteratedSiteOp_succ_of_lt h₁', iteratedSiteOp_succ_of_lt h₂',
          ← ContinuousLinearMap.rTensor_mul, ih, ContinuousLinearMap.rTensor_mul]
    · have h₂le : N + 1 ≤ m₂ := by omega
      rw [iteratedSiteOp_of_le B₂ h₂le, mul_one, one_mul]
    · have h₁le : N + 1 ≤ m₁ := by omega
      rw [iteratedSiteOp_of_le B₁ h₁le, one_mul, mul_one]
    · have h₁le : N + 1 ≤ m₁ := by omega
      have h₂le : N + 1 ≤ m₂ := by omega
      rw [iteratedSiteOp_of_le B₁ h₁le, iteratedSiteOp_of_le B₂ h₂le]

/-- Adjoint relation for single-site operators on `IteratedRegister H N` when $H$ is complete:
$\langle (B^\dagger)_{(m)} x, y\rangle = \langle x, B_{(m)} y\rangle$. -/
theorem inner_iteratedSiteOp_adjoint [CompleteSpace H] (m : ℕ) (B : H →L[ℂ] H) (N : ℕ)
    (x y : IteratedRegister H N) :
    ⟪iteratedSiteOp m (ContinuousLinearMap.adjoint B) N x, y⟫ =
      ⟪x, iteratedSiteOp m B N y⟫ := by
  induction N with
  | zero =>
    rw [iteratedSiteOp_zero, iteratedSiteOp_zero]
    rfl
  | succ N ih =>
    by_cases hEq : m = N
    · subst hEq
      rw [iteratedSiteOp_succ_self, iteratedSiteOp_succ_self]
      induction x using TensorProduct.inductionOn with
      | tmul x₁ x₂ =>
        induction y using TensorProduct.inductionOn with
        | tmul y₁ y₂ =>
          change ⟪x₁ ⊗ₜ[ℂ] ContinuousLinearMap.adjoint B x₂, y₁ ⊗ₜ[ℂ] y₂⟫ =
            ⟪x₁ ⊗ₜ[ℂ] x₂, y₁ ⊗ₜ[ℂ] B y₂⟫
          rw [TensorProduct.inner_tmul, TensorProduct.inner_tmul,
            ContinuousLinearMap.adjoint_inner_left]
        | add y₁ y₂ hy₁ hy₂ =>
          rw [map_add, inner_add_right, inner_add_right, hy₁, hy₂]
      | add x₁ x₂ hx₁ hx₂ =>
        rw [map_add, inner_add_left, inner_add_left, hx₁, hx₂]
    · by_cases hmN : m < N
      · rw [iteratedSiteOp_succ_of_lt hmN, iteratedSiteOp_succ_of_lt hmN]
        induction x using TensorProduct.inductionOn with
        | tmul x₁ x₂ =>
          induction y using TensorProduct.inductionOn with
          | tmul y₁ y₂ =>
            change ⟪iteratedSiteOp m (ContinuousLinearMap.adjoint B) N x₁ ⊗ₜ[ℂ] x₂,
                y₁ ⊗ₜ[ℂ] y₂⟫ =
              ⟪x₁ ⊗ₜ[ℂ] x₂, iteratedSiteOp m B N y₁ ⊗ₜ[ℂ] y₂⟫
            rw [TensorProduct.inner_tmul, TensorProduct.inner_tmul, ih]
          | add y₁ y₂ hy₁ hy₂ =>
            rw [map_add, inner_add_right, inner_add_right, hy₁, hy₂]
        | add x₁ x₂ hx₁ hx₂ =>
          rw [map_add, inner_add_left, inner_add_left, hx₁, hx₂]
      · have hle : N + 1 ≤ m := by omega
        rw [iteratedSiteOp_of_le (ContinuousLinearMap.adjoint B) hle, iteratedSiteOp_of_le B hle]
        rfl

end IteratedRegisters

end Papers.arxiv_2609_37375
