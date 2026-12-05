module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Gaudreault, "Approximate
   thermodynamics of the two-dimensional Ising model in an external magnetic field",
   arXiv:2607.16735 (v1), https://arxiv.org/abs/2607.16735v1, DOI:
   https://doi.org/10.1088/1751-8121/adcd32. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16735.KaufmanPairAlgebra

/-!
# Kaufman Bogoliubov Diagonalization of the Symmetrized 2D Transfer Matrix

Sector-wise Bogoliubov unitary operator (`kaufmanPairUnitary`, `kaufmanSectorUnitary`), unitarity
and spin-flip commutation, and exact diagonalization
(`kaufmanSectorUnitary_conj_transfer2DApproxSym`) of `sectorProj n σ * transfer2DApproxSym β J H n`
into commuting single-mode exponentials governed by `kaufmanSignedGamma` for Mathieu Gaudreault
(`arXiv:2607.16735v1`, `manuscript_v6.0.tex`, Section III.B, `line 289`, following
`\label{eq:tranfer_2d_10}`), under standard Lean axioms. Source discrepancies: None.
-/

public section
namespace Papers.arxiv_2607_16735
open Complex Matrix
open scoped Matrix BigOperators ComplexConjugate

/-! ### Part 1: Momentum-pair lists and reflection-pair splitting -/

/-- List of momentum indices fixed by `kaufmanRefl n σ`. -/
def kaufmanFixList (n : ℕ) [NeZero n] (σ : Bool) : List (Fin n) :=
  (List.finRange n).filter fun r ↦ decide (kaufmanRefl n σ r = r)

/-- Definitional formula for `kaufmanFixList`. -/
theorem kaufmanFixList_def (n : ℕ) [NeZero n] (σ : Bool) :
    kaufmanFixList n σ = (List.finRange n).filter fun r ↦ decide (kaufmanRefl n σ r = r) := by rfl

/-- List of canonical lower representatives `r < kaufmanRefl n σ r` of non-fixed momentum pairs. -/
def kaufmanPairList (n : ℕ) [NeZero n] (σ : Bool) : List (Fin n) :=
  (List.finRange n).filter fun r ↦ decide (r.val < (kaufmanRefl n σ r).val)

/-- Definitional formula for `kaufmanPairList`. -/
theorem kaufmanPairList_def (n : ℕ) [NeZero n] (σ : Bool) :
    kaufmanPairList n σ =
      (List.finRange n).filter fun r ↦ decide (r.val < (kaufmanRefl n σ r).val) := by rfl

/-- Splitting a sum over `Fin n` into `kaufmanRefl`-fixed points and paired orbits `{r, r'}`. -/
theorem sum_univ_split_kaufmanRefl {M : Type*} [AddCommMonoid M] (n : ℕ) [NeZero n]
    (σ : Bool) (f : Fin n → M) :
    ∑ r : Fin n, f r =
      (∑ r ∈ (kaufmanFixList n σ).toFinset, f r) +
        ∑ r ∈ (kaufmanPairList n σ).toFinset, (f r + f (kaufmanRefl n σ r)) := by
  let Sfix : Finset (Fin n) := Finset.univ.filter fun r ↦ kaufmanRefl n σ r = r
  let Slt : Finset (Fin n) := Finset.univ.filter fun r ↦ r.val < (kaufmanRefl n σ r).val
  let Sgt : Finset (Fin n) := Finset.univ.filter fun r ↦ (kaufmanRefl n σ r).val < r.val
  have hfix : (kaufmanFixList n σ).toFinset = Sfix := by
    ext r; simp [kaufmanFixList_def, Sfix]
  have hlt : (kaufmanPairList n σ).toFinset = Slt := by
    ext r; simp [kaufmanPairList_def, Slt]
  have hgt : ∑ r ∈ Sgt, f r = ∑ r ∈ Slt, f (kaufmanRefl n σ r) := by
    refine Finset.sum_bij (fun r _ ↦ kaufmanRefl n σ r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rwa [kaufmanRefl_kaufmanRefl]
    · intro a _ b _ h
      simpa [kaufmanRefl_kaufmanRefl] using congrArg (kaufmanRefl n σ) h
    · intro r hr
      refine ⟨kaufmanRefl n σ r, ?_, kaufmanRefl_kaufmanRefl n σ r⟩
      simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rwa [kaufmanRefl_kaufmanRefl]
    · intro r _; rw [kaufmanRefl_kaufmanRefl]
  have hdisj1 : Disjoint Sfix (Slt ∪ Sgt) := Finset.disjoint_left.mpr fun r hr h2 ↦ by
    simp only [Sfix, Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hr h2
    rw [hr] at h2; rcases h2 with h | h <;> exact lt_irrefl _ h
  have hdisj2 : Disjoint Slt Sgt := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
    simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hunion : Sfix ∪ (Slt ∪ Sgt) = Finset.univ := by
    ext r
    simp only [Sfix, Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy r.val (kaufmanRefl n σ r).val with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Fin.ext h.symm)
    · exact Or.inr (Or.inr h)
  rw [hfix, hlt, ← hunion, Finset.sum_union hdisj1, Finset.sum_union hdisj2, hgt,
    Finset.sum_add_distrib]

/-! ### Part 2: Momentum-pair and sector Bogoliubov unitaries -/

/-- Explicit momentum-pair Bogoliubov unitary operator `U_r` acting on `(r, kaufmanRefl n σ r)`. -/
noncomputable def kaufmanPairUnitary (β J H : ℝ) (n : ℕ) [NeZero n] (σ : Bool) (r : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  let θ := kaufmanAngle n σ r
  let b := pairB β J H θ
  let c := pairC β J H θ
  let rn := √(b ^ 2 + c ^ 2)
  let Q := (kaufmanNum n σ r + kaufmanNum n σ (kaufmanRefl n σ r) - 1) *
    (kaufmanNum n σ r + kaufmanNum n σ (kaufmanRefl n σ r) - 1)
  let Kx := (kaufmanMode n σ r)ᴴ * (kaufmanMode n σ (kaufmanRefl n σ r))ᴴ +
    kaufmanMode n σ (kaufmanRefl n σ r) * kaufmanMode n σ r
  (1 - Q) + (√((1 + b / rn) / 2) : ℂ) • Q + (Complex.I * (√((1 - b / rn) / 2) : ℂ)) • Kx

/-- Definitional formula for `kaufmanPairUnitary`. -/
theorem kaufmanPairUnitary_def (β J H : ℝ) (n : ℕ) [NeZero n] (σ : Bool) (r : Fin n) :
    kaufmanPairUnitary β J H n σ r =
      let θ := kaufmanAngle n σ r
      let b := pairB β J H θ
      let c := pairC β J H θ
      let rn := √(b ^ 2 + c ^ 2)
      let Q := (kaufmanNum n σ r + kaufmanNum n σ (kaufmanRefl n σ r) - 1) *
        (kaufmanNum n σ r + kaufmanNum n σ (kaufmanRefl n σ r) - 1)
      let Kx := (kaufmanMode n σ r)ᴴ * (kaufmanMode n σ (kaufmanRefl n σ r))ᴴ +
        kaufmanMode n σ (kaufmanRefl n σ r) * kaufmanMode n σ r
      (1 - Q) + (√((1 + b / rn) / 2) : ℂ) • Q +
        (Complex.I * (√((1 - b / rn) / 2) : ℂ)) • Kx := by rfl

/-- `kaufmanPairUnitary` is the image of `(1, pairU2 β J H θ)` under `pairAlgHom`. -/
theorem kaufmanPairUnitary_eq_pairAlgHom (β J H : ℝ) {n : ℕ} [NeZero n] (σ : Bool)
    {r : Fin n} (hne : r ≠ kaufmanRefl n σ r) :
    kaufmanPairUnitary β J H n σ r =
      pairAlgHom σ hne (1, pairU2 β J H (kaufmanAngle n σ r)) := by
  have hQ : pairAlgHom σ hne (0, 1) =
      (kaufmanNum n σ r + kaufmanNum n σ (kaufmanRefl n σ r) - 1) *
        (kaufmanNum n σ r + kaufmanNum n σ (kaufmanRefl n σ r) - 1) := by
    rw [← (pairAlgHom_pauli σ hne).1, ← map_mul]
    simp [pauliBoolZ_mul_self]
  have hQ1 : 1 - pairAlgHom σ hne (0, 1) = pairAlgHom σ hne (1, 0) := by
    rw [← map_one (pairAlgHom σ hne), ← map_sub]
    congr 1; ext <;> simp
  rw [kaufmanPairUnitary_def]
  dsimp only
  rw [← hQ, hQ1, ← (pairAlgHom_pauli σ hne).2.1, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  rw [pairU2_def]
  ext <;> simp

/-- Sector Bogoliubov unitary operator `U_σ = ∏_{r < r'} kaufmanPairUnitary β J H n σ r`. -/
noncomputable def kaufmanSectorUnitary (β J H : ℝ) (n : ℕ) [NeZero n] (σ : Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((kaufmanPairList n σ).map fun r ↦ kaufmanPairUnitary β J H n σ r).prod

/-- Definitional formula for `kaufmanSectorUnitary`. -/
theorem kaufmanSectorUnitary_def (β J H : ℝ) (n : ℕ) [NeZero n] (σ : Bool) :
    kaufmanSectorUnitary β J H n σ =
      ((kaufmanPairList n σ).map fun r ↦ kaufmanPairUnitary β J H n σ r).prod := by rfl

private lemma pair_disjoint_of_ne {n : ℕ} [NeZero n] {σ : Bool} {r s : Fin n}
    (hr : r.val < (kaufmanRefl n σ r).val) (hs : s.val < (kaufmanRefl n σ s).val) (hrs : r ≠ s) :
    r ≠ s ∧ r ≠ kaufmanRefl n σ s ∧ kaufmanRefl n σ r ≠ s ∧
      kaufmanRefl n σ r ≠ kaufmanRefl n σ s := by
  refine ⟨hrs, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ hrs ?_⟩
  · have h' : kaufmanRefl n σ r = s := by rw [h, kaufmanRefl_kaufmanRefl]
    omega
  · have h' : r = kaufmanRefl n σ s := by rw [← h, kaufmanRefl_kaufmanRefl]
    omega
  · simpa [kaufmanRefl_kaufmanRefl] using congrArg (kaufmanRefl n σ) h

/-- `kaufmanSectorUnitary` is left-unitary: `U_σᴴ * U_σ = 1`. -/
theorem kaufmanSectorUnitary_conjTranspose_mul_self (β J H : ℝ) (n : ℕ) [NeZero n] (σ : Bool) :
    (kaufmanSectorUnitary β J H n σ)ᴴ * kaufmanSectorUnitary β J H n σ = 1 := by
  rw [kaufmanSectorUnitary_def]
  have hlt : ∀ r ∈ kaufmanPairList n σ, r.val < (kaufmanRefl n σ r).val := fun r hr ↦ by
    simpa [kaufmanPairList_def] using hr
  generalize kaufmanPairList n σ = l at hlt ⊢
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha_lt := hlt a List.mem_cons_self
    have hne : a ≠ kaufmanRefl n σ a := fun h ↦ (Nat.ne_of_lt ha_lt) (congrArg Fin.val h)
    have hu : (kaufmanPairUnitary β J H n σ a)ᴴ * kaufmanPairUnitary β J H n σ a = 1 := by
      rw [kaufmanPairUnitary_eq_pairAlgHom β J H σ hne, pairAlgHom_conjTranspose, ← map_mul]
      simp only [Prod.mk_mul_mk, star_one, one_mul, pairU2_unitary,
        show ((1 : ℂ), (1 : Matrix Bool Bool ℂ)) = 1 from rfl, map_one]
    simp only [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (kaufmanPairUnitary β J H n σ a)ᴴ, hu, one_mul,
      ih (fun r hr ↦ hlt r (List.mem_cons_of_mem a hr))]

/-- `kaufmanSectorUnitary` is right-unitary: `U_σ * U_σᴴ = 1`. -/
theorem kaufmanSectorUnitary_mul_conjTranspose (β J H : ℝ) (n : ℕ) [NeZero n] (σ : Bool) :
    kaufmanSectorUnitary β J H n σ * (kaufmanSectorUnitary β J H n σ)ᴴ = 1 := by
  rw [kaufmanSectorUnitary_def]
  have hlt : ∀ r ∈ kaufmanPairList n σ, r.val < (kaufmanRefl n σ r).val := fun r hr ↦ by
    simpa [kaufmanPairList_def] using hr
  generalize kaufmanPairList n σ = l at hlt ⊢
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha_lt := hlt a List.mem_cons_self
    have hne : a ≠ kaufmanRefl n σ a := fun h ↦ (Nat.ne_of_lt ha_lt) (congrArg Fin.val h)
    have hu : kaufmanPairUnitary β J H n σ a * (kaufmanPairUnitary β J H n σ a)ᴴ = 1 := by
      rw [kaufmanPairUnitary_eq_pairAlgHom β J H σ hne, pairAlgHom_conjTranspose, ← map_mul]
      simp only [Prod.mk_mul_mk, star_one, one_mul, pairU2_mul_conjTranspose,
        show ((1 : ℂ), (1 : Matrix Bool Bool ℂ)) = 1 from rfl, map_one]
    simp only [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul]
    rw [Matrix.mul_assoc,
      ← Matrix.mul_assoc (t.map fun r ↦ kaufmanPairUnitary β J H n σ r).prod,
      ih (fun r hr ↦ hlt r (List.mem_cons_of_mem a hr)), one_mul, hu]

/-- `spinFlipOp n` commutes with `kaufmanSectorUnitary β J H n σ`. -/
theorem commute_spinFlipOp_kaufmanSectorUnitary (β J H : ℝ) (n : ℕ) [NeZero n] (σ : Bool) :
    Commute (spinFlipOp n) (kaufmanSectorUnitary β J H n σ) := by
  rw [kaufmanSectorUnitary_def]
  refine Commute.list_prod_right _ _ fun _ hm ↦ ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
  have hlt : r.val < (kaufmanRefl n σ r).val := by simpa [kaufmanPairList_def] using hr
  have hne : r ≠ kaufmanRefl n σ r := fun h ↦ (Nat.ne_of_lt hlt) (congrArg Fin.val h)
  rw [kaufmanPairUnitary_eq_pairAlgHom β J H σ hne]
  exact commute_spinFlipOp_pairAlgHom σ hne _

/-- `sectorProj n σ` commutes with `kaufmanSectorUnitary β J H n σ`. -/
theorem commute_sectorProj_kaufmanSectorUnitary (β J H : ℝ) (n : ℕ) [NeZero n] (σ : Bool) :
    Commute (sectorProj n σ) (kaufmanSectorUnitary β J H n σ) := by
  rw [sectorProj_def]
  exact ((Commute.one_left _).add_left
    ((commute_spinFlipOp_kaufmanSectorUnitary β J H n σ).smul_left _)).smul_left _

/-! ### Part 3: Commuting list-product helpers and Bogoliubov diagonalization -/

private lemma list_prod_commute_mul {R α : Type*} [Monoid R] {l : List α} (hl : l.Nodup)
    (f g : α → R) (hcomm : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Commute (f a) (g b)) :
    (l.map f).prod * (l.map g).prod = (l.map fun a ↦ f a * g a).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rcases List.nodup_cons.mp hl with ⟨ha, ht⟩
    have hc : Commute (t.map f).prod (g a) :=
      Commute.list_prod_left _ _ fun x hx ↦ by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
        exact hcomm b (List.mem_cons_of_mem a hb) a List.mem_cons_self fun h ↦ ha (h ▸ hb)
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    rw [← mul_assoc (t.map f).prod (g a), hc.eq, mul_assoc,
      ih ht fun x hx y hy hxy ↦
        hcomm x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy]

private lemma list_prod_conj_comm {ι α : Type*} [Fintype ι] [DecidableEq ι] {l : List α}
    (hl : l.Nodup) (U B : α → Matrix ι ι ℂ)
    (hUB : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Commute (U a) (B b))
    (hUhB : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Commute (U a)ᴴ (B b))
    (hUhU : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Commute (U a)ᴴ (U b))
    (hUhUh : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Commute (U a)ᴴ (U b)ᴴ) :
    ((l.map U).prod)ᴴ * (l.map B).prod * (l.map U).prod =
      (l.map fun a ↦ (U a)ᴴ * B a * U a).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rcases List.nodup_cons.mp hl with ⟨ha, ht⟩
    have hne : ∀ b ∈ t, a ≠ b := fun b hb h ↦ ha (h ▸ hb)
    have h1 : Commute (t.map B).prod (U a) :=
      Commute.list_prod_left _ _ fun x hx ↦ by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
        exact (hUB a List.mem_cons_self b (List.mem_cons_of_mem a hb) (hne b hb)).symm
    have h2 : Commute ((t.map U).prod)ᴴ ((U a)ᴴ * B a * U a) := by
      have hL (M : Matrix ι ι ℂ) (hm : ∀ b ∈ t, Commute (U b)ᴴ M) :
          Commute ((t.map U).prod)ᴴ M := by
        clear h1 ih hl hUB hUhB hUhU hUhUh hne ha ht
        induction t with
        | nil => simp [Commute.one_left]
        | cons b s ihs =>
          simp only [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul]
          exact (ihs fun x hx ↦ hm x (List.mem_cons_of_mem b hx)).mul_left
            (hm b List.mem_cons_self)
      refine hL _ fun b hb ↦
        ((hUhUh b (List.mem_cons_of_mem a hb) a List.mem_cons_self (hne b hb).symm).mul_right
          (hUhB b (List.mem_cons_of_mem a hb) a List.mem_cons_self (hne b hb).symm)).mul_right
          (hUhU b (List.mem_cons_of_mem a hb) a List.mem_cons_self (hne b hb).symm)
    simp only [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul]
    calc
      ((t.map U).prod)ᴴ * (U a)ᴴ * (B a * (t.map B).prod) * (U a * (t.map U).prod)
        = ((t.map U).prod)ᴴ * (U a)ᴴ * B a * ((t.map B).prod * U a) * (t.map U).prod := by
          simp only [Matrix.mul_assoc]
      _ = ((t.map U).prod)ᴴ * ((U a)ᴴ * B a * U a) * (t.map B).prod * (t.map U).prod := by
          rw [h1.eq]; simp only [Matrix.mul_assoc]
      _ = ((U a)ᴴ * B a * U a) * (((t.map U).prod)ᴴ * (t.map B).prod * (t.map U).prod) := by
          rw [h2.eq]; simp only [Matrix.mul_assoc]
      _ = ((U a)ᴴ * B a * U a) * (t.map fun b ↦ (U b)ᴴ * B b * U b).prod := by
          rw [ih ht
            (fun x hx y hy hxy ↦
              hUB x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)
            (fun x hx y hy hxy ↦
              hUhB x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)
            (fun x hx y hy hxy ↦
              hUhU x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)
            (fun x hx y hy hxy ↦
              hUhUh x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)]

/-- **Main Kaufman Bogoliubov Diagonalization Theorem**: for `0 < β * J`, the sector Bogoliubov
unitary `kaufmanSectorUnitary β J H n σ` diagonalizes `sectorProj n σ * transfer2DApproxSym β J H n`
into commuting single-mode exponentials governed by `kaufmanSignedGamma`. -/
theorem kaufmanSectorUnitary_conj_transfer2DApproxSym
    {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) (n : ℕ) [NeZero n] (σ : Bool) :
    (kaufmanSectorUnitary β J H n σ)ᴴ * (sectorProj n σ * transfer2DApproxSym β J H n) *
        kaufmanSectorUnitary β J H n σ =
      ((√(2 * Real.sinh (2 * eta2D β J H) * Real.cosh (2 * β * H) ^ 2) ^ n : ℝ) : ℂ) •
        (sectorProj n σ * (List.ofFn fun r : Fin n ↦
          NormedSpace.exp (((kaufmanSignedGamma β J H n σ r / 2 : ℝ) : ℂ) •
            ((2 : ℂ) • kaufmanNum n σ r - 1))).prod) := by
  let ω := omega2DApprox β J H
  let η := eta2D β J H
  let fixL := kaufmanFixList n σ
  let pairL := kaufmanPairList n σ
  have hfix_nodup : fixL.Nodup := (List.nodup_finRange n).filter _
  have hpair_nodup : pairL.Nodup := (List.nodup_finRange n).filter _
  have hfix_eq : ∀ r ∈ fixL, kaufmanRefl n σ r = r := fun r hr ↦ by
    simpa [fixL, kaufmanFixList_def] using hr
  have hpair_lt : ∀ r ∈ pairL, r.val < (kaufmanRefl n σ r).val := fun r hr ↦ by
    simpa [pairL, kaufmanPairList_def] using hr
  have hpair_ne : ∀ r ∈ pairL, r ≠ kaufmanRefl n σ r := fun r hr h ↦
    (Nat.ne_of_lt (hpair_lt r hr)) (congrArg Fin.val h)
  let Xfix (r : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    (((ω / 2 : ℝ) : ℂ)) • ((2 : ℂ) • kaufmanNum n σ r - 1)
  let Zfix (r : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    ((-(η * Real.cos (kaufmanAngle n σ r)) : ℝ) : ℂ) • ((2 : ℂ) • kaufmanNum n σ r - 1)
  let M2 (r : Fin n) : Matrix Bool Bool ℂ :=
    (-(Real.cos (kaufmanAngle n σ r) : ℂ)) • pauliBoolZ +
      (Real.sin (kaufmanAngle n σ r) : ℂ) • pauliBoolY
  let Xpair (r : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    (ω : ℂ) • (kaufmanNum n σ r + kaufmanNum n σ (kaufmanRefl n σ r) - 1)
  let Zpair (r : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    ((2 * η : ℝ) : ℂ) • ((-(Real.cos (kaufmanAngle n σ r) : ℂ)) •
        (kaufmanNum n σ r + kaufmanNum n σ (kaufmanRefl n σ r) - 1) +
      (Real.sin (kaufmanAngle n σ r) : ℂ) • ((-Complex.I) •
        ((kaufmanMode n σ r)ᴴ * (kaufmanMode n σ (kaufmanRefl n σ r))ᴴ -
          kaufmanMode n σ (kaufmanRefl n σ r) * kaufmanMode n σ r)))
  have hXpair_hom (r : Fin n) (hr : r ∈ pairL) :
      Xpair r = pairAlgHom σ (hpair_ne r hr) (0, (ω : ℂ) • pauliBoolZ) := by
    rw [show ((0 : ℂ), (ω : ℂ) • pauliBoolZ) = (ω : ℂ) • ((0 : ℂ), pauliBoolZ) from
      Prod.ext (smul_zero _).symm rfl, map_smul, (pairAlgHom_pauli σ (hpair_ne r hr)).1]
  have hZpair_hom (r : Fin n) (hr : r ∈ pairL) :
      Zpair r = pairAlgHom σ (hpair_ne r hr) (0, ((2 * η : ℝ) : ℂ) • M2 r) := by
    have hM : pairAlgHom σ (hpair_ne r hr) (0, M2 r) =
        (-(Real.cos (kaufmanAngle n σ r) : ℂ)) •
          (kaufmanNum n σ r + kaufmanNum n σ (kaufmanRefl n σ r) - 1) +
        (Real.sin (kaufmanAngle n σ r) : ℂ) • ((-Complex.I) •
          ((kaufmanMode n σ r)ᴴ * (kaufmanMode n σ (kaufmanRefl n σ r))ᴴ -
            kaufmanMode n σ (kaufmanRefl n σ r) * kaufmanMode n σ r)) := by
      have hp := pairAlgHom_pauli σ (hpair_ne r hr)
      rw [← hp.1, ← hp.2.2, ← map_smul, ← map_smul, ← map_add]
      congr 1; ext <;> simp [M2]
    rw [show ((0 : ℂ), ((2 * η : ℝ) : ℂ) • M2 r) = ((2 * η : ℝ) : ℂ) • ((0 : ℂ), M2 r) from
      Prod.ext (smul_zero _).symm rfl, map_smul, hM]
  have hfix_disj (a : Fin n) (ha : a ∈ fixL) (b : Fin n) (hb : b ∈ pairL) :
      a ≠ b ∧ a ≠ kaufmanRefl n σ b := by
    have hfa := hfix_eq a ha
    have hlb := hpair_lt b hb
    refine ⟨fun h ↦ by rw [← h, hfa] at hlb; exact lt_irrefl _ hlb, fun h ↦ ?_⟩
    have h' := congrArg (kaufmanRefl n σ) h
    rw [hfa, kaufmanRefl_kaufmanRefl] at h'
    rw [← h', hfa] at hlb; exact lt_irrefl _ hlb
  have hcomm_fix_hom (a : Fin n) (ha : a ∈ fixL) (b : Fin n) (hb : b ∈ pairL)
      (c : ℂ) (p : ℂ × Matrix Bool Bool ℂ) :
      Commute (c • ((2 : ℂ) • kaufmanNum n σ a - 1)) (pairAlgHom σ (hpair_ne b hb) p) :=
    ((((commute_kaufmanNum_pairAlgHom σ (hpair_ne b hb) (hfix_disj a ha b hb).1
      (hfix_disj a ha b hb).2 p).smul_left _).sub_left (Commute.one_left _)).smul_left _)
  have hcomm_num (a b : Fin n) (c₁ c₂ : ℂ) :
      Commute (c₁ • ((2 : ℂ) • kaufmanNum n σ a - 1))
        (c₂ • ((2 : ℂ) • kaufmanNum n σ b - 1)) :=
    ((((commute_kaufmanNum n σ a b).smul_left _).smul_right _).sub_left (Commute.one_left _)
      |>.sub_right (Commute.one_right _)).smul_left _ |>.smul_right _
  have hV1_split : V1Half ω n =
      (fixL.map fun r ↦ NormedSpace.exp (Xfix r)).prod *
        (pairL.map fun r ↦ NormedSpace.exp (Xpair r)).prod := by
    rw [V1Half_eq_exp_sum, sum_pauliXSite_eq_kaufmanNum n σ, Finset.smul_sum,
      sum_univ_split_kaufmanRefl n σ,
      Matrix.exp_add_of_commute _ _ (Commute.sum_left _ _ _ fun a _ ↦
        Commute.sum_right _ _ _ fun b _ ↦ (hcomm_num a b _ _).add_right (hcomm_num a _ _ _)),
      list_prod_exp_eq_exp_sum hfix_nodup Xfix (fun a _ b _ ↦ hcomm_num a b _ _),
      list_prod_exp_eq_exp_sum hpair_nodup Xpair (fun a ha b hb ↦ by
        by_cases hab : a = b
        · subst hab; exact Commute.refl _
        · rw [hXpair_hom a ha, hXpair_hom b hb]
          have ⟨h1, h2, h3, h4⟩ := pair_disjoint_of_ne (hpair_lt a ha) (hpair_lt b hb) hab
          exact commute_pairAlgHom σ (hpair_ne a ha) (hpair_ne b hb) h1 h2 h3 h4 _ _)]
    congr 2; refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp [Xpair]; module
  have hZ_split : NormedSpace.exp ((η : ℂ) • kaufmanZBondSum n σ) =
      (fixL.map fun r ↦ NormedSpace.exp (Zfix r)).prod *
        (pairL.map fun r ↦ NormedSpace.exp (Zpair r)).prod := by
    have hsum : (η : ℂ) • kaufmanZBondSum n σ =
        (∑ r ∈ fixL.toFinset, Zfix r) + ∑ r ∈ pairL.toFinset, Zpair r := by
      rw [kaufmanZBondSum_eq_fourier, Finset.smul_sum, sum_univ_split_kaufmanRefl n σ]
      congr 1
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [hfix_eq r (List.mem_toFinset.mp hr), kaufmanMode_mul_self,
          kaufmanMode_adjoint_mul_self, add_zero, smul_zero, sub_zero, smul_smul]
        dsimp only [Zfix]
        simp only [Complex.ofReal_neg, Complex.ofReal_mul]
        congr 1; ring
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [kaufmanRefl_kaufmanRefl, cos_kaufmanAngle_kaufmanRefl, sin_kaufmanAngle_kaufmanRefl,
          kaufmanMode_anti σ r (kaufmanRefl n σ r), kaufmanMode_adj_anti σ (kaufmanRefl n σ r) r]
        dsimp only [Zpair]
        simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, smul_sub,
          smul_add, smul_neg, smul_smul]
        module
    rw [hsum, Matrix.exp_add_of_commute _ _ (Commute.sum_left _ _ _ fun a ha ↦
        Commute.sum_right _ _ _ fun b hb ↦ by
          rw [hZpair_hom b (List.mem_toFinset.mp hb)]
          exact hcomm_fix_hom a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) _ _),
      list_prod_exp_eq_exp_sum hfix_nodup Zfix (fun a _ b _ ↦ hcomm_num a b _ _),
      list_prod_exp_eq_exp_sum hpair_nodup Zpair (fun a ha b hb ↦ by
        by_cases hab : a = b
        · subst hab; exact Commute.refl _
        · rw [hZpair_hom a ha, hZpair_hom b hb]
          have ⟨h1, h2, h3, h4⟩ := pair_disjoint_of_ne (hpair_lt a ha) (hpair_lt b hb) hab
          exact commute_pairAlgHom σ (hpair_ne a ha) (hpair_ne b hb) h1 h2 h3 h4 _ _)]
  let Fblk (r : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    NormedSpace.exp (Xfix r) * NormedSpace.exp (Zfix r) * NormedSpace.exp (Xfix r)
  let Bblk (r : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    NormedSpace.exp (Xpair r) * NormedSpace.exp (Zpair r) * NormedSpace.exp (Xpair r)
  have hBblk_hom (r : Fin n) (hr : r ∈ pairL) :
      Bblk r = pairAlgHom σ (hpair_ne r hr) (1, NormedSpace.exp ((ω : ℂ) • pauliBoolZ) *
        NormedSpace.exp (((2 * η : ℝ) : ℂ) • M2 r) *
        NormedSpace.exp ((ω : ℂ) • pauliBoolZ)) := by
    dsimp only [Bblk]
    rw [hXpair_hom r hr, hZpair_hom r hr, pairAlgHom_exp, pairAlgHom_exp, ← map_mul, ← map_mul]
    simp only [Prod.mk_mul_mk, one_mul]
  have hcore : V1Half ω n * NormedSpace.exp ((η : ℂ) • kaufmanZBondSum n σ) * V1Half ω n =
      (fixL.map Fblk).prod * (pairL.map Bblk).prod := by
    have hcomm_exp_fp (a : Fin n) (ha : a ∈ fixL) (b : Fin n) (hb : b ∈ pairL)
        (c : ℂ) (p : ℂ × Matrix Bool Bool ℂ) :
        Commute (NormedSpace.exp (c • ((2 : ℂ) • kaufmanNum n σ a - 1)))
          (pairAlgHom σ (hpair_ne b hb) p) := by
      have hsq : ((2 : ℂ) • kaufmanNum n σ a - 1) * ((2 : ℂ) • kaufmanNum n σ a - 1) = 1 := by
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
          kaufmanNum_mul_self]; module
      rw [matrix_exp_smul_of_sq_eq_one hsq]
      exact ((Commute.one_left _).smul_left _).add_left
        ((((commute_kaufmanNum_pairAlgHom σ (hpair_ne b hb) (hfix_disj a ha b hb).1
          (hfix_disj a ha b hb).2 p).smul_left _).sub_left (Commute.one_left _)).smul_left _)
    have hc1 : Commute (pairL.map fun r ↦ NormedSpace.exp (Xpair r)).prod
        (fixL.map fun r ↦ NormedSpace.exp (Zfix r)).prod :=
      Commute.list_prod_left _ _ fun _ hx ↦ Commute.list_prod_right _ _ fun _ hy ↦ by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
        rw [hXpair_hom b hb, pairAlgHom_exp]
        exact (hcomm_exp_fp a ha b hb _ _).symm
    have hc2 : Commute ((pairL.map fun r ↦ NormedSpace.exp (Xpair r)).prod *
          (pairL.map fun r ↦ NormedSpace.exp (Zpair r)).prod)
        (fixL.map fun r ↦ NormedSpace.exp (Xfix r)).prod := by
      refine Commute.mul_left ?_ ?_ <;>
        exact Commute.list_prod_left _ _ fun _ hx ↦ Commute.list_prod_right _ _ fun _ hy ↦ by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
          first
          | (rw [hXpair_hom b hb, pairAlgHom_exp]; exact (hcomm_exp_fp a ha b hb _ _).symm)
          | (rw [hZpair_hom b hb, pairAlgHom_exp]; exact (hcomm_exp_fp a ha b hb _ _).symm)
    have hfix_c : (fixL.map fun r ↦ NormedSpace.exp (Xfix r)).prod *
          (fixL.map fun r ↦ NormedSpace.exp (Zfix r)).prod *
          (fixL.map fun r ↦ NormedSpace.exp (Xfix r)).prod = (fixL.map Fblk).prod := by
      have hexp_c (a b : Fin n) (c₁ c₂ : ℂ) :
          Commute (NormedSpace.exp (c₁ • ((2 : ℂ) • kaufmanNum n σ a - 1)))
            (NormedSpace.exp (c₂ • ((2 : ℂ) • kaufmanNum n σ b - 1))) :=
        (hcomm_num a b c₁ c₂).exp
      rw [list_prod_commute_mul hfix_nodup _ _ (fun a _ b _ _ ↦ hexp_c a b _ _),
        list_prod_commute_mul hfix_nodup _ _ (fun a _ b _ _ ↦
          (hexp_c a b _ _).mul_left (hexp_c a b _ _))]
    have hpair_c : (pairL.map fun r ↦ NormedSpace.exp (Xpair r)).prod *
          (pairL.map fun r ↦ NormedSpace.exp (Zpair r)).prod *
          (pairL.map fun r ↦ NormedSpace.exp (Xpair r)).prod = (pairL.map Bblk).prod := by
      have hpc (a : Fin n) (ha : a ∈ pairL) (b : Fin n) (hb : b ∈ pairL) (hab : a ≠ b)
          (p q : ℂ × Matrix Bool Bool ℂ) :
          Commute (pairAlgHom σ (hpair_ne a ha) p) (pairAlgHom σ (hpair_ne b hb) q) := by
        have ⟨h1, h2, h3, h4⟩ := pair_disjoint_of_ne (hpair_lt a ha) (hpair_lt b hb) hab
        exact commute_pairAlgHom σ (hpair_ne a ha) (hpair_ne b hb) h1 h2 h3 h4 p q
      rw [list_prod_commute_mul hpair_nodup _ _ (fun a ha b hb hab ↦ by
            rw [hXpair_hom a ha, hZpair_hom b hb, pairAlgHom_exp, pairAlgHom_exp]
            exact hpc a ha b hb hab _ _),
        list_prod_commute_mul hpair_nodup _ _ (fun a ha b hb hab ↦ by
            rw [hXpair_hom a ha, hZpair_hom a ha, hXpair_hom b hb, pairAlgHom_exp, pairAlgHom_exp,
              pairAlgHom_exp]
            exact (hpc a ha b hb hab _ _).mul_left (hpc a ha b hb hab _ _))]
    rw [hV1_split, hZ_split]
    calc
      (fixL.map fun r ↦ NormedSpace.exp (Xfix r)).prod *
          (pairL.map fun r ↦ NormedSpace.exp (Xpair r)).prod *
          ((fixL.map fun r ↦ NormedSpace.exp (Zfix r)).prod *
            (pairL.map fun r ↦ NormedSpace.exp (Zpair r)).prod) *
          ((fixL.map fun r ↦ NormedSpace.exp (Xfix r)).prod *
            (pairL.map fun r ↦ NormedSpace.exp (Xpair r)).prod)
        = (fixL.map fun r ↦ NormedSpace.exp (Xfix r)).prod *
            ((pairL.map fun r ↦ NormedSpace.exp (Xpair r)).prod *
              (fixL.map fun r ↦ NormedSpace.exp (Zfix r)).prod) *
            (pairL.map fun r ↦ NormedSpace.exp (Zpair r)).prod *
            (fixL.map fun r ↦ NormedSpace.exp (Xfix r)).prod *
            (pairL.map fun r ↦ NormedSpace.exp (Xpair r)).prod := by simp only [Matrix.mul_assoc]
      _ = (fixL.map fun r ↦ NormedSpace.exp (Xfix r)).prod *
            (fixL.map fun r ↦ NormedSpace.exp (Zfix r)).prod *
            (((pairL.map fun r ↦ NormedSpace.exp (Xpair r)).prod *
              (pairL.map fun r ↦ NormedSpace.exp (Zpair r)).prod) *
              (fixL.map fun r ↦ NormedSpace.exp (Xfix r)).prod) *
            (pairL.map fun r ↦ NormedSpace.exp (Xpair r)).prod := by
            rw [hc1.eq]; simp only [Matrix.mul_assoc]
      _ = ((fixL.map fun r ↦ NormedSpace.exp (Xfix r)).prod *
            (fixL.map fun r ↦ NormedSpace.exp (Zfix r)).prod *
            (fixL.map fun r ↦ NormedSpace.exp (Xfix r)).prod) *
            ((pairL.map fun r ↦ NormedSpace.exp (Xpair r)).prod *
              (pairL.map fun r ↦ NormedSpace.exp (Zpair r)).prod *
              (pairL.map fun r ↦ NormedSpace.exp (Xpair r)).prod) := by
            rw [hc2.eq]; simp only [Matrix.mul_assoc]
      _ = (fixL.map Fblk).prod * (pairL.map Bblk).prod := by rw [hfix_c, hpair_c]
  have hU_fix : Commute (kaufmanSectorUnitary β J H n σ)ᴴ (fixL.map Fblk).prod := by
    rw [kaufmanSectorUnitary_def]
    have hL (l : List (Fin n)) (hl : ∀ a ∈ l, a ∈ pairL) :
        Commute ((l.map fun r ↦ kaufmanPairUnitary β J H n σ r).prod)ᴴ (fixL.map Fblk).prod := by
      induction l with
      | nil => simp [Commute.one_left]
      | cons a t ih =>
        simp only [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul]
        refine (ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx)).mul_left ?_
        have ha := hl a List.mem_cons_self
        rw [kaufmanPairUnitary_eq_pairAlgHom β J H σ (hpair_ne a ha), pairAlgHom_conjTranspose]
        refine Commute.list_prod_right _ _ fun _ hm ↦ ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
        have hce (c : ℂ) :
            Commute (pairAlgHom σ (hpair_ne a ha) (star 1, (pairU2 β J H (kaufmanAngle n σ a))ᴴ))
              (NormedSpace.exp (c • ((2 : ℂ) • kaufmanNum n σ b - 1))) := by
          have hsq : ((2 : ℂ) • kaufmanNum n σ b - 1) * ((2 : ℂ) • kaufmanNum n σ b - 1) = 1 := by
            simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
              kaufmanNum_mul_self]; module
          rw [matrix_exp_smul_of_sq_eq_one hsq]
          exact ((Commute.one_right _).smul_right _).add_right
            ((((commute_kaufmanNum_pairAlgHom σ (hpair_ne a ha)
              (hfix_disj b hb a ha).1 (hfix_disj b hb a ha).2 _).symm.smul_right _).sub_right
              (Commute.one_right _)).smul_right _)
        exact ((hce _).mul_right (hce _)).mul_right (hce _)
    exact hL pairL fun _ h ↦ h
  have hF_eval (r : Fin n) (hr : r ∈ fixL) :
      Fblk r = NormedSpace.exp (((kaufmanSignedGamma β J H n σ r / 2 : ℝ) : ℂ) •
        ((2 : ℂ) • kaufmanNum n σ r - 1)) := by
    dsimp only [Fblk, Xfix, Zfix]
    rw [← Matrix.exp_add_of_commute _ _ (hcomm_num r r _ _),
      ← Matrix.exp_add_of_commute _ _ ((hcomm_num r r _ _).add_left (hcomm_num r r _ _)),
      ← add_smul, ← add_smul]
    congr 2
    have hcoeff : ω / 2 + -(η * Real.cos (kaufmanAngle n σ r)) + ω / 2 =
        kaufmanSignedGamma β J H n σ r / 2 := by
      rw [kaufmanSignedGamma_def]
      split_ifs with h0
      · rcases h0 with ⟨hσ, hr0⟩
        have hθ : kaufmanAngle n σ r = 0 := by cases σ <;> simp [kaufmanAngle_def, hr0] at hσ ⊢
        rw [hθ, Real.cos_zero]; dsimp [ω, η]; ring
      · have hθ : kaufmanAngle n σ r = Real.pi := by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
          have hrv := congrArg Fin.val (hfix_eq r hr)
          have hrlt := r.isLt
          cases σ
          · have hr0 : r.val ≠ 0 := fun h ↦ h0 ⟨rfl, h⟩
            simp only [kaufmanRefl_def, Bool.false_eq_true, ↓reduceIte, hr0, ↓reduceDIte] at hrv
            simp only [kaufmanAngle_def, Bool.false_eq_true, ↓reduceIte]
            have h2r : 2 * (r.val : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : 2 * r.val = n)
            rw [h2r]; field_simp [hn0]
          · simp only [kaufmanRefl_def, ↓reduceIte] at hrv
            simp only [kaufmanAngle_def, ↓reduceIte]
            have h2r : 2 * (r.val : ℝ) + 1 = (n : ℝ) := by
              exact_mod_cast (by omega : 2 * r.val + 1 = n)
            rw [h2r]; field_simp [hn0]
        have hpos : 0 ≤ 2 * ω + 2 * η := by
          linarith [omega2DApprox_pos hβJ H, eta2D_pos_of_mul_pos hβJ H]
        have hge : 2 * ω + 2 * η = kaufmanGamma β J H Real.pi := by
          rw [← Real.arcosh_cosh hpos, ← Real.arcosh_cosh (kaufmanGamma_nonneg hβJ H Real.pi)]
          congr 1; rw [Real.cosh_add, (cosh_kaufmanGamma hβJ H Real.pi).1, Real.cos_pi]; ring
        rw [hθ, Real.cos_pi, ← hge]; ring
    rw [← Complex.ofReal_add, ← Complex.ofReal_add, hcoeff]
  have hB_eval (r : Fin n) (hr : r ∈ pairL) :
      (kaufmanPairUnitary β J H n σ r)ᴴ * Bblk r * kaufmanPairUnitary β J H n σ r =
        NormedSpace.exp ((kaufmanGamma β J H (kaufmanAngle n σ r) : ℂ) •
          (kaufmanNum n σ r + kaufmanNum n σ (kaufmanRefl n σ r) - 1)) := by
    have hmem := kaufmanAngle_mem_Ioo_of_lt_refl (hpair_lt r hr)
    have hsin := Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2
    rw [kaufmanPairUnitary_eq_pairAlgHom β J H σ (hpair_ne r hr), pairAlgHom_conjTranspose,
      hBblk_hom r hr, ← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, star_one, one_mul,
      one_mul, pairU2_conj_block hβJ H _ hsin, ← pairAlgHom_exp σ (hpair_ne r hr)]
    congr 1
    rw [show ((0 : ℂ), (kaufmanGamma β J H (kaufmanAngle n σ r) : ℂ) • pauliBoolZ) =
      (kaufmanGamma β J H (kaufmanAngle n σ r) : ℂ) • ((0 : ℂ), pauliBoolZ) from
        Prod.ext (smul_zero _).symm rfl, map_smul, (pairAlgHom_pauli σ (hpair_ne r hr)).1]
  have hU_P : Commute (kaufmanSectorUnitary β J H n σ)ᴴ (sectorProj n σ) := by
    have hP : (sectorProj n σ)ᴴ = sectorProj n σ := by
      rw [sectorProj_def]; cases σ <;>
        simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, spinFlipOp_conjTranspose]
    have h := congrArg conjTranspose (commute_sectorProj_kaufmanSectorUnitary β J H n σ).eq
    simpa [Matrix.conjTranspose_mul, hP, Commute, SemiconjBy] using h
  rw [transfer2DApproxSym_def, mul_smul_comm, mul_smul_comm, smul_mul_assoc]
  congr 1
  have hstep1 : sectorProj n σ * (V1Half ω n *
      (List.ofFn fun k : Fin n ↦
        NormedSpace.exp ((η : ℂ) • (pauliZSite k * pauliZSite (cyclicSucc n k)))).prod *
      V1Half ω n) =
      sectorProj n σ * ((fixL.map Fblk).prod * (pairL.map Bblk).prod) := by
    calc
      sectorProj n σ * (V1Half ω n *
          (List.ofFn fun k : Fin n ↦
            NormedSpace.exp ((η : ℂ) • (pauliZSite k * pauliZSite (cyclicSucc n k)))).prod *
          V1Half ω n)
        = (sectorProj n σ * V1Half ω n) *
            (List.ofFn fun k : Fin n ↦
              NormedSpace.exp ((η : ℂ) • (pauliZSite k * pauliZSite (cyclicSucc n k)))).prod *
            V1Half ω n := by simp only [Matrix.mul_assoc]
      _ = V1Half ω n * (sectorProj n σ *
            (List.ofFn fun k : Fin n ↦
              NormedSpace.exp ((η : ℂ) • (pauliZSite k * pauliZSite (cyclicSucc n k)))).prod) *
            V1Half ω n := by
            rw [(commute_sectorProj_V1Half ω n σ).eq]; simp only [Matrix.mul_assoc]
      _ = V1Half ω n * (sectorProj n σ * NormedSpace.exp ((η : ℂ) • kaufmanZBondSum n σ)) *
            V1Half ω n := by rw [sectorProj_mul_prod_exp_pauliZSite]
      _ = (V1Half ω n * sectorProj n σ) * NormedSpace.exp ((η : ℂ) • kaufmanZBondSum n σ) *
            V1Half ω n := by simp only [Matrix.mul_assoc]
      _ = sectorProj n σ * (V1Half ω n * NormedSpace.exp ((η : ℂ) • kaufmanZBondSum n σ) *
            V1Half ω n) := by
            rw [← (commute_sectorProj_V1Half ω n σ).eq]; simp only [Matrix.mul_assoc]
      _ = sectorProj n σ * ((fixL.map Fblk).prod * (pairL.map Bblk).prod) := by rw [hcore]
  have hstep2 :
      (kaufmanSectorUnitary β J H n σ)ᴴ *
          (sectorProj n σ * ((fixL.map Fblk).prod * (pairL.map Bblk).prod)) *
          kaufmanSectorUnitary β J H n σ =
        sectorProj n σ * ((fixL.map Fblk).prod *
          ((kaufmanSectorUnitary β J H n σ)ᴴ * (pairL.map Bblk).prod *
            kaufmanSectorUnitary β J H n σ)) := by
    calc
      (kaufmanSectorUnitary β J H n σ)ᴴ *
          (sectorProj n σ * ((fixL.map Fblk).prod * (pairL.map Bblk).prod)) *
          kaufmanSectorUnitary β J H n σ
        = ((kaufmanSectorUnitary β J H n σ)ᴴ * sectorProj n σ) *
            (fixL.map Fblk).prod * (pairL.map Bblk).prod *
            kaufmanSectorUnitary β J H n σ := by simp only [Matrix.mul_assoc]
      _ = sectorProj n σ * ((kaufmanSectorUnitary β J H n σ)ᴴ * (fixL.map Fblk).prod) *
            (pairL.map Bblk).prod * kaufmanSectorUnitary β J H n σ := by
            rw [hU_P.eq]; simp only [Matrix.mul_assoc]
      _ = sectorProj n σ * ((fixL.map Fblk).prod *
            ((kaufmanSectorUnitary β J H n σ)ᴴ * (pairL.map Bblk).prod *
              kaufmanSectorUnitary β J H n σ)) := by
            rw [hU_fix.eq]; simp only [Matrix.mul_assoc]
  rw [hstep1, hstep2]
  congr 1
  have hpair_conj :
      (kaufmanSectorUnitary β J H n σ)ᴴ * (pairL.map Bblk).prod *
          kaufmanSectorUnitary β J H n σ =
        (pairL.map fun r ↦ NormedSpace.exp ((kaufmanGamma β J H (kaufmanAngle n σ r) : ℂ) •
          (kaufmanNum n σ r + kaufmanNum n σ (kaufmanRefl n σ r) - 1))).prod := by
    have hpc (a : Fin n) (ha : a ∈ pairL) (b : Fin n) (hb : b ∈ pairL) (hab : a ≠ b)
        (p q : ℂ × Matrix Bool Bool ℂ) :
        Commute (pairAlgHom σ (hpair_ne a ha) p) (pairAlgHom σ (hpair_ne b hb) q) := by
      have ⟨h1, h2, h3, h4⟩ := pair_disjoint_of_ne (hpair_lt a ha) (hpair_lt b hb) hab
      exact commute_pairAlgHom σ (hpair_ne a ha) (hpair_ne b hb) h1 h2 h3 h4 p q
    rw [kaufmanSectorUnitary_def, list_prod_conj_comm hpair_nodup _ Bblk
      (fun a ha b hb hab ↦ by
        rw [kaufmanPairUnitary_eq_pairAlgHom β J H σ (hpair_ne a ha), hBblk_hom b hb]
        exact hpc a ha b hb hab _ _)
      (fun a ha b hb hab ↦ by
        rw [kaufmanPairUnitary_eq_pairAlgHom β J H σ (hpair_ne a ha), pairAlgHom_conjTranspose,
          hBblk_hom b hb]
        exact hpc a ha b hb hab _ _)
      (fun a ha b hb hab ↦ by
        rw [kaufmanPairUnitary_eq_pairAlgHom β J H σ (hpair_ne a ha), pairAlgHom_conjTranspose,
          kaufmanPairUnitary_eq_pairAlgHom β J H σ (hpair_ne b hb)]
        exact hpc a ha b hb hab _ _)
      (fun a ha b hb hab ↦ by
        rw [kaufmanPairUnitary_eq_pairAlgHom β J H σ (hpair_ne a ha), pairAlgHom_conjTranspose,
          kaufmanPairUnitary_eq_pairAlgHom β J H σ (hpair_ne b hb), pairAlgHom_conjTranspose]
        exact hpc a ha b hb hab _ _)]
    exact congrArg List.prod (List.map_congr_left hB_eval)
  rw [hpair_conj, List.map_congr_left hF_eval, List.ofFn_eq_map,
    list_prod_exp_eq_exp_sum (List.nodup_finRange n) _ (fun a _ b _ ↦ hcomm_num a b _ _),
    List.toFinset_finRange,
    list_prod_exp_eq_exp_sum hfix_nodup _ (fun a _ b _ ↦ hcomm_num a b _ _),
    list_prod_exp_eq_exp_sum hpair_nodup _ (fun a _ b _ ↦ by
      have hNN (x y : Fin n) := commute_kaufmanNum n σ x y
      exact (((((hNN a b).add_right (hNN a _)).sub_right (Commute.one_right _)).add_left
        (((hNN _ b).add_right (hNN _ _)).sub_right (Commute.one_right _))).sub_left
          (Commute.one_left _)).smul_left _ |>.smul_right _),
    ← Matrix.exp_add_of_commute _ _ (Commute.sum_left _ _ _ fun a _ ↦
      Commute.sum_right _ _ _ fun b _ ↦ by
        have h1 := ((commute_kaufmanNum n σ a b).smul_left (2 : ℂ)).sub_left (Commute.one_left _)
        have h2 := ((commute_kaufmanNum n σ a (kaufmanRefl n σ b)).smul_left (2 : ℂ)).sub_left
          (Commute.one_left _)
        exact (((h1.add_right h2).sub_right (Commute.one_right _)).smul_left _).smul_right _)]
  congr 1; rw [sum_univ_split_kaufmanRefl n σ]; congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hlt_r := hpair_lt r (List.mem_toFinset.mp hr)
  have hne0 : ¬ (!σ ∧ r.val = 0) := fun ⟨hσ, h0⟩ ↦ by
    cases σ <;> simp [kaufmanRefl_def, h0] at hσ hlt_r
  have hne0' : ¬ (!σ ∧ (kaufmanRefl n σ r).val = 0) := fun ⟨hσ, h0⟩ ↦ by omega
  rw [kaufmanSignedGamma_def, kaufmanSignedGamma_def]
  simp only [hne0, hne0', ↓reduceIte]
  rw [kaufmanGamma_def, kaufmanGamma_def, cos_kaufmanAngle_kaufmanRefl]
  push_cast; module

end Papers.arxiv_2607_16735
