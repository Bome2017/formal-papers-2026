module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Pak, Daniel Soskin, "Quantum
   determinants in polynomial time", arXiv:2607.13186 (v1), https://arxiv.org/abs/2607.13186v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13186.QuantumMatrices
public import Papers.arxiv_2607_13186.Clows

/-!
# Clow Weights, the Factorization Lemma, and Moore and Valiant Determinants

This module formalizes matrix weights and multiparameter $\mathbf{q}$-weights of clows and clow
sequences, the single-clow $\mathbf{q}$-weight formula, the Factorization Lemma, the
single-parameter $q$-weight identity, Moore and Valiant determinants and permanents together with
their $q$-, $\mathbf{q}$-, and biparameter deformations, homomorphism naturality, order-embedding
pullbacks, and the decomposition into cycle decompositions and defected clow sequences under
standard Lean axioms.

## Main declarations

- `clowWeight`, `clowSeqWeight`, `clowBqWeight`, `clowSeqBqWeight`, `clowSeqBiparamWeight`:
  clow and clow-sequence matrix and multiparameter/biparameter weights.
- `clowBqWeight_eq_prod_tail`, `clowBqWeight_eq_prod_fin_tail`: single-clow $\mathbf{q}$-weight
  formula.
- `clowSeqBqWeight_eq_prod`, `clowSeqBqWeight_eq_listProd_clowBqWeight`: Factorization Lemma.
- `clowSeqBqWeight_constParam`: single-parameter $q$-weight identity.
- `mdet`, `mdetSingle`, `mdetQ`, `mdetBiparam`, `mper`, `vdet`, `vdetSingle`, `vdetQ`, `vper`,
  `defectedSignedSum`, `defectedSignedBqSum`: Moore and Valiant determinants, permanents,
  specializations at $q = -1$, and defected decompositions
  (`vdet_eq_mdet_add_defected`, `vdetQ_eq_mdetQ_add_defected`).

## Source correspondence

Formalizes `arXiv:2607.13186v1` (`main.tex`): `\label{ss:def-Moore}` (`eq:Mdet`, `eq:q-weight`,
`eq:q-Mdet`, `eq:bq-weight`, `eq:bq-Mdet`), `\label{ss:def-Val}` (`eq:Vdet`, `eq:q-Vdet`,
`eq:bq-Vdet`), `\label{ss:def-per}` (`eq:MVper`, `eq:det-per`), and `\label{s:factorization}`
(`l:q-weight of clow`, `l:factorization`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13186

/-! ### Clow and clow-sequence word weights -/

private theorem matrixWordProd_flatten {A : Type*} [Semiring A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) (xss : List (List (Fin n × Fin n))) :
    matrixWordProd M xss.flatten = (xss.map (matrixWordProd M)).prod := by
  induction xss with | nil => simp | cons xs xss ih => simp [ih]

private theorem matrixWordProd_map_prodMap {A : Type*} [Semiring A] {m n : ℕ}
    (ι₁ ι₂ : Fin m → Fin n) (M : Matrix (Fin n) (Fin n) A) (arcs : List (Fin m × Fin m)) :
    matrixWordProd M (arcs.map (Prod.map ι₁ ι₂)) = matrixWordProd (M.submatrix ι₁ ι₂) arcs := by
  rw [matrixWordProd_def, matrixWordProd_def, List.map_map]; rfl

section ClowWeights

variable {A : Type*} [Semiring A] {n : ℕ}

/-- Ordered entry product $\mathrm{weight}(C) = a_{c_1 c_2} \cdots a_{c_\ell c_1}$ of a clow. -/
def clowWeight (M : Matrix (Fin n) (Fin n) A) (C : Clow n) : A := matrixWordProd M C.arcs
theorem clowWeight_def (M : Matrix (Fin n) (Fin n) A) (C : Clow n) :
    clowWeight M C = matrixWordProd M C.arcs := by rfl

/-- The weight of a clow equals the matrix biword product of its column and row words. -/
theorem clowWeight_eq_biwordProd (M : Matrix (Fin n) (Fin n) A) (C : Clow n) :
    clowWeight M C = biwordProd M C.lambdaWord C.muWord := by
  rw [clowWeight_def, biwordProd_def, Clow.arcs_def]

/-- A length-one clow on vertex `a` has weight `M a a`. -/
theorem clowWeight_of_verts_singleton (M : Matrix (Fin n) (Fin n) A) {C : Clow n} {a : Fin n}
    (h : C.verts = [a]) : clowWeight M C = M a a := by
  have hcons := C.verts_eq_head_cons_tail; rw [h] at hcons
  obtain ⟨rfl, htl⟩ := List.cons.inj hcons.symm
  rw [clowWeight_eq_biwordProd, Clow.lambdaWord_def, Clow.muWord_def, h, htl, List.nil_append,
    biwordProd_cons, biwordProd_nil_left, mul_one]

/-- Pulling back `clowWeight` along `ι : Fin m ↪o Fin n` restricts `M` to `M.submatrix ι ι`. -/
theorem clowWeight_mapOrderEmb {m : ℕ} (ι : Fin m ↪o Fin n) (M : Matrix (Fin n) (Fin n) A)
    (C : Clow m) : clowWeight M (C.mapOrderEmb ι) = clowWeight (M.submatrix ι ι) C := by
  rw [clowWeight_def, clowWeight_def, Clow.arcs_mapOrderEmb, matrixWordProd_map_prodMap]

/-- Ordered entry product $\mathrm{weight}(\mathbf{C})$ along the arcs of a clow sequence. -/
def clowSeqWeight (M : Matrix (Fin n) (Fin n) A) (C : ClowSeq n) : A := matrixWordProd M C.arcs
theorem clowSeqWeight_def (M : Matrix (Fin n) (Fin n) A) (C : ClowSeq n) :
    clowSeqWeight M C = matrixWordProd M C.arcs := by rfl

/-- The weight of a clow sequence equals the biword product of its column and row words. -/
theorem clowSeqWeight_eq_biwordProd (M : Matrix (Fin n) (Fin n) A) (C : ClowSeq n) :
    clowSeqWeight M C = biwordProd M C.lambdaWord C.muWord := by
  rw [clowSeqWeight_def, biwordProd_def, C.arcs_eq_zip]

/-- The weight of a clow sequence factors as the ordered product of its clow weights. -/
theorem clowSeqWeight_eq_listProd_clowWeight (M : Matrix (Fin n) (Fin n) A) (C : ClowSeq n) :
    clowSeqWeight M C = (C.clows.map (clowWeight M)).prod := by
  rw [clowSeqWeight_def, ClowSeq.arcs_def, matrixWordProd_flatten, List.map_map]; rfl

/-- An empty clow sequence has weight `1`. -/
theorem clowSeqWeight_of_clows_nil (M : Matrix (Fin n) (Fin n) A) {C : ClowSeq n}
    (h : C.clows = []) : clowSeqWeight M C = 1 := by
  rw [clowSeqWeight_eq_listProd_clowWeight, h, List.map_nil, List.prod_nil]

/-- A single-clow sequence has weight equal to that clow's weight. -/
theorem clowSeqWeight_of_clows_singleton (M : Matrix (Fin n) (Fin n) A) {C : ClowSeq n}
    {c : Clow n} (h : C.clows = [c]) : clowSeqWeight M C = clowWeight M c := by
  rw [clowSeqWeight_eq_listProd_clowWeight, h, List.map_singleton, List.prod_singleton]

/-- Concatenating constituent clow lists multiplies `clowSeqWeight`. -/
theorem clowSeqWeight_of_clows_append (M : Matrix (Fin n) (Fin n) A) {C C₁ C₂ : ClowSeq n}
    (h : C.clows = C₁.clows ++ C₂.clows) :
    clowSeqWeight M C = clowSeqWeight M C₁ * clowSeqWeight M C₂ := by
  rw [clowSeqWeight_eq_listProd_clowWeight, h, List.map_append, List.prod_append,
    ← clowSeqWeight_eq_listProd_clowWeight, ← clowSeqWeight_eq_listProd_clowWeight]

/-- Pulling back `clowSeqWeight` along `ι : Fin m ↪o Fin n` restricts `M` to `M.submatrix ι ι`. -/
theorem clowSeqWeight_mapOrderEmb {m : ℕ} (ι : Fin m ↪o Fin n) (M : Matrix (Fin n) (Fin n) A)
    (C : ClowSeq m) : clowSeqWeight M (C.mapOrderEmb ι) = clowSeqWeight (M.submatrix ι ι) C := by
  rw [clowSeqWeight_def, clowSeqWeight_def, ClowSeq.arcs_mapOrderEmb, matrixWordProd_map_prodMap]

end ClowWeights

section SemiringHomWeights

variable {A B F : Type*} [Semiring A] [Semiring B] [FunLike F A B] [RingHomClass F A B] {n : ℕ}

/-- Ring and algebra homomorphisms commute with `clowWeight`. -/
theorem map_clowWeight (φ : F) (M : Matrix (Fin n) (Fin n) A) (C : Clow n) :
    φ (clowWeight M C) = clowWeight (M.map φ) C := by
  rw [clowWeight_def, clowWeight_def, map_matrixWordProd]

/-- Ring and algebra homomorphisms commute with `clowSeqWeight`. -/
theorem map_clowSeqWeight (φ : F) (M : Matrix (Fin n) (Fin n) A) (C : ClowSeq n) :
    φ (clowSeqWeight M C) = clowSeqWeight (M.map φ) C := by
  rw [clowSeqWeight_def, clowSeqWeight_def, map_matrixWordProd]

end SemiringHomWeights

/-! ### Multiparameter and biparameter clow weights -/

section ClowBqWeights

variable {𝕜 A B : Type*} [Field 𝕜] [Ring A] [Ring B] [Algebra 𝕜 A] [Algebra 𝕜 B] {n : ℕ}

/-- Multiparameter $\mathbf{q}$-weight $\mathrm{weight}_{\mathbf{q}}(C)$ of a single clow. -/
def clowBqWeight (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) (C : Clow n) : A :=
  bqWordWeight q M C.lambdaWord C.muWord
theorem clowBqWeight_def (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) (C : Clow n) :
    clowBqWeight q M C = bqWordWeight q M C.lambdaWord C.muWord := by rfl

/-- Scalar-multiple expansion of `clowBqWeight` in terms of `clowWeight`. -/
theorem clowBqWeight_eq_smul_clowWeight (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A)
    (C : Clow n) :
    clowBqWeight q M C =
      (bqInvProd q C.lambdaWord * (bqInvProd q C.muWord)⁻¹) • clowWeight M C := by
  rw [clowBqWeight_def, bqWordWeight_def, clowWeight_eq_biwordProd]

/-- A length-one clow on vertex `a` has $\mathbf{q}$-weight `M a a`. -/
theorem clowBqWeight_of_verts_singleton (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A)
    {C : Clow n} {a : Fin n} (h : C.verts = [a]) : clowBqWeight q M C = M a a := by
  have hcons := C.verts_eq_head_cons_tail; rw [h] at hcons
  obtain ⟨rfl, htl⟩ := List.cons.inj hcons.symm
  rw [clowBqWeight_eq_smul_clowWeight, Clow.lambdaWord_def, Clow.muWord_def, h, htl,
    List.nil_append, bqInvProd_singleton, inv_one, mul_one, one_smul,
    clowWeight_of_verts_singleton M h]

@[simp] theorem clowBqWeight_oneParam (M : Matrix (Fin n) (Fin n) A) (C : Clow n) :
    clowBqWeight (oneParam n : StrictPair n → 𝕜) M C = clowWeight M C := by
  rw [clowBqWeight_eq_smul_clowWeight, bqInvProd_oneParam, bqInvProd_oneParam, inv_one, mul_one,
    one_smul]

/-- Algebra homomorphisms commute with `clowBqWeight`. -/
theorem map_clowBqWeight (φ : A →ₐ[𝕜] B) (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A)
    (C : Clow n) : φ (clowBqWeight q M C) = clowBqWeight q (M.map φ) C := by
  rw [clowBqWeight_def, clowBqWeight_def, map_bqWordWeight]

/-- Pulling back `clowBqWeight` along `ι : Fin m ↪o Fin n` pulls back `q` via `pullbackParam ι`
and restricts `M` to `M.submatrix ι ι`. -/
theorem clowBqWeight_mapOrderEmb {m : ℕ} (ι : Fin m ↪o Fin n) (q : StrictPair n → 𝕜)
    (M : Matrix (Fin n) (Fin n) A) (C : Clow m) :
    clowBqWeight q M (C.mapOrderEmb ι) =
      clowBqWeight (pullbackParam ι q) (M.submatrix ι ι) C := by
  rw [clowBqWeight_eq_smul_clowWeight, clowBqWeight_eq_smul_clowWeight,
    Clow.lambdaWord_mapOrderEmb, Clow.muWord_mapOrderEmb, bqInvProd_map_orderEmb,
    bqInvProd_map_orderEmb, clowWeight_mapOrderEmb]

/-- Multiparameter $\mathbf{q}$-weight $\mathrm{weight}_{\mathbf{q}}(\mathbf{C})$ of a clow
sequence. -/
def clowSeqBqWeight (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) (C : ClowSeq n) : A :=
  bqWordWeight q M C.lambdaWord C.muWord
theorem clowSeqBqWeight_def (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A)
    (C : ClowSeq n) : clowSeqBqWeight q M C = bqWordWeight q M C.lambdaWord C.muWord := by rfl

/-- Scalar-multiple expansion of `clowSeqBqWeight` in terms of `clowSeqWeight`. -/
theorem clowSeqBqWeight_eq_smul_clowSeqWeight (q : StrictPair n → 𝕜)
    (M : Matrix (Fin n) (Fin n) A) (C : ClowSeq n) :
    clowSeqBqWeight q M C =
      (bqInvProd q C.lambdaWord * (bqInvProd q C.muWord)⁻¹) • clowSeqWeight M C := by
  rw [clowSeqBqWeight_def, bqWordWeight_def, clowSeqWeight_eq_biwordProd]

@[simp] theorem clowSeqBqWeight_oneParam (M : Matrix (Fin n) (Fin n) A) (C : ClowSeq n) :
    clowSeqBqWeight (oneParam n : StrictPair n → 𝕜) M C = clowSeqWeight M C := by
  rw [clowSeqBqWeight_eq_smul_clowSeqWeight, bqInvProd_oneParam, bqInvProd_oneParam, inv_one,
    mul_one, one_smul]

/-- An empty clow sequence has $\mathbf{q}$-weight `1`. -/
theorem clowSeqBqWeight_of_clows_nil (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A)
    {C : ClowSeq n} (h : C.clows = []) : clowSeqBqWeight q M C = 1 := by
  rw [clowSeqBqWeight_eq_smul_clowSeqWeight, ClowSeq.lambdaWord_def, ClowSeq.muWord_def, h,
    List.map_nil, List.map_nil, List.flatten_nil, bqInvProd_nil, inv_one, mul_one, one_smul,
    clowSeqWeight_of_clows_nil M h]

/-- A single-clow sequence has $\mathbf{q}$-weight equal to that clow's $\mathbf{q}$-weight. -/
theorem clowSeqBqWeight_of_clows_singleton (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A)
    {C : ClowSeq n} {c : Clow n} (h : C.clows = [c]) :
    clowSeqBqWeight q M C = clowBqWeight q M c := by
  rw [clowSeqBqWeight_def, clowBqWeight_def, ClowSeq.lambdaWord_def, ClowSeq.muWord_def, h,
    List.map_singleton, List.map_singleton, List.flatten_singleton, List.flatten_singleton]

/-- Algebra homomorphisms commute with `clowSeqBqWeight`. -/
theorem map_clowSeqBqWeight (φ : A →ₐ[𝕜] B) (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A)
    (C : ClowSeq n) : φ (clowSeqBqWeight q M C) = clowSeqBqWeight q (M.map φ) C := by
  rw [clowSeqBqWeight_def, clowSeqBqWeight_def, map_bqWordWeight]

/-- Pulling back `clowSeqBqWeight` along `ι : Fin m ↪o Fin n` pulls back `q` via
`pullbackParam ι` and restricts `M` to `M.submatrix ι ι`. -/
theorem clowSeqBqWeight_mapOrderEmb {m : ℕ} (ι : Fin m ↪o Fin n) (q : StrictPair n → 𝕜)
    (M : Matrix (Fin n) (Fin n) A) (C : ClowSeq m) :
    clowSeqBqWeight q M (C.mapOrderEmb ι) =
      clowSeqBqWeight (pullbackParam ι q) (M.submatrix ι ι) C := by
  rw [clowSeqBqWeight_eq_smul_clowSeqWeight, clowSeqBqWeight_eq_smul_clowSeqWeight,
    ClowSeq.lambdaWord_mapOrderEmb, ClowSeq.muWord_mapOrderEmb, bqInvProd_map_orderEmb,
    bqInvProd_map_orderEmb, clowSeqWeight_mapOrderEmb]

/-- Biparameter $(\mathbf{p}, \mathbf{q})$-weight of a clow sequence separating `p` and `q`. -/
def clowSeqBiparamWeight (p q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A)
    (C : ClowSeq n) : A := biparamWordWeight p q M C.lambdaWord C.muWord
theorem clowSeqBiparamWeight_def (p q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A)
    (C : ClowSeq n) :
    clowSeqBiparamWeight p q M C = biparamWordWeight p q M C.lambdaWord C.muWord := by rfl

@[simp] theorem clowSeqBiparamWeight_self (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A)
    (C : ClowSeq n) : clowSeqBiparamWeight q q M C = clowSeqBqWeight q M C := by
  rw [clowSeqBiparamWeight_def, clowSeqBqWeight_def, biparamWordWeight_self]

/-- Scalar-multiple expansion of `clowSeqBiparamWeight` in terms of `clowSeqWeight`. -/
theorem clowSeqBiparamWeight_eq_smul_clowSeqWeight (p q : StrictPair n → 𝕜)
    (M : Matrix (Fin n) (Fin n) A) (C : ClowSeq n) :
    clowSeqBiparamWeight p q M C =
      (bqInvProd p C.lambdaWord * (bqInvProd q C.muWord)⁻¹) • clowSeqWeight M C := by
  rw [clowSeqBiparamWeight_def, biparamWordWeight_def, clowSeqWeight_eq_biwordProd]

theorem clowSeqBiparamWeight_oneParam (M : Matrix (Fin n) (Fin n) A) (C : ClowSeq n) :
    clowSeqBiparamWeight (oneParam n : StrictPair n → 𝕜) (oneParam n) M C =
      clowSeqWeight M C := by
  rw [clowSeqBiparamWeight_self, clowSeqBqWeight_oneParam]

/-- Algebra homomorphisms commute with `clowSeqBiparamWeight`. -/
theorem map_clowSeqBiparamWeight (φ : A →ₐ[𝕜] B) (p q : StrictPair n → 𝕜)
    (M : Matrix (Fin n) (Fin n) A) (C : ClowSeq n) :
    φ (clowSeqBiparamWeight p q M C) = clowSeqBiparamWeight p q (M.map φ) C := by
  rw [clowSeqBiparamWeight_def, clowSeqBiparamWeight_def, map_biparamWordWeight]

/-- Pulling back `clowSeqBiparamWeight` along `ι : Fin m ↪o Fin n` pulls back both `p` and `q`
via `pullbackParam ι` and restricts `M` to `M.submatrix ι ι`. -/
theorem clowSeqBiparamWeight_mapOrderEmb {m : ℕ} (ι : Fin m ↪o Fin n) (p q : StrictPair n → 𝕜)
    (M : Matrix (Fin n) (Fin n) A) (C : ClowSeq m) :
    clowSeqBiparamWeight p q M (C.mapOrderEmb ι) =
      clowSeqBiparamWeight (pullbackParam ι p) (pullbackParam ι q) (M.submatrix ι ι) C := by
  rw [clowSeqBiparamWeight_eq_smul_clowSeqWeight, clowSeqBiparamWeight_eq_smul_clowSeqWeight,
    ClowSeq.lambdaWord_mapOrderEmb, ClowSeq.muWord_mapOrderEmb, bqInvProd_map_orderEmb,
    bqInvProd_map_orderEmb, clowSeqWeight_mapOrderEmb]

end ClowBqWeights

/-! ### Single-parameter $q$-weight identities -/

section SingleParamWeight

private theorem length_le_sum_map_len {n : ℕ} :
    ∀ cs : List (Clow n), cs.length ≤ (cs.map Clow.len).sum
  | [] => le_rfl
  | c :: cs => by
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have := c.len_pos; have := length_le_sum_map_len cs; omega

private theorem flatten_lambdaWord_eq_map_head_of_sum_eq {n : ℕ} :
    ∀ cs : List (Clow n), (cs.map Clow.len).sum = cs.length →
      (cs.map Clow.lambdaWord).flatten = cs.map Clow.head
  | [], _ => rfl
  | c :: cs, hsum => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatten_cons] at hsum ⊢
      have := c.len_pos; have := length_le_sum_map_len cs
      have hc_one : c.len = 1 := by omega
      have hcs_eq : (cs.map Clow.len).sum = cs.length := by omega
      have htail_nil : c.verts.tail = [] :=
        List.eq_nil_of_length_eq_zero (by rw [List.length_tail, ← Clow.len_def, hc_one])
      have hclam : c.lambdaWord = [c.head] := by
        rw [Clow.lambdaWord_def, c.verts_eq_head_cons_tail, htail_nil]
      rw [hclam, List.singleton_append, flatten_lambdaWord_eq_map_head_of_sum_eq cs hcs_eq]

private theorem bqInvProd_constParam_clowSeq_div {𝕜 : Type*} [Field 𝕜] {n : ℕ} (q : 𝕜)
    (C : ClowSeq n) :
    bqInvProd (constParam n q) C.lambdaWord * (bqInvProd (constParam n q) C.muWord)⁻¹ =
      q ^ ((C.numClows : ℤ) - (C.totalLen : ℤ)) := by
  rw [bqInvProd_constParam, bqInvProd_constParam]
  by_cases hq : q = 0
  · subst hq
    rcases eq_or_lt_of_le C.numClows_le_totalLen with heq | hlt
    · have hlam0 : C.lambdaWord.wordInvCount = 0 := by
        rw [ClowSeq.lambdaWord_def, flatten_lambdaWord_eq_map_head_of_sum_eq C.clows heq.symm]
        exact List.wordInvCount_eq_zero_iff.mpr (C.heads_strictMono.imp le_of_lt)
      have hmu0 : C.muWord.wordInvCount = 0 := by
        rw [C.wordInvCount_muWord, hlam0, heq, Nat.sub_self]
      simp [hlam0, hmu0, heq]
    · have hd : 0 < C.totalLen - C.numClows := by omega
      have hmu_pos : C.muWord.wordInvCount ≠ 0 := by rw [C.wordInvCount_muWord]; omega
      have hexp : (C.numClows : ℤ) - (C.totalLen : ℤ) = -((C.totalLen - C.numClows : ℕ) : ℤ) := by
        omega
      rw [zero_pow hmu_pos, inv_zero, mul_zero, hexp, zpow_neg, zpow_natCast, zero_pow hd.ne',
        inv_zero]
  · rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hq]
    congr 1; have := C.wordInvCount_muWord_sub_lambdaWord; omega

variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {n : ℕ}

/-- Single-parameter $q$-weight identity for clow sequences: specializing `clowSeqBqWeight` to
`constParam n q` gives $q^{k(\mathbf{C}) - \mathrm{length}(\mathbf{C})}
\mathrm{weight}(\mathbf{C})$. -/
theorem clowSeqBqWeight_constParam (q : 𝕜) (M : Matrix (Fin n) (Fin n) A) (C : ClowSeq n) :
    clowSeqBqWeight (constParam n q) M C =
      (q ^ ((C.numClows : ℤ) - (C.totalLen : ℤ))) • clowSeqWeight M C := by
  rw [clowSeqBqWeight_eq_smul_clowSeqWeight, bqInvProd_constParam_clowSeq_div]

/-- Specializing `clowBqWeight` to `constParam n q` gives $q^{1 - \mathrm{length}(C)}
\mathrm{weight}(C)$. -/
theorem clowBqWeight_constParam (q : 𝕜) (M : Matrix (Fin n) (Fin n) A) (C : Clow n) :
    clowBqWeight (constParam n q) M C = (q ^ (1 - (C.len : ℤ))) • clowWeight M C := by
  let S : ClowSeq n := ⟨[C], by simp⟩
  have h1 := clowSeqBqWeight_constParam q M S
  rw [clowSeqBqWeight_of_clows_singleton _ _ (c := C) rfl,
    clowSeqWeight_of_clows_singleton _ (c := C) rfl] at h1
  simpa [S, ClowSeq.numClows_def, ClowSeq.totalLen_def] using h1

/-- Word-inversion difference form of the single-parameter $q$-weight identity:
$\mathrm{weight}_q(\mathbf{C}) = q^{\mathrm{inv}(\lambda^{\mathbf{C}}) -
\mathrm{inv}(\mu^{\mathbf{C}})} \mathrm{weight}(\mathbf{C})$. -/
theorem clowSeqBqWeight_constParam_eq_zpow_inv_sub (q : 𝕜) (M : Matrix (Fin n) (Fin n) A)
    (C : ClowSeq n) :
    clowSeqBqWeight (constParam n q) M C =
      (q ^ ((C.lambdaWord.wordInvCount : ℤ) - (C.muWord.wordInvCount : ℤ))) •
        clowSeqWeight M C := by
  rw [clowSeqBqWeight_constParam]; congr 2; have := C.wordInvCount_muWord_sub_lambdaWord; omega

end SingleParamWeight

/-! ### Single-clow $\mathbf{q}$-weight formula and the Factorization Lemma -/

section Factorization

/-- The head of a clow creates no inversions in $\lambda^C$, so `bqInvProd q C.lambdaWord` equals
`bqInvProd q C.verts.tail`. -/
theorem bqInvProd_clow_lambdaWord {R : Type*} [CommMonoid R] {n : ℕ} (q : StrictPair n → R)
    (C : Clow n) : bqInvProd q C.lambdaWord = bqInvProd q C.verts.tail := by
  conv_lhs => rw [Clow.lambdaWord_def, C.verts_eq_head_cons_tail, bqInvProd_cons]
  have hones : (C.verts.tail.map fun x ↦ if h : x < C.head then q ⟨(x, C.head), h⟩ else 1) =
      List.replicate C.verts.tail.length 1 :=
    List.ext_getElem (by simp) fun i hi₁ _ ↦ by
      simp only [List.length_map] at hi₁
      have hnot : ¬ C.verts.tail[i] < C.head := asymm (C.head_lt_tail _ (List.getElem_mem hi₁))
      rw [List.getElem_map, List.getElem_replicate, dite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  rw [hones, List.prod_replicate, one_pow, one_mul]

/-- Rotating a clow head to the end multiplies `bqInvProd q C.verts.tail` by the product of
$q_{c_1 c_i}$ over tail vertices. -/
theorem bqInvProd_clow_muWord {R : Type*} [CommMonoid R] {n : ℕ} (q : StrictPair n → R)
    (C : Clow n) :
    bqInvProd q C.muWord =
      bqInvProd q C.verts.tail *
        (C.verts.tail.map fun x ↦ if h : C.head < x then q ⟨(C.head, x), h⟩ else 1).prod := by
  rw [Clow.muWord_def, bqInvProd_snoc]

/-- `Fin`-indexed form of `bqInvProd_clow_muWord`. -/
theorem bqInvProd_clow_muWord_fin {R : Type*} [CommMonoid R] {n : ℕ} (q : StrictPair n → R)
    (C : Clow n) :
    bqInvProd q C.muWord =
      bqInvProd q C.verts.tail *
        ∏ i : Fin C.verts.tail.length,
          q ⟨(C.head, C.verts.tail[i]), C.head_lt_tail _ (List.getElem_mem i.isLt)⟩ := by
  rw [bqInvProd_clow_muWord]; congr 1
  conv_lhs => rw [← List.ofFn_getElem (xs := C.verts.tail)]
  rw [List.map_ofFn, List.prod_ofFn]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hlt : C.head < C.verts.tail[i.val] := C.head_lt_tail _ (List.getElem_mem i.isLt)
  simp only [Function.comp_apply, hlt, ↓reduceDIte]; rfl

private theorem list_prod_map_inv {𝕜 α : Type*} [CommGroupWithZero 𝕜] (l : List α) (f : α → 𝕜) :
    ((l.map f).prod)⁻¹ = (l.map fun x ↦ (f x)⁻¹).prod := by
  induction l with | nil => simp | cons a l ih => simp [ih, mul_comm]

private theorem crossInvProd_perm {R : Type*} [CommMonoid R] {n : ℕ} (q : StrictPair n → R)
    {u₁ u₂ v₁ v₂ : List (Fin n)} (hu : u₁.Perm u₂) (hv : v₁.Perm v₂) :
    (u₁.map fun x ↦ (v₁.map fun y ↦ if h : y < x then q ⟨(y, x), h⟩ else 1).prod).prod =
      (u₂.map fun x ↦ (v₂.map fun y ↦ if h : y < x then q ⟨(y, x), h⟩ else 1).prod).prod := by
  have hinner : (fun x ↦ (v₁.map fun y ↦ if h : y < x then q ⟨(y, x), h⟩ else 1).prod) =
      (fun x ↦ (v₂.map fun y ↦ if h : y < x then q ⟨(y, x), h⟩ else 1).prod) :=
    funext fun _ ↦ (hv.map _).prod_eq
  rw [hinner]; exact (hu.map _).prod_eq

private theorem list_prod_map_smul {𝕜 A α : Type*} [CommSemiring 𝕜] [Semiring A]
    [Algebra 𝕜 A] (l : List α) (f : α → 𝕜) (g : α → A) :
    (l.map fun x ↦ f x • g x).prod = (l.map f).prod • (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm, List.map_cons, List.prod_cons,
        List.map_cons, List.prod_cons]

section FieldFactorization

variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {n : ℕ}

/-- Scalar inversion ratio of a single clow (list-map form) for everywhere-nonzero `q`. -/
theorem bqInvProd_clow_div {q : StrictPair n → 𝕜} (hq : NonzeroParam q) (C : Clow n) :
    bqInvProd q C.lambdaWord * (bqInvProd q C.muWord)⁻¹ =
      (C.verts.tail.map fun x ↦ if h : C.head < x then (q ⟨(C.head, x), h⟩)⁻¹ else 1).prod := by
  rw [bqInvProd_clow_lambdaWord, bqInvProd_clow_muWord, mul_inv,
    mul_inv_cancel_left₀ (hq.bqInvProd_ne_zero C.verts.tail), list_prod_map_inv]
  congr 1; refine List.map_congr_left fun x _ ↦ ?_; split_ifs <;> simp

/-- Scalar inversion ratio of a single clow (`Fin`-indexed form) for everywhere-nonzero `q`. -/
theorem bqInvProd_clow_div_fin {q : StrictPair n → 𝕜} (hq : NonzeroParam q) (C : Clow n) :
    bqInvProd q C.lambdaWord * (bqInvProd q C.muWord)⁻¹ =
      ∏ i : Fin C.verts.tail.length,
        (q ⟨(C.head, C.verts.tail[i]), C.head_lt_tail _ (List.getElem_mem i.isLt)⟩)⁻¹ := by
  rw [bqInvProd_clow_lambdaWord, bqInvProd_clow_muWord_fin, mul_inv,
    mul_inv_cancel_left₀ (hq.bqInvProd_ne_zero C.verts.tail), Finset.prod_inv_distrib]

/-- Single-clow $\mathbf{q}$-weight formula (list-map form) for everywhere-nonzero `q`. -/
theorem clowBqWeight_eq_prod_tail {q : StrictPair n → 𝕜} (hq : NonzeroParam q)
    (M : Matrix (Fin n) (Fin n) A) (C : Clow n) :
    clowBqWeight q M C =
      (C.verts.tail.map fun x ↦ if h : C.head < x then (q ⟨(C.head, x), h⟩)⁻¹ else 1).prod •
        clowWeight M C := by
  rw [clowBqWeight_eq_smul_clowWeight, bqInvProd_clow_div hq]

/-- Single-clow $\mathbf{q}$-weight formula (`Fin`-indexed form) for everywhere-nonzero `q`:
$\mathrm{weight}_{\mathbf{q}}(C) = (\prod_{i=2}^\ell q_{c_1 c_i}^{-1})\,\mathrm{weight}(C)$. -/
theorem clowBqWeight_eq_prod_fin_tail {q : StrictPair n → 𝕜} (hq : NonzeroParam q)
    (M : Matrix (Fin n) (Fin n) A) (C : Clow n) :
    clowBqWeight q M C =
      (∏ i : Fin C.verts.tail.length,
        (q ⟨(C.head, C.verts.tail[i]), C.head_lt_tail _ (List.getElem_mem i.isLt)⟩)⁻¹) •
        clowWeight M C := by
  rw [clowBqWeight_eq_smul_clowWeight, bqInvProd_clow_div_fin hq]

private theorem crossInvProd_ne_zero {q : StrictPair n → 𝕜} (hq : NonzeroParam q)
    (u v : List (Fin n)) :
    (u.map fun x ↦ (v.map fun y ↦ if h : y < x then q ⟨(y, x), h⟩ else 1).prod).prod ≠ 0 := by
  have h := hq.bqInvProd_ne_zero (u ++ v)
  rw [bqInvProd_append] at h; exact right_ne_zero_of_mul h

private theorem bqInvProd_clows_div_aux {q : StrictPair n → 𝕜} (hq : NonzeroParam q) :
    ∀ cs : List (Clow n),
      bqInvProd q (cs.map Clow.lambdaWord).flatten *
          (bqInvProd q (cs.map Clow.muWord).flatten)⁻¹ =
        (cs.map fun c ↦ bqInvProd q c.lambdaWord * (bqInvProd q c.muWord)⁻¹).prod
  | [] => by simp
  | c :: cs => by
      simp only [List.map_cons, List.flatten_cons, List.prod_cons]
      rw [bqInvProd_append, bqInvProd_append]
      have hperm_cs : (cs.map Clow.lambdaWord).flatten.Perm (cs.map Clow.muWord).flatten := by
        induction cs with
        | nil => exact List.Perm.nil
        | cons d ds ih => exact d.muWord_perm_lambdaWord.symm.append ih
      have hcross := crossInvProd_perm q c.muWord_perm_lambdaWord.symm hperm_cs
      have hne := crossInvProd_ne_zero hq c.lambdaWord (cs.map Clow.lambdaWord).flatten
      rw [← hcross, mul_inv, mul_inv, ← bqInvProd_clows_div_aux hq cs]
      set X := (c.lambdaWord.map fun x ↦ ((cs.map Clow.lambdaWord).flatten.map fun y ↦
        if h : y < x then q ⟨(y, x), h⟩ else 1).prod).prod
      have hcancel : ∀ a b c' d : 𝕜,
          (a * b * X) * (c'⁻¹ * d⁻¹ * X⁻¹) = (a * c'⁻¹) * (b * d⁻¹) := fun a b c' d ↦ by
        calc (a * b * X) * (c'⁻¹ * d⁻¹ * X⁻¹) = (a * c'⁻¹) * (b * d⁻¹) * (X * X⁻¹) := by ring
          _ = (a * c'⁻¹) * (b * d⁻¹) := by rw [mul_inv_cancel₀ hne, mul_one]
      exact hcancel _ _ _ _

/-- Scalar factorization of the inversion ratio of a clow sequence (list-product form). -/
theorem bqInvProd_clowSeq_div {q : StrictPair n → 𝕜} (hq : NonzeroParam q) (C : ClowSeq n) :
    bqInvProd q C.lambdaWord * (bqInvProd q C.muWord)⁻¹ =
      (C.clows.map fun c ↦ bqInvProd q c.lambdaWord * (bqInvProd q c.muWord)⁻¹).prod := by
  rw [ClowSeq.lambdaWord_def, ClowSeq.muWord_def]; exact bqInvProd_clows_div_aux hq C.clows

/-- `Fin`-indexed form of `bqInvProd_clowSeq_div`. -/
theorem bqInvProd_clowSeq_div_fin {q : StrictPair n → 𝕜} (hq : NonzeroParam q) (C : ClowSeq n) :
    bqInvProd q C.lambdaWord * (bqInvProd q C.muWord)⁻¹ =
      ∏ k : Fin C.clows.length,
        (bqInvProd q C.clows[k].lambdaWord * (bqInvProd q C.clows[k].muWord)⁻¹) := by
  rw [bqInvProd_clowSeq_div hq]
  conv_lhs => rw [← List.ofFn_getElem (xs := C.clows)]
  rw [List.map_ofFn, List.prod_ofFn]; rfl

/-- Scalar-factorized form of the Factorization Lemma: `clowSeqBqWeight q M C` equals the product
of individual clow inversion ratios scaling `clowSeqWeight M C`. -/
theorem clowSeqBqWeight_eq_prod {q : StrictPair n → 𝕜} (hq : NonzeroParam q)
    (M : Matrix (Fin n) (Fin n) A) (C : ClowSeq n) :
    clowSeqBqWeight q M C =
      (∏ k : Fin C.clows.length,
        (bqInvProd q C.clows[k].lambdaWord * (bqInvProd q C.clows[k].muWord)⁻¹)) •
        clowSeqWeight M C := by
  rw [clowSeqBqWeight_eq_smul_clowSeqWeight, bqInvProd_clowSeq_div_fin hq]

/-- Factorization Lemma: for everywhere-nonzero `q`, the $\mathbf{q}$-weight of a clow sequence
factors as the ordered product of the $\mathbf{q}$-weights of its constituent clows. -/
theorem clowSeqBqWeight_eq_listProd_clowBqWeight {q : StrictPair n → 𝕜} (hq : NonzeroParam q)
    (M : Matrix (Fin n) (Fin n) A) (C : ClowSeq n) :
    clowSeqBqWeight q M C = (C.clows.map (clowBqWeight q M)).prod := by
  rw [clowSeqBqWeight_eq_smul_clowSeqWeight, bqInvProd_clowSeq_div hq,
    clowSeqWeight_eq_listProd_clowWeight, ← list_prod_map_smul]
  congr 1; exact List.map_congr_left fun c _ ↦ (clowBqWeight_eq_smul_clowWeight q M c).symm

/-- Concatenating constituent clow lists multiplies `clowSeqBqWeight` for nonzero `q`. -/
theorem clowSeqBqWeight_of_clows_append {q : StrictPair n → 𝕜} (hq : NonzeroParam q)
    (M : Matrix (Fin n) (Fin n) A) {C C₁ C₂ : ClowSeq n} (h : C.clows = C₁.clows ++ C₂.clows) :
    clowSeqBqWeight q M C = clowSeqBqWeight q M C₁ * clowSeqBqWeight q M C₂ := by
  rw [clowSeqBqWeight_eq_listProd_clowBqWeight hq, h, List.map_append, List.prod_append,
    ← clowSeqBqWeight_eq_listProd_clowBqWeight hq, ← clowSeqBqWeight_eq_listProd_clowBqWeight hq]

end FieldFactorization

end Factorization

/-! ### Moore and Valiant determinants, permanents, and defected sums -/

/-- Partitioning any finite sum over `ClowSeqN n` into canonical cycle decompositions
(`CycleDecomp n`) and defected clow sequences (`DefectedClowSeq n`). -/
theorem sum_clowSeqN_eq_sum_cycleDecomp_add_sum_defected {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : ClowSeqN n → M) :
    (∑ C : ClowSeqN n, f C) =
      (∑ D : CycleDecomp n, f D.1) + (∑ C : DefectedClowSeq n, f C.1) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun C : ClowSeqN n ↦ C.1.lambdaWord.Nodup)]
  congr 1
  · exact Finset.sum_subtype (Finset.univ.filter (fun C : ClowSeqN n ↦ C.1.lambdaWord.Nodup))
      (fun _ ↦ by simp) f
  · exact Finset.sum_subtype (Finset.univ.filter (fun C : ClowSeqN n ↦ ¬ C.1.lambdaWord.Nodup))
      (fun _ ↦ by simp) f

section SemiringPermanents

variable {A B F : Type*} [Semiring A] [Semiring B] [FunLike F A B] [RingHomClass F A B] {n : ℕ}

/-- Moore permanent $\mathrm{Mper}(M) = \sum_{\mathbf{C} \in \mathcal{S}_n}
\mathrm{weight}(\mathbf{C})$. -/
noncomputable def mper (M : Matrix (Fin n) (Fin n) A) : A :=
  ∑ D : CycleDecomp n, clowSeqWeight M D.1.1
theorem mper_def (M : Matrix (Fin n) (Fin n) A) :
    mper M = ∑ D : CycleDecomp n, clowSeqWeight M D.1.1 := by rfl

/-- Valiant permanent $\mathrm{Vper}(M) = \sum_{\mathbf{C} \in \mathcal{C}_n}
\mathrm{weight}(\mathbf{C})$. -/
noncomputable def vper (M : Matrix (Fin n) (Fin n) A) : A :=
  ∑ C : ClowSeqN n, clowSeqWeight M C.1
theorem vper_def (M : Matrix (Fin n) (Fin n) A) :
    vper M = ∑ C : ClowSeqN n, clowSeqWeight M C.1 := by rfl

/-- Ring homomorphisms commute with `mper`. -/
theorem map_mper (φ : F) (M : Matrix (Fin n) (Fin n) A) : φ (mper M) = mper (M.map φ) := by
  simp only [mper_def, map_sum, map_clowSeqWeight]
/-- Ring homomorphisms commute with `vper`. -/
theorem map_vper (φ : F) (M : Matrix (Fin n) (Fin n) A) : φ (vper M) = vper (M.map φ) := by
  simp only [vper_def, map_sum, map_clowSeqWeight]

end SemiringPermanents

section RingDeterminants

variable {A B F : Type*} [Ring A] [Ring B] [FunLike F A B] [RingHomClass F A B] {n : ℕ}

/-- Moore determinant $\mathrm{Mdet}(M) = \sum_{\mathbf{C} \in \mathcal{S}_n}
\mathrm{sign}(\mathbf{C})\,\mathrm{weight}(\mathbf{C})$. -/
noncomputable def mdet (M : Matrix (Fin n) (Fin n) A) : A :=
  ∑ D : CycleDecomp n, (D.1.1.sign : ℤ) • clowSeqWeight M D.1.1
theorem mdet_def (M : Matrix (Fin n) (Fin n) A) :
    mdet M = ∑ D : CycleDecomp n, (D.1.1.sign : ℤ) • clowSeqWeight M D.1.1 := by rfl

/-- Permutation-indexed expansion of `mdet` via `permEquivCycleDecomp`. -/
theorem mdet_eq_sum_perm (M : Matrix (Fin n) (Fin n) A) :
    mdet M = ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℤ) • clowSeqWeight M (permEquivCycleDecomp n σ).1.1 := by
  rw [mdet_def, ← (permEquivCycleDecomp n).sum_comp]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [sign_permEquivCycleDecomp]

/-- Valiant determinant $\mathrm{Vdet}(M) = \sum_{\mathbf{C} \in \mathcal{C}_n}
\mathrm{sign}(\mathbf{C})\,\mathrm{weight}(\mathbf{C})$. -/
noncomputable def vdet (M : Matrix (Fin n) (Fin n) A) : A :=
  ∑ C : ClowSeqN n, (C.1.sign : ℤ) • clowSeqWeight M C.1
theorem vdet_def (M : Matrix (Fin n) (Fin n) A) :
    vdet M = ∑ C : ClowSeqN n, (C.1.sign : ℤ) • clowSeqWeight M C.1 := by rfl

/-- Signed sum of weights over defected clow sequences $\mathcal{C}_n^{\circ}$. -/
noncomputable def defectedSignedSum (M : Matrix (Fin n) (Fin n) A) : A :=
  ∑ C : DefectedClowSeq n, (C.1.1.sign : ℤ) • clowSeqWeight M C.1.1
theorem defectedSignedSum_def (M : Matrix (Fin n) (Fin n) A) :
    defectedSignedSum M =
      ∑ C : DefectedClowSeq n, (C.1.1.sign : ℤ) • clowSeqWeight M C.1.1 := by rfl

/-- Decomposition of `vdet` into `mdet` plus the signed sum over defected clow sequences. -/
theorem vdet_eq_mdet_add_defected (M : Matrix (Fin n) (Fin n) A) :
    vdet M = mdet M + defectedSignedSum M := by
  rw [vdet_def, mdet_def, defectedSignedSum_def]
  exact sum_clowSeqN_eq_sum_cycleDecomp_add_sum_defected
    (fun C : ClowSeqN n ↦ (C.1.sign : ℤ) • clowSeqWeight M C.1)

/-- Ring homomorphisms commute with `mdet`. -/
theorem map_mdet (φ : F) (M : Matrix (Fin n) (Fin n) A) : φ (mdet M) = mdet (M.map φ) := by
  simp only [mdet_def, map_sum, map_zsmul, map_clowSeqWeight]
/-- Ring homomorphisms commute with `vdet`. -/
theorem map_vdet (φ : F) (M : Matrix (Fin n) (Fin n) A) : φ (vdet M) = vdet (M.map φ) := by
  simp only [vdet_def, map_sum, map_zsmul, map_clowSeqWeight]
/-- Ring homomorphisms commute with `defectedSignedSum`. -/
theorem map_defectedSignedSum (φ : F) (M : Matrix (Fin n) (Fin n) A) :
    φ (defectedSignedSum M) = defectedSignedSum (M.map φ) := by
  simp only [defectedSignedSum_def, map_sum, map_zsmul, map_clowSeqWeight]

end RingDeterminants

section FieldDeterminants

variable {𝕜 A B : Type*} [Field 𝕜] [Ring A] [Ring B] [Algebra 𝕜 A] [Algebra 𝕜 B] {n : ℕ}

/-- Single-parameter $q$-Moore determinant $\mathrm{Mdet}_q(M) = \sum_{\mathbf{C} \in
\mathcal{S}_n} \mathrm{sign}(\mathbf{C})\,q^{k(\mathbf{C}) - n}\,\mathrm{weight}(\mathbf{C})$. -/
noncomputable def mdetSingle (q : 𝕜) (M : Matrix (Fin n) (Fin n) A) : A :=
  ∑ D : CycleDecomp n,
    (D.1.1.sign : ℤ) • ((q ^ ((D.1.1.numClows : ℤ) - (n : ℤ))) • clowSeqWeight M D.1.1)
theorem mdetSingle_def (q : 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    mdetSingle q M = ∑ D : CycleDecomp n,
      (D.1.1.sign : ℤ) • ((q ^ ((D.1.1.numClows : ℤ) - (n : ℤ))) • clowSeqWeight M D.1.1) := by
  rfl

/-- Multiparameter $\mathbf{q}$-Moore determinant $\mathrm{Mdet}_{\mathbf{q}}(M) =
\sum_{\mathbf{C} \in \mathcal{S}_n} \mathrm{sign}(\mathbf{C})\,
\mathrm{weight}_{\mathbf{q}}(\mathbf{C})$. -/
noncomputable def mdetQ (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) : A :=
  ∑ D : CycleDecomp n, (D.1.1.sign : ℤ) • clowSeqBqWeight q M D.1.1
theorem mdetQ_def (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    mdetQ q M = ∑ D : CycleDecomp n, (D.1.1.sign : ℤ) • clowSeqBqWeight q M D.1.1 := by rfl

/-- Permutation-indexed expansion of `mdetQ` via `permEquivCycleDecomp`. -/
theorem mdetQ_eq_sum_perm (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    mdetQ q M = ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℤ) • clowSeqBqWeight q M (permEquivCycleDecomp n σ).1.1 := by
  rw [mdetQ_def, ← (permEquivCycleDecomp n).sum_comp]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [sign_permEquivCycleDecomp]

/-- Biparameter $(\mathbf{p}, \mathbf{q})$-Moore determinant separating `p` and `q`. -/
noncomputable def mdetBiparam (p q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) : A :=
  ∑ D : CycleDecomp n, (D.1.1.sign : ℤ) • clowSeqBiparamWeight p q M D.1.1
theorem mdetBiparam_def (p q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    mdetBiparam p q M =
      ∑ D : CycleDecomp n, (D.1.1.sign : ℤ) • clowSeqBiparamWeight p q M D.1.1 := by rfl

@[simp] theorem mdetBiparam_self (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    mdetBiparam q q M = mdetQ q M := by
  simp only [mdetBiparam_def, mdetQ_def, clowSeqBiparamWeight_self]

/-- Permutation-indexed expansion of `mdetBiparam` via `permEquivCycleDecomp`. -/
theorem mdetBiparam_eq_sum_perm (p q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    mdetBiparam p q M = ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℤ) • clowSeqBiparamWeight p q M (permEquivCycleDecomp n σ).1.1 := by
  rw [mdetBiparam_def, ← (permEquivCycleDecomp n).sum_comp]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [sign_permEquivCycleDecomp]

/-- Single-parameter $q$-Valiant determinant $\mathrm{Vdet}_q(M) = \sum_{\mathbf{C} \in
\mathcal{C}_n} \mathrm{sign}(\mathbf{C})\,q^{k(\mathbf{C}) - n}\,\mathrm{weight}(\mathbf{C})$. -/
noncomputable def vdetSingle (q : 𝕜) (M : Matrix (Fin n) (Fin n) A) : A :=
  ∑ C : ClowSeqN n,
    (C.1.sign : ℤ) • ((q ^ ((C.1.numClows : ℤ) - (n : ℤ))) • clowSeqWeight M C.1)
theorem vdetSingle_def (q : 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    vdetSingle q M = ∑ C : ClowSeqN n,
      (C.1.sign : ℤ) • ((q ^ ((C.1.numClows : ℤ) - (n : ℤ))) • clowSeqWeight M C.1) := by rfl

/-- Multiparameter $\mathbf{q}$-Valiant determinant $\mathrm{Vdet}_{\mathbf{q}}(M) =
\sum_{\mathbf{C} \in \mathcal{C}_n} \mathrm{sign}(\mathbf{C})\,
\mathrm{weight}_{\mathbf{q}}(\mathbf{C})$. -/
noncomputable def vdetQ (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) : A :=
  ∑ C : ClowSeqN n, (C.1.sign : ℤ) • clowSeqBqWeight q M C.1
theorem vdetQ_def (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    vdetQ q M = ∑ C : ClowSeqN n, (C.1.sign : ℤ) • clowSeqBqWeight q M C.1 := by rfl

/-- Signed sum of $\mathbf{q}$-weights over defected clow sequences $\mathcal{C}_n^{\circ}$. -/
noncomputable def defectedSignedBqSum (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) : A :=
  ∑ C : DefectedClowSeq n, (C.1.1.sign : ℤ) • clowSeqBqWeight q M C.1.1
theorem defectedSignedBqSum_def (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    defectedSignedBqSum q M =
      ∑ C : DefectedClowSeq n, (C.1.1.sign : ℤ) • clowSeqBqWeight q M C.1.1 := by rfl

/-- Decomposition of `vdetQ` into `mdetQ` plus the signed $\mathbf{q}$-weight sum over defected
clow sequences. -/
theorem vdetQ_eq_mdetQ_add_defected (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    vdetQ q M = mdetQ q M + defectedSignedBqSum q M := by
  rw [vdetQ_def, mdetQ_def, defectedSignedBqSum_def]
  exact sum_clowSeqN_eq_sum_cycleDecomp_add_sum_defected
    (fun C : ClowSeqN n ↦ (C.1.sign : ℤ) • clowSeqBqWeight q M C.1)

@[simp] theorem mdetQ_constParam (q : 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    mdetQ (constParam n q) M = mdetSingle q M := by
  rw [mdetQ_def, mdetSingle_def]
  exact Finset.sum_congr rfl fun D _ ↦ by rw [clowSeqBqWeight_constParam, D.1.2]
@[simp] theorem mdetSingle_one (M : Matrix (Fin n) (Fin n) A) :
    mdetSingle (1 : 𝕜) M = mdet M := by simp [mdetSingle_def, mdet_def]
@[simp] theorem mdetQ_oneParam (M : Matrix (Fin n) (Fin n) A) :
    mdetQ (oneParam n : StrictPair n → 𝕜) M = mdet M := by
  rw [oneParam_def, mdetQ_constParam, mdetSingle_one]
theorem mdetBiparam_oneParam (M : Matrix (Fin n) (Fin n) A) :
    mdetBiparam (oneParam n : StrictPair n → 𝕜) (oneParam n) M = mdet M := by
  rw [mdetBiparam_self, mdetQ_oneParam]
@[simp] theorem vdetQ_constParam (q : 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    vdetQ (constParam n q) M = vdetSingle q M := by
  rw [vdetQ_def, vdetSingle_def]
  exact Finset.sum_congr rfl fun C _ ↦ by rw [clowSeqBqWeight_constParam, C.2]
@[simp] theorem vdetSingle_one (M : Matrix (Fin n) (Fin n) A) :
    vdetSingle (1 : 𝕜) M = vdet M := by simp [vdetSingle_def, vdet_def]
@[simp] theorem vdetQ_oneParam (M : Matrix (Fin n) (Fin n) A) :
    vdetQ (oneParam n : StrictPair n → 𝕜) M = vdet M := by
  rw [oneParam_def, vdetQ_constParam, vdetSingle_one]
@[simp] theorem defectedSignedBqSum_oneParam (M : Matrix (Fin n) (Fin n) A) :
    defectedSignedBqSum (oneParam n : StrictPair n → 𝕜) M = defectedSignedSum M := by
  simp [defectedSignedBqSum_def, defectedSignedSum_def]

private theorem sign_smul_neg_one_zpow_smul (C : ClowSeqN n) (x : A) :
    (C.1.sign : ℤ) • (((-1 : 𝕜) ^ ((C.1.numClows : ℤ) - (n : ℤ))) • x) = x := by
  have hle : C.1.numClows ≤ n := C.1.numClows_le_totalLen.trans_eq C.2
  have hexp : (C.1.numClows : ℤ) - (n : ℤ) = -((n - C.1.numClows : ℕ) : ℤ) := by omega
  rw [ClowSeq.sign_def, C.2, hexp, zpow_neg, zpow_natCast, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, ← Int.cast_smul_eq_zsmul 𝕜, smul_smul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, ← inv_pow, inv_neg_one, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_smul]

/-- Evaluating `mdetSingle` at `q = -1` recovers the Moore permanent `mper`. -/
theorem mper_eq_mdetSingle_neg_one (M : Matrix (Fin n) (Fin n) A) :
    mper M = mdetSingle (-1 : 𝕜) M := by
  rw [mper_def, mdetSingle_def]
  exact Finset.sum_congr rfl fun D _ ↦ (sign_smul_neg_one_zpow_smul (𝕜 := 𝕜) D.1 _).symm
/-- Evaluating `mdetQ` at `negOneParam n` recovers the Moore permanent `mper`. -/
theorem mper_eq_mdetQ_negOneParam (M : Matrix (Fin n) (Fin n) A) :
    mper M = mdetQ (negOneParam n : StrictPair n → 𝕜) M := by
  rw [negOneParam_def, mdetQ_constParam, ← mper_eq_mdetSingle_neg_one]
/-- Evaluating `vdetSingle` at `q = -1` recovers the Valiant permanent `vper`. -/
theorem vper_eq_vdetSingle_neg_one (M : Matrix (Fin n) (Fin n) A) :
    vper M = vdetSingle (-1 : 𝕜) M := by
  rw [vper_def, vdetSingle_def]
  exact Finset.sum_congr rfl fun C _ ↦ (sign_smul_neg_one_zpow_smul (𝕜 := 𝕜) C _).symm
/-- Evaluating `vdetQ` at `negOneParam n` recovers the Valiant permanent `vper`. -/
theorem vper_eq_vdetQ_negOneParam (M : Matrix (Fin n) (Fin n) A) :
    vper M = vdetQ (negOneParam n : StrictPair n → 𝕜) M := by
  rw [negOneParam_def, vdetQ_constParam, ← vper_eq_vdetSingle_neg_one]

/-- Algebra homomorphisms commute with `mdetSingle`. -/
theorem map_mdetSingle (φ : A →ₐ[𝕜] B) (q : 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    φ (mdetSingle q M) = mdetSingle q (M.map φ) := by
  simp only [mdetSingle_def, map_sum, map_zsmul, map_smul, map_clowSeqWeight]
/-- Algebra homomorphisms commute with `mdetQ`. -/
theorem map_mdetQ (φ : A →ₐ[𝕜] B) (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    φ (mdetQ q M) = mdetQ q (M.map φ) := by
  simp only [mdetQ_def, map_sum, map_zsmul, map_clowSeqBqWeight]
/-- Algebra homomorphisms commute with `mdetBiparam`. -/
theorem map_mdetBiparam (φ : A →ₐ[𝕜] B) (p q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    φ (mdetBiparam p q M) = mdetBiparam p q (M.map φ) := by
  simp only [mdetBiparam_def, map_sum, map_zsmul, map_clowSeqBiparamWeight]
/-- Algebra homomorphisms commute with `vdetSingle`. -/
theorem map_vdetSingle (φ : A →ₐ[𝕜] B) (q : 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    φ (vdetSingle q M) = vdetSingle q (M.map φ) := by
  simp only [vdetSingle_def, map_sum, map_zsmul, map_smul, map_clowSeqWeight]
/-- Algebra homomorphisms commute with `vdetQ`. -/
theorem map_vdetQ (φ : A →ₐ[𝕜] B) (q : StrictPair n → 𝕜) (M : Matrix (Fin n) (Fin n) A) :
    φ (vdetQ q M) = vdetQ q (M.map φ) := by
  simp only [vdetQ_def, map_sum, map_zsmul, map_clowSeqBqWeight]
/-- Algebra homomorphisms commute with `defectedSignedBqSum`. -/
theorem map_defectedSignedBqSum (φ : A →ₐ[𝕜] B) (q : StrictPair n → 𝕜)
    (M : Matrix (Fin n) (Fin n) A) :
    φ (defectedSignedBqSum q M) = defectedSignedBqSum q (M.map φ) := by
  simp only [defectedSignedBqSum_def, map_sum, map_zsmul, map_clowSeqBqWeight]

end FieldDeterminants

end Papers.arxiv_2607_13186
