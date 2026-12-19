module

public import LoopSubgroups.Matrix.Defs
public import TauCeti.GroupTheory.FreeGroup.Abelianization.Representation

@[expose] public section

/-!
# The map `B : Aut(F_r) → GL_r(ℤ)` and some automorphisms of free groups

The paper's map `B` of **Definition 9**, `γ ↦ (#_{g_i} γ(g_j))_{i,j}`, is Tau Ceti's abelianization
representation `TauCeti.FreeGroup.autToGL`, built on the exponent-sum homomorphism
`FreeGroup.expSum : F_r →* ℤ^r`. The automorphism `τ_i` inverting `g_i` is Tau Ceti's
`TauCeti.FreeGroup.invertAut i`. This file adds:

* `count i w` : the paper's `#_{g_i} w`, the `i`-th coordinate of `FreeGroup.expSum w`.
* `elemAut j u` : the automorphism `g_j ↦ u g_j`, `g_k ↦ g_k` (`k ≠ j`), for a word `u` not
  involving `g_j` (**Remark 4**).
-/

open Matrix TauCeti.FreeGroup

set_option linter.unusedSectionVars false

namespace LoopSubgroups

variable {ι : Type*}

/-- `#_{g_i} w`, the exponent sum of the generator `g_i` in the word `w`. -/
def count [DecidableEq ι] (i : ι) (w : FreeGroup ι) : ℤ := (FreeGroup.expSum w).toAdd i

section

variable [DecidableEq ι]

@[simp] theorem count_of (i j : ι) : count i (FreeGroup.of j) = if i = j then 1 else 0 := by
  simp [count, Pi.single_apply]

@[simp] theorem count_mul (i : ι) (v w : FreeGroup ι) : count i (v * w) = count i v + count i w :=
  by simp [count]

@[simp] theorem count_inv (i : ι) (w : FreeGroup ι) : count i w⁻¹ = - count i w := by
  simp [count]

@[simp] theorem count_one (i : ι) : count i (1 : FreeGroup ι) = 0 := by simp [count]

@[simp] theorem count_pow (i : ι) (w : FreeGroup ι) (n : ℕ) : count i (w ^ n) = n * count i w := by
  simp [count]

/-- Words in the commutator subgroup have exponent sum zero in each generator. -/
theorem count_eq_zero_of_mem_commutator {w : FreeGroup ι} (hw : w ∈ commutator (FreeGroup ι))
    (i : ι) : count i w = 0 := by
  rw [← FreeGroup.ker_expSum, MonoidHom.mem_ker] at hw
  simp [count, hw]

end

variable [Fintype ι] [DecidableEq ι]

/-- The entries of `B(γ)` are the exponent sums `#_{g_i} γ(g_j)`. -/
theorem autToGL_apply (γ : MulAut (FreeGroup ι)) (i j : ι) :
    (autToGL γ : Matrix ι ι ℤ) i j = count i (γ (FreeGroup.of j)) := by
  rw [coe_autToGL, autMatrix_apply, count]

/-- The exponent sums of `γ w` are `B(γ)` applied to those of `w`. -/
theorem count_apply_aut (γ : MulAut (FreeGroup ι)) (w : FreeGroup ι) :
    (fun i => count i (γ w)) = (autToGL γ : Matrix ι ι ℤ) *ᵥ (fun i => count i w) := by
  rw [coe_autToGL]
  exact FreeGroup.expSum_autMatrix γ w

/-! ### Automorphisms of the form `g_j ↦ u g_j` (Remark 4) -/

/-- The subgroup of words not involving the generator `g_j`. -/
def avoiding (j : ι) : Subgroup (FreeGroup ι) :=
  Subgroup.closure {w | ∃ k, k ≠ j ∧ w = FreeGroup.of k}

/-- A homomorphism fixing all generators but `g_j` fixes all words avoiding `g_j`. -/
theorem eq_self_of_mem_avoiding {j : ι} (f : FreeGroup ι →* FreeGroup ι)
    (hf : ∀ k, k ≠ j → f (FreeGroup.of k) = FreeGroup.of k) {u : FreeGroup ι}
    (hu : u ∈ avoiding j) : f u = u := by
  have : avoiding j ≤ MonoidHom.eqLocus f (MonoidHom.id _) := by
    rw [avoiding, Subgroup.closure_le]
    rintro _ ⟨k, hk, rfl⟩
    exact hf k hk
  exact this hu

/-- The endomorphism `g_j ↦ u g_j`, `g_k ↦ g_k` for `k ≠ j`. -/
def elemHom (j : ι) (u : FreeGroup ι) : FreeGroup ι →* FreeGroup ι :=
  FreeGroup.lift fun k => if k = j then u * FreeGroup.of j else FreeGroup.of k

@[simp] theorem elemHom_of_self (j : ι) (u : FreeGroup ι) :
    elemHom j u (FreeGroup.of j) = u * FreeGroup.of j := by simp [elemHom]

theorem elemHom_of_ne {j k : ι} (hk : k ≠ j) (u : FreeGroup ι) :
    elemHom j u (FreeGroup.of k) = FreeGroup.of k := by simp [elemHom, hk]

theorem elemHom_comp {j : ι} {u v : FreeGroup ι} (hu : u ∈ avoiding j) :
    (elemHom j v).comp (elemHom j u) = elemHom j (u * v) := by
  ext k : 1
  by_cases hk : k = j
  · subst hk
    simp [eq_self_of_mem_avoiding (elemHom k v) (fun l hl => elemHom_of_ne hl v) hu, mul_assoc]
  · simp [elemHom_of_ne hk]

theorem elemHom_one (j : ι) : elemHom j (1 : FreeGroup ι) = MonoidHom.id _ := by
  ext k : 1
  by_cases hk : k = j
  · subst hk; simp
  · simp [elemHom_of_ne hk]

/-- **Remark 4.** For `u` not involving `g_j`, the map `g_j ↦ u g_j`, `g_k ↦ g_k` (`k ≠ j`) is an
automorphism of the free group. -/
noncomputable def elemAut (j : ι) (u : FreeGroup ι) (hu : u ∈ avoiding j) : MulAut (FreeGroup ι) :=
  MulEquiv.ofBijective (elemHom j u) <| by
    have h1 := elemHom_comp (v := u⁻¹) hu
    have h2 := elemHom_comp (v := u) (inv_mem hu)
    simp only [mul_inv_cancel, inv_mul_cancel, elemHom_one] at h1 h2
    constructor
    · exact Function.LeftInverse.injective (g := elemHom j u⁻¹) fun x => by
        simpa using DFunLike.congr_fun h1 x
    · exact Function.RightInverse.surjective (g := elemHom j u⁻¹) fun x => by
        simpa using DFunLike.congr_fun h2 x

@[simp] theorem elemAut_apply (j : ι) (u : FreeGroup ι) (hu : u ∈ avoiding j) (w : FreeGroup ι) :
    elemAut j u hu w = elemHom j u w := rfl

/-- The image of `elemAut j u` under `B` is the identity plus the abelianization of `u` in
column `j`. -/
theorem autToGL_elemAut (j : ι) (u : FreeGroup ι) (hu : u ∈ avoiding j) :
    (autToGL (elemAut j u hu) : Matrix ι ι ℤ) =
      1 + Matrix.of fun a b => if b = j then count a u else 0 := by
  ext a b
  rw [autToGL_apply, elemAut_apply]
  by_cases hb : b = j
  · subst hb; simp [Matrix.one_apply, add_comm]
  · simp [elemHom_of_ne hb, hb, Matrix.one_apply]

/-! ### The automorphism `τ_i` inverting `g_i` -/

theorem autToGL_invertAut_eq_T (i : ι) : autToGL (invertAut i) = T i := by
  rw [TauCeti.FreeGroup.autToGL_invertAut]
  ext a b
  by_cases ha : a = i <;> simp [T, diagonal_apply, ha]

end LoopSubgroups
