import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Offline local replay, Lean 4.36. Inlined Keccak research: PRs 23, 24, 34, 49, 93, and 102 (Apache-2.0). No hosted verification or new credit claimed. The final theorem assumes WordCover. -/
-- Source: Packing23

namespace B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
namespace Apolar
noncomputable section
open Module Polynomial LinearMap
abbrev F := ZMod 2
abbrev P := Polynomial F
abbrev D (s : ℕ) := degreeLT F (s+1)
instance (s : ℕ) : Module.Finite F (D s) :=
  Module.Finite.of_surjective (degreeLTEquiv F (s+1)).symm.toLinearMap (degreeLTEquiv F (s+1)).symm.surjective
abbrev Func := P →ₗ[F] F

noncomputable def pair (f : Func) (s t : ℕ) : D s →ₗ[F] (D t →ₗ[F] F) :=
  ((LinearMap.mul F P).compl₁₂ (D s).subtype (D t).subtype).compr₂ f

def kerP (f : Func) (s t : ℕ) : Submodule F P :=
  (ker (pair f s t)).map (D s).subtype

private theorem memK {f : Func} {s t : ℕ} {a : P} :
    a∈kerP f s t ↔ a∈D s ∧ ∀ b∈D t, f (a*b)=0 := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨v.property,?_⟩
    intro b hb
    have eq : pair f s t v=0 := LinearMap.mem_ker.mp hv
    exact LinearMap.congr_fun eq (⟨b,hb⟩ : D t)
  · rintro ⟨ha,h⟩
    refine ⟨⟨a,ha⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
    ext1 b; exact h b b.property

private instance (f : Func) (s t : ℕ) : Module.Finite F (kerP f s t) :=
  Module.Finite.of_injective (Submodule.inclusion (show kerP f s t ≤ D s from fun _ h => (memK.mp h).1))
    (Submodule.inclusion_injective _)

noncomputable def width (f : Func) (s t : ℕ) := finrank F (range (pair f s t))

private theorem total (f : Func) (s t : ℕ) : width f s t + finrank F (kerP f s t) = s+1 := by
  have rank := (pair f s t).finrank_range_add_finrank_ker
  have dim := (degreeLTEquiv F (s+1)).finrank_eq
  have mapped := (Submodule.equivMapOfInjective (D s).subtype (D s).subtype_injective (ker (pair f s t))).finrank_eq.symm
  change finrank F (range (pair f s t)) + finrank F ((ker (pair f s t)).map (D s).subtype) = _
  rw [mapped,rank,dim,finrank_fin_fun]

private theorem symmetry (f : Func) (s t : ℕ) : width f s t=width f t s := by
  let A := pair f s t
  let E := Module.evalEquiv F (D t)
  have he : pair f t s = A.dualMap.comp E.toLinearMap := by
    ext1 u; ext1 v
    change f ((u:P)*(v:P))=f ((v:P)*(u:P))
    rw [mul_comm]
  unfold width
  rw [he,LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr E.surjective)]
  exact (LinearMap.finrank_range_dualMap_eq_finrank_range A).symm

private theorem widen {s : ℕ} {a : P} (ha : a∈D s) : a∈D (s+1) :=
  degreeLT_mono (by omega) ha

private theorem shift {s : ℕ} {a : P} (ha : a∈D s) : X*a∈D (s+1) := by
  apply mem_degreeLT.mpr
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
  rw [coeff_X_mul]
  exact (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp ha) _ (by omega)

private theorem drop (f : Func) (s t : ℕ) (nz : kerP f s (t+1)≠⊥) :
    width f (s+1) t ≤ width f s (t+1) := by
  let U := kerP f s (t+1)
  let W := kerP f (s+1) t
  have sub : U≤W := by
    intro a ha
    obtain ⟨ha,kill⟩ := memK.mp ha
    exact memK.mpr ⟨widen ha,fun b hb => kill b (widen hb)⟩
  have shifted {a : P} (ha : a∈U) : X*a∈W := by
    obtain ⟨ha,kill⟩ := memK.mp ha
    apply memK.mpr; refine ⟨shift ha,?_⟩
    intro b hb
    rw [show (X*a)*b=a*(X*b) by ring]; exact kill _ (shift hb)
  have strict : U<W := by
    apply lt_of_le_of_ne sub
    intro eq
    obtain ⟨a,ha,nonzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
    have iter (m : ℕ) : X^m*a∈U := by
      induction m with
      | zero => simpa using ha
      | succ m ih => rw [pow_succ',mul_assoc,eq]; exact shifted ih
    have no := (memK.mp (iter (s+1))).1
    have bound := (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp no) (a.natDegree+(s+1)) (by omega)
    rw [coeff_X_pow_mul] at bound
    exact (leadingCoeff_ne_zero.mpr nonzero) bound
  have dim := Submodule.finrank_lt_finrank_of_lt (K:=F) (s:=kerP f s (t+1)) (t:=kerP f (s+1) t) strict
  have first := total f s (t+1)
  have next := total f (s+1) t
  change finrank F (kerP f s (t+1)) < finrank F (kerP f (s+1) t) at dim
  omega

private theorem nonzero_of_width (f : Func) {s t : ℕ} (hm : width f s t≤s) : kerP f s t≠⊥ := by
  intro he
  have h := total f s t
  rw [he,finrank_bot] at h; omega

/-- A deficient square Hankel pairing has a homogeneous relation of degree at most its rank. -/
theorem annihilator (f : Func) (n r : ℕ) (hr : width f n n=r) (hn : r≤n) :
    ∃ g : P, g≠0 ∧ g∈D r ∧ ∀ q∈D (2*n-r), f (g*q)=0 := by
  have run (j : ℕ) (hj : j≤n) : width f (n+j) (n-j)≤r := by
    induction j with
    | zero => simpa [hr]
    | succ j ih =>
      have old := ih (by omega)
      have pred : n-j=(n-(j+1))+1 := by omega
      rw [pred] at old
      have hd := drop f (n+j) (n-(j+1)) (nonzero_of_width _ (by omega : width f (n+j) (n-(j+1)+1)≤n+j))
      simpa only [Nat.add_assoc] using hd.trans old
  have h := run (n-r) (by omega)
  rw [show n+(n-r)=2*n-r by omega,show n-(n-r)=r by omega,symmetry f] at h
  obtain ⟨g,hg,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (nonzero_of_width _ h)
  exact ⟨g,hne,memK.mp hg⟩

private theorem product {s t : ℕ} {a b : P} (ha : a∈D s) (hb : b∈D t) : a*b∈D (s+t) := by
  by_cases az : a=0
  · simp [az]
  by_cases bz : b=0
  · simp [bz]
  have aa := mem_degreeLT.mp ha
  have bb := mem_degreeLT.mp hb
  rw [degree_eq_natDegree az] at aa
  rw [degree_eq_natDegree bz] at bb
  have aa' : a.natDegree<s+1 := WithBot.coe_lt_coe.mp aa
  have bb' : b.natDegree<t+1 := WithBot.coe_lt_coe.mp bb
  apply mem_degreeLT.mpr
  rw [degree_eq_natDegree (mul_ne_zero az bz)]
  have h := natDegree_mul_le (p:=a) (q:=b)
  exact WithBot.coe_lt_coe.mpr (show (a*b).natDegree < s+t+1 by omega)

noncomputable def times (g : P) (s : ℕ) : D s →ₗ[F] P :=
  (LinearMap.mul F P g).comp (D s).subtype

theorem principal (f : Func) (n r : ℕ) (hr : width f n n=r) (hn : r≤n) :
    ∃ g : P, g≠0 ∧ g∈D r ∧ range (times g (n-r))=kerP f n n := by
  obtain ⟨g,nonzero,deg,kill⟩ := annihilator f n r hr hn
  refine ⟨g,nonzero,deg,?_⟩
  have sub : range (times g (n-r))≤kerP f n n := by
    rintro a ⟨q,rfl⟩
    apply memK.mpr
    change g*(q:P)∈D n ∧ _
    refine ⟨by simpa only [show r+(n-r)=n by omega] using product deg q.property,?_⟩
    intro b hb
    change f ((g*(q:P))*b)=0
    rw [mul_assoc]
    exact kill _ (by simpa only [show (n-r)+n=2*n-r by omega] using product q.property hb)
  have inj : Function.Injective (times g (n-r)) := by
    intro a b equal
    exact Subtype.ext (mul_left_cancel₀ nonzero equal)
  have size := finrank_range_of_inj inj
  have dim := (degreeLTEquiv F (n-r+1)).finrank_eq
  rw [finrank_fin_fun] at dim
  have full := total f n n
  apply Submodule.eq_of_le_of_finrank_le sub
  change finrank F ↥(D (n-r))=n-r+1 at dim
  omega

end
end Apolar

namespace ReaderCompression
open Module LinearMap
abbrev F := ZMod 2
variable {U A : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
  [AddCommGroup A] [Module F A] [FiniteDimensional F A]

theorem restrict_rank (B : LinearMap.BilinForm F A) (symm : ∀ a b, B a b=B b a)
    (e : U →ₗ[F] A) (l : U →ₗ[F] F) (one : ∀ u v,B (e u) (e v)=l u*l v) :
    2*finrank F (range (LinearMap.comp B e)) ≤ finrank F (range B)+1 := by
  let T := range B
  letI : AddCommGroup ↥T := by dsimp only [T]; infer_instance
  let L : U →ₗ[F] T := B.rangeRestrict.comp e
  let R : T →ₗ[F] (U →ₗ[F] F) := e.dualMap.comp T.subtype
  have LL : finrank F (range L)=finrank F (range (LinearMap.comp B e)) := by
    have eq : T.subtype.comp L = LinearMap.comp B e := rfl
    calc
      _ = finrank F ((range L).map T.subtype) :=
        (Submodule.equivMapOfInjective T.subtype T.subtype_injective (range L)).finrank_eq
      _ = _ := by rw [←LinearMap.range_comp,eq]
  have RR : finrank F (range R)=finrank F (range (LinearMap.comp B e)) := by
    let E := Module.evalEquiv F A
    have eq : R.comp B.rangeRestrict=(LinearMap.comp B e).dualMap.comp E.toLinearMap := by
      ext1 a; ext1 u
      change B a (e u)=B (e u) a
      exact symm _ _
    have same := congrArg (fun z : A →ₗ[F] (U →ₗ[F] F) => range z) eq
    rw [LinearMap.range_comp_of_range_eq_top _ (range_eq_top.mpr B.surjective_rangeRestrict),
      LinearMap.range_comp_of_range_eq_top _ (range_eq_top.mpr E.surjective)] at same
    rw [same,LinearMap.finrank_range_dualMap_eq_finrank_range]
  let S := range L
  letI : AddCommGroup ↥S := by dsimp only [S]; infer_instance
  let Q := R.comp S.subtype
  have obs : range Q ≤ Submodule.span F {l} := by
    rintro z ⟨w,rfl⟩
    obtain ⟨u,hu⟩ := w.property
    have eq : Q w = l u • l := by
      ext1 v
      change (w.val.val) (e v) = l u*l v
      rw [←hu]; exact one u v
    rw [eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  classical
  have bound : finrank F (Submodule.span F {l})≤1 := by
    simpa using (finrank_span_le_card (R:=F) ({l} : Set (U →ₗ[F] F)))
  have small := (Submodule.finrank_mono obs).trans bound
  let inc : ker Q →ₗ[F] ker R :=
    (S.subtype.comp (ker Q).subtype).codRestrict (ker R) (fun u => u.property)
  have inj : Function.Injective inc := by
    intro a b eq
    exact Subtype.ext (Subtype.ext (congrArg (fun w : ker R => (w:T)) eq))
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  have left := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=↥S) Q
  have right := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=↥T) R
  change finrank F (range Q)+finrank F (ker Q)=finrank F (range L) at left
  change finrank F (range R)+finrank F (ker R)=finrank F (range B) at right
  omega
end ReaderCompression

namespace PackingCoordinates
open Module LinearMap Submodule
abbrev F := ZMod 2
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
theorem select {m : ℕ} (bits : U →ₗ[F] (Fin m → F)) (sep : Function.Injective bits) :
    ∃ (pick : Fin (finrank F U) → Fin m) (t : U ≃ₗ[F] (Fin (finrank F U) → F)),
       ∀ u i, t u i=bits u (pick i) := by
  classical
  let row : Fin m → (U →ₗ[F] F) := fun j => (LinearMap.proj j).comp bits
  obtain ⟨ι,p,inj,sp,ind⟩ := exists_linearIndependent' F row
  letI : Fintype ι := Fintype.ofInjective p inj
  let f : U →ₗ[F] (ι → F) := LinearMap.pi (row ∘ p)
  have fi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    let atX := Dual.eval F U x
    have kill : Submodule.span F (Set.range (row ∘ p))≤ker atX := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact congrFun (LinearMap.mem_ker.mp hx) i
    rw [sp] at kill
    change x=0
    apply sep; rw [map_zero]; funext j
    exact kill (Submodule.subset_span (Set.mem_range_self j))
  have small := ind.fintype_card_le_finrank
  have large := LinearMap.finrank_le_finrank_of_injective fi
  rw [Module.finrank_pi] at large
  have d : finrank F (U →ₗ[F] F)=finrank F U := Subspace.dual_finrank_eq
  have card : Fintype.card ι=finrank F U := by omega
  let idx := Fintype.equivFinOfCardEq card
  let g : U →ₗ[F] (Fin (finrank F U) → F) := LinearMap.pi fun i => row (p (idx.symm i))
  have gi : Function.Injective g := by
    intro a b eq
    apply fi; funext j
    have hh := congrFun eq (idx j)
    change row (p (idx.symm (idx j))) a=row (p (idx.symm (idx j))) b at hh
    change row (p j) a=row (p j) b
    simpa only [Equiv.symm_apply_apply] using hh
  have gs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [finrank_fin_fun]) : Function.Injective g ↔ Function.Surjective g).mp gi
  exact ⟨fun i => p (idx.symm i),LinearEquiv.ofBijective g ⟨gi,gs⟩,fun _ _ => rfl⟩
end PackingCoordinates

namespace PackingShorten
noncomputable section
open LinearMap Module Polynomial Apolar
variable {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]

structure Code (U : Type) [AddCommGroup U] [Module F U] (m n : ℕ) where
  enc : U →ₗ[F] D n
  enc_inj : Function.Injective enc
  bits : U →ₗ[F] (Fin m → F)
  bits_inj : Function.Injective bits
  read : Fin m → Func
  exact_prod : ∀ i u v, read i ((enc u:P)*(enc v:P))=bits u i*bits v i

variable {m n : ℕ}
private abbrev toPoly (c : Code U m n) : U →ₗ[F] P := (D n).subtype.comp c.enc

theorem upper (c : Code U m n) : finrank F U≤n+1 := by
  have h := LinearMap.finrank_le_finrank_of_injective c.enc_inj
  have dim := (degreeLTEquiv F (n+1)).finrank_eq
  rw [finrank_fin_fun] at dim
  exact h.trans dim.le

theorem shrink (c : Code U m n) (i : Fin m) (r : ℕ) (hr : width (c.read i) n n=r) (hn : r≤n) :
    ∃ (S : Submodule F U) (_ : Code S m (n-r)), 2*finrank F U ≤ 2*finrank F S+r+1 := by
  let B := pair (c.read i) n n
  let L := LinearMap.comp B c.enc
  let S := ker L
  let l : U →ₗ[F] F := (LinearMap.proj i).comp c.bits
  have rank := ReaderCompression.restrict_rank B (fun a b => by
    change c.read i ((a:P)*(b:P))=c.read i ((b:P)*(a:P)); rw [mul_comm])
    c.enc l (c.exact_prod i)
  have size := L.finrank_range_add_finrank_ker
  change 2*finrank F (range L) ≤ width (c.read i) n n+1 at rank
  change finrank F (range L)+finrank F S=finrank F U at size
  obtain ⟨g,gnz,_,he⟩ := principal (c.read i) n r hr hn
  let old : S →ₗ[F] P := (toPoly c).comp S.subtype
  have sub (x : S) : old x∈range (times g (n-r)) := by
    rw [he]; refine ⟨c.enc x,?_,rfl⟩
    exact x.property
  have gi : Function.Injective (times g (n-r)) := by
    intro a b eq; exact Subtype.ext (mul_left_cancel₀ gnz eq)
  let inv := LinearEquiv.ofInjective (times g (n-r)) gi
  let extract : S →ₗ[F] D (n-r) := inv.symm.toLinearMap.comp (old.codRestrict _ sub)
  have restore (x : S) : g*(extract x:P)=old x :=
    congrArg Subtype.val (inv.apply_symm_apply ((old.codRestrict _ sub) x))
  have ei : Function.Injective extract := by
    intro a b eq; apply Subtype.ext; apply c.enc_inj; apply Subtype.ext
    exact (restore a).symm.trans ((congrArg (fun q : D (n-r) => g*(q:P)) eq).trans (restore b))
  let p (j : Fin m) : Func := (c.read j).comp (LinearMap.mul F P (g*g))
  refine ⟨S,⟨extract,ei,c.bits.comp S.subtype,c.bits_inj.comp S.subtype_injective,p,?_⟩,by omega⟩
  intro j u v
  change c.read j ((g*g)*((extract u:P)*(extract v:P)))=_
  rw [show (g*g)*((extract u:P)*(extract v:P))=(g*(extract u:P))*(g*(extract v:P)) by ring,
    restore,restore]
  exact c.exact_prod j u v

theorem rank_cap (c : Code U m n) (i : Fin m) :
    width (c.read i) n n+2*finrank F U ≤ 2*(n+1)+1 := by
  let B := pair (c.read i) n n
  let L := LinearMap.comp B c.enc
  let q := ker L
  have size := L.finrank_range_add_finrank_ker
  have dim := (degreeLTEquiv F (n+1)).finrank_eq
  rw [finrank_fin_fun] at dim
  let inc : q →ₗ[F] ker B := (c.enc.comp q.subtype).codRestrict (ker B) (fun u => u.property)
  have inj : Function.Injective inc := by
    intro a b eq; exact Subtype.ext (c.enc_inj (congrArg (fun t : ker B => (t:D n)) eq))
  have lo := LinearMap.finrank_le_finrank_of_injective inj
  have ambient := B.finrank_range_add_finrank_ker
  have rank := ReaderCompression.restrict_rank B (fun a b => by
    change c.read i ((a:P)*(b:P))=c.read i ((b:P)*(a:P)); rw [mul_comm])
    c.enc ((LinearMap.proj i).comp c.bits) (c.exact_prod i)
  change 2*finrank F (range L)≤finrank F (range B)+1 at rank
  change finrank F q ≤ finrank F (ker B) at lo
  change finrank F (range L)+finrank F q=finrank F U at size
  change finrank F (range B)+2*finrank F U ≤ 2*(n+1)+1
  change finrank F ↥(D n)=n+1 at dim
  omega

end
end PackingShorten

namespace PackingReduction
noncomputable section
open Module LinearMap Polynomial Apolar PackingShorten
abbrev V (k : ℕ) := Fin k → F

def Short (d : ℕ) (u : P) := ∀ j, d≤j → u.coeff j=0
def Additive {A B : Type} [Add A] [Add B] (f : A → B) := ∀ a b, f (a+b)=f a+f b
def Works {k : ℕ} (d : ℕ) (e : V k → P) (p : P → V k) :=
  Additive e ∧ (∀ u,Short d (e u)) ∧ ∀ u v i, p (e u*e v) i=u i*v i
def Pack (k d : ℕ) := ∃ (e : V k → P) (p : P → V k), Works d e p ∧ Additive p
/-- Each output has a nonzero homogeneous cubic annihilator, allowing a root at infinity. -/
def Cubic (k d : ℕ) := ∃ (e : V k → P) (p : P → V k), Works d e p ∧ Additive p ∧
  ∀ i, ∃ g : P, g≠0 ∧ Short 4 g ∧ ∀ q, Short (2*d-4) q → p (g*q) i=0

def casesList : List (ℕ × ℕ) :=
  [(16,23),(14,19),(13,18),(13,17),(12,16),(12,15),(11,14),(10,13),(10,12),(9,11),(9,10),(8,9),(7,8),(7,7),(6,6)]

def linearize {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module F A] [Module F B]
    (f : A → B) (h : Additive f) : A →ₗ[F] B where
  toFun := f
  map_add' := h
  map_smul' t a := by
    have hz : f 0=0 := by have v := h 0 0; rw [zero_add] at v; exact add_eq_left.mp v.symm
    have two : ∀ t : F,t=0 ∨ t=1 := by decide
    rcases two t with rfl|rfl <;> simp [hz]

theorem code_of_pack {k n : ℕ} (hp : Pack k (n+1)) : Nonempty (Code (V k) k n) := by
  obtain ⟨e,p,⟨he,short,prod⟩,hp⟩ := hp
  let en := linearize e he
  let enc := en.codRestrict (D n) (fun u => mem_degreeLT.mpr ((degree_lt_iff_coeff_zero _ _).mpr (short u)))
  have inj : Function.Injective enc := by
    intro u v eq; funext j
    have ee : e u=e v := congrArg Subtype.val eq
    simpa only [prod,Pi.one_apply,mul_one] using congrArg (fun z => p (z*e 1) j) ee
  exact ⟨⟨enc,inj,LinearMap.id,Function.injective_id,fun j => (LinearMap.proj j).comp (linearize p hp),prod |> fun h j u v => h u v j⟩⟩

private def extend {w k : ℕ} (u : V k) (j : Fin w) : F :=
  if h : j.val<k then u ⟨j.val,h⟩ else 0
private theorem extend_add {k w : ℕ} (x y : V k) : extend (w:=w) (x+y)=extend x+extend y := by
  funext j; by_cases h : j.val<k <;> simp [extend,h]
private theorem extend_at {k w : ℕ} (le : k≤w) (x : V k) (j : Fin k) :
    extend x (j.castLE le)=x j := by simp [extend,j.isLt]

/-- Restrict to k independent measured coordinates, preserving their actual scalar decoders. -/
theorem normalize {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {m n k : ℕ} (c : Code U m n) (hk : k≤finrank F U) :
    ∃ (e : V k → P) (p : P → V k) (pick : Fin k → Fin m),
      Works (n+1) e p ∧ Additive p ∧ ∀ a j,p a j=c.read (pick j) a := by
  obtain ⟨sel,t,ht⟩ := PackingCoordinates.select c.bits c.bits_inj
  let pick (j : Fin k) := sel (j.castLE hk)
  let u (x : V k) := t.symm (extend x)
  let e (x : V k) : P := c.enc (u x)
  let p (x : P) (j : Fin k) := c.read (pick j) x
  have readout (x : V k) (j : Fin k) : c.bits (u x) (pick j)=x j := by
    rw [←ht (u x) (j.castLE hk)]
    change (t (t.symm (extend x))) (j.castLE hk)=x j
    rw [t.apply_symm_apply,extend_at]
  refine ⟨e,p,pick,⟨?_,?_,?_⟩,?_,fun _ _ => rfl⟩
  · intro x y
    change (c.enc (t.symm (extend (x+y))):P)=_
    rw [extend_add,map_add,map_add]; rfl
  · intro x; exact (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp (c.enc (u x)).property)
  · intro x y j; exact (c.exact_prod (pick j) (u x) (u y)).trans (by rw [readout,readout])
  · intro x y; funext j; exact map_add (c.read (pick j)) x y

private def allowed (z : ℕ × ℕ) (r : ℕ) : Bool :=
  let n := z.2-1
  let k := z.1
  let low := k-(r+1)/2
  !(decide (4≤r ∧ r+2*k≤2*(n+1)+1 ∧ low≤n-r+1)) ||
    casesList.any (fun q => decide (q.2=n-r+1 ∧ q.1≤low))

private theorem numeric : casesList.all (fun z => (List.range 48).all (allowed z))=true := by decide

private theorem next {k n s r : ℕ} (h : (k,n+1)∈casesList) (r4 : 4≤r)
    (cap : r+2*k≤2*(n+1)+1) (loss : 2*k≤2*s+r+1) (dim : s≤n-r+1) :
    ∃ j, (j,n-r+1)∈casesList ∧ j≤s := by
  have hb : n≤22 := by
    simp only [casesList,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    omega
  have step := List.all_eq_true.mp (List.all_eq_true.mp numeric _ h) r (List.mem_range.mpr (by omega))
  have low : k-(r+1)/2≤s := by omega
  have yes : 4≤r ∧ r+2*k≤2*(n+1)+1 ∧ k-(r+1)/2≤n-r+1 := by omega
  simp only [allowed,Nat.add_sub_cancel,yes] at step
  obtain ⟨z,hz,ok⟩ := List.any_eq_true.mp step
  have he : z.2=n-r+1 ∧ z.1≤k-(r+1)/2 := of_decide_eq_true ok
  exact ⟨z.1,by simpa only [←he.1,Prod.mk.eta] using hz,he.2.trans low⟩

theorem cubic_of_code {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {m k n : ℕ} (c : Code U m n) (enough : k≤finrank F U) (floor : 3≤n)
    (small : ∀ i,width (c.read i) n n≤3) : Cubic k (n+1) := by
  obtain ⟨e,p,pick,hw,hp,atp⟩ := normalize c enough
  refine ⟨e,p,hw,hp,?_⟩
  intro i
  let r := width (c.read (pick i)) n n
  have small : r≤3 := small _
  obtain ⟨g,nz,deg,kill⟩ := annihilator (c.read (pick i)) n r rfl (by omega)
  have deg4 : g∈degreeLT F 4 := degreeLT_mono (by omega : r+1≤4) deg
  refine ⟨g,nz,(degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp deg4),?_⟩
  intro q hq; rw [atp]
  apply kill
  have hq' := mem_degreeLT.mpr ((degree_lt_iff_coeff_zero q (2*(n+1)-4)).mpr hq)
  exact degreeLT_mono (by omega : 2*(n+1)-4≤(2*n-r)+1) hq'

private theorem descend
    (n : ℕ) : ∀ {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
      {m k}, (k,n+1)∈casesList → (c : Code U m n) → k≤finrank F U →
      ∃ q∈casesList,Cubic q.1 q.2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U _ _ _ m k target c enough
    have big : 4≤n ∧ n+1+1<2*k := by
      simp only [casesList,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at target
      omega
    by_cases large : ∃ i : Fin m, 4≤width (c.read i) n n
    · obtain ⟨i,hi⟩ := large
      let r := width (c.read i) n n
      have cap := rank_cap c i
      change r+2*finrank F U≤2*(n+1)+1 at cap
      change 4≤r at hi
      have rn : r≤n := by omega
      obtain ⟨S,smaller,loss⟩ := shrink c i r rfl rn
      obtain ⟨j,target',enough'⟩ := next target hi (by omega) (by omega) (upper smaller)
      exact ih (n-r) (by omega) target' smaller enough'
    · exact ⟨(k,n+1),target,cubic_of_code c enough (by omega) (fun i => by
        have h : ¬4≤width (c.read i) n n := fun h => large ⟨i,h⟩
        omega)⟩

theorem reduction
    (h : Pack 16 23) : ∃ q∈casesList,Cubic q.1 q.2 := by
  obtain ⟨c⟩ := code_of_pack (n:=22) h
  exact descend 22 (k:=16) (by decide) c (by rw [finrank_fin_fun])
end
end PackingReduction

namespace CubicCap
open Module LinearMap Polynomial Apolar PackingReduction
noncomputable section
private def locator : P := (X^8-X)*(X^4-X)

private theorem dividesLocator (g : P) (nz : g≠0) (short : Short 4 g) : g ∣ locator*locator := by
  let a := g.coeff 0
  let b := g.coeff 1
  let c := g.coeff 2
  let d := g.coeff 3
  have rep : g=C a + C b*X^1 + C c*X^2 + C d*X^3 := by
    ext j
    simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
    by_cases small : j<4
    · interval_cases j <;> simp [a,b,c,d]
    · have h0 : j≠0 := by omega
      have h1 : j≠1 := by omega
      have h2 : j≠2 := by omega
      have h3 : j≠3 := by omega
      simp [short j (by omega),h0,h1,h2,h3,Ne.symm h0,Ne.symm h1,Ne.symm h2,Ne.symm h3]
  have binary : ∀ x : F,x=0 ∨ x=1 := by decide
  have two : (2:P)=0 := CharP.cast_eq_zero P 2
  have three : (3:P)=1 := by calc
    (3:P)=2+1 := by norm_num
    _ = 1 := by rw [two,zero_add]
  have four : (4:P)=0 := by calc
    (4:P)=2+2 := by norm_num
    _ = 0 := by rw [two,zero_add]
  rw [rep] at nz ⊢
  rcases binary a with ha|ha <;> rcases binary b with hb|hb <;>
    rcases binary c with hc|hc <;> rcases binary d with hd|hd <;>
    simp only [ha,hb,hc,hd,map_zero,map_one,zero_mul,one_mul,zero_add,add_zero,pow_one] at nz ⊢
  case' inl.inl.inl.inl => exact (nz rfl).elim
  case' inl.inl.inl.inr => refine ⟨X+X^7+X^15+X^21,?_⟩
  case' inl.inl.inr.inl => refine ⟨X^2+X^8+X^16+X^22,?_⟩
  case' inl.inl.inr.inr => refine ⟨X^2+X^3+X^4+X^5+X^6+X^7+X^16+X^17+X^18+X^19+X^20+X^21,?_⟩
  case' inl.inr.inl.inl => refine ⟨X^3+X^9+X^17+X^23,?_⟩
  case' inl.inr.inl.inr => refine ⟨X^3+X^5+X^7+X^17+X^19+X^21,?_⟩
  case' inl.inr.inr.inl => refine ⟨X^3+X^4+X^5+X^6+X^7+X^8+X^17+X^18+X^19+X^20+X^21+X^22,?_⟩
  case' inl.inr.inr.inr => refine ⟨X^3+X^4+X^6+X^7+X^17+X^18+X^20+X^21,?_⟩
  case' inr.inl.inl.inl => refine ⟨X^4+X^10+X^18+X^24,?_⟩
  case' inr.inl.inl.inr => refine ⟨X^4+X^7+X^18+X^21,?_⟩
  case' inr.inl.inr.inl => refine ⟨X^4+X^6+X^8+X^18+X^20+X^22,?_⟩
  case' inr.inl.inr.inr => refine ⟨X^4+X^6+X^7+X^8+X^10+X^11+X^12+X^15+X^17+X^19+X^20+X^21,?_⟩
  case' inr.inr.inl.inl => refine ⟨X^4+X^5+X^6+X^7+X^8+X^9+X^18+X^19+X^20+X^21+X^22+X^23,?_⟩
  case' inr.inr.inl.inr => refine ⟨X^4+X^5+X^6+X^8+X^10+X^13+X^14+X^15+X^17+X^18+X^19+X^21,?_⟩
  case' inr.inr.inr.inl => refine ⟨X^4+X^5+X^7+X^8+X^18+X^19+X^21+X^22,?_⟩
  case' inr.inr.inr.inr => refine ⟨X^4+X^5+X^8+X^9+X^10+X^11+X^12+X^13+X^14+X^15+X^16+X^17+X^20+X^21,?_⟩
  all_goals unfold locator; ring_nf <;> simp only [two,three,four,mul_zero,mul_one,add_zero,zero_add,sub_zero]

private theorem locatorMonic : locator.Monic :=
  (monic_X_pow_sub (show (X:P).degree < (8:ℕ) by rw [degree_X]; decide)).mul
    (monic_X_pow_sub (show (X:P).degree < (4:ℕ) by rw [degree_X]; decide))

/-- Two top coefficients and twelve coefficients of remainder distinguish every input. -/
theorem cubicCap {k d : ℕ} (min : 3≤d) (h : Cubic k d) : k≤14 := by
  obtain ⟨e,p,⟨he,short,prod⟩,hp,rec⟩ := h
  let E := PackingReduction.linearize e he
  let low := ((toFn 12).comp (linearize (fun q : P => q %ₘ locator) add_modByMonic)).comp E
  let top := ((lcoeff F (d-1)).comp E).prod ((lcoeff F (d-2)).comp E)
  let code := low.prod top
  have locdeg : locator.degree=12 := by
    unfold locator
    rw [degree_mul,degree_sub_eq_left_of_degree_lt,degree_sub_eq_left_of_degree_lt] <;> norm_num
  have inject : Function.Injective code := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    have low0 : low x=0 := congrArg Prod.fst (LinearMap.mem_ker.mp hx)
    have top0 : top x=0 := congrArg Prod.snd (LinearMap.mem_ker.mp hx)
    have u1 : (e x).coeff (d-1)=0 := congrArg Prod.fst top0
    have u2 : (e x).coeff (d-2)=0 := congrArg Prod.snd top0
    have rem : e x %ₘ locator=0 := by
      ext j; rw [coeff_zero]
      by_cases hj : j<12
      · exact congrFun low0 ⟨j,hj⟩
      · have deg := degree_modByMonic_lt (e x) locatorMonic
        rw [locdeg] at deg
        exact (degree_lt_iff_coeff_zero _ 12).mp deg j (by omega)
    have dvd := (modByMonic_eq_zero_iff_dvd locatorMonic).mp rem
    have shorter (j : ℕ) (hj : d-2≤j) : (e x).coeff j=0 := by
      by_cases b : d≤j
      · exact short x j b
      · rcases (show j=d-2 ∨ j=d-1 by omega) with rfl|rfl <;> assumption
    have total : (e x*e x).degree < ((2*d-4 : ℕ) : WithBot ℕ) := by
      by_cases zero : e x=0
      · simp [zero]
      have de := (degree_lt_iff_coeff_zero _ (d-2)).mpr shorter
      rw [degree_eq_natDegree zero] at de
      have de' : (e x).natDegree<d-2 := WithBot.coe_lt_coe.mp de
      rw [degree_eq_natDegree (mul_ne_zero zero zero),natDegree_mul zero zero]
      exact WithBot.coe_lt_coe.mpr (show (e x).natDegree+(e x).natDegree<2*d-4 by omega)
    change x=0; funext i
    obtain ⟨g,nz,sg,kill⟩ := rec i
    obtain ⟨q,hq⟩ := dvd_trans (dividesLocator g nz sg) (mul_dvd_mul dvd dvd)
    have bound : Short (2*d-4) q := by
      by_cases z : q=0
      · simp [z,Short]
      apply (degree_lt_iff_coeff_zero _ _).mp
      rw [hq,degree_mul] at total
      exact lt_of_le_of_lt (by
        rw [degree_eq_natDegree nz,degree_eq_natDegree z]
        exact WithBot.coe_le_coe.mpr (show q.natDegree≤g.natDegree+q.natDegree by omega)) total
    have bit := kill q bound
    rw [←hq,prod] at bit
    exact (mul_eq_zero.mp bit).elim id id
  have dimension := LinearMap.finrank_le_finrank_of_injective inject
  simpa only [V,finrank_fin_fun,finrank_prod,finrank_self] using dimension

end
end CubicCap

namespace PackingEndpoint
open Module LinearMap Polynomial Apolar PackingShorten PackingReduction

/-- Proper residual cases, listed as (channel count, coefficient width). -/
def smaller : List (ℕ × ℕ) :=
  [(14,19),(13,18),(13,17),(12,16),(12,15),(11,14),(10,13),(10,12),(9,11),(9,10),(8,9),(7,8),(7,7),(6,6)]

def DescentLaw := ∀ k n, 3≤n → n+3≤2*k → Pack k (n+1) →
  Cubic k (n+1) ∨ ∃ r s, 4≤r ∧ r≤n ∧ r+2*k≤2*(n+1)+1 ∧
    2*k≤2*s+r+1 ∧ s≤n-r+1 ∧ Pack s (n-r+1)

theorem split : DescentLaw := by
  intro k n hn hk h
  obtain ⟨c⟩ := code_of_pack (n:=n) h
  by_cases large : ∃ i : Fin k, 4≤width (c.read i) n n
  · obtain ⟨i,hi⟩ := large
    let r := width (c.read i) n n
    have cap := rank_cap c i
    change r+2*finrank F (V k)≤2*(n+1)+1 at cap
    rw [finrank_fin_fun] at cap
    have rn : r≤n := by omega
    obtain ⟨S,sub,loss⟩ := shrink c i r rfl rn
    rw [finrank_fin_fun] at loss
    obtain ⟨e,p,_,hw,ha,_⟩ := normalize sub (le_refl (finrank F S))
    exact Or.inr ⟨r,finrank F S,hi,rn,cap,loss,upper sub,e,p,hw,ha⟩
  · exact Or.inl (cubic_of_code c (by rw [finrank_fin_fun]) hn (fun i => by
      have h : ¬4≤width (c.read i) n n := fun h => large ⟨i,h⟩
      omega))

theorem finiteWindow
    (h : Pack 16 23) : ∃ q∈smaller,Cubic q.1 q.2 := by
  obtain ⟨q,mem,hc⟩ := reduction h
  change q∈(16,23)::smaller at mem
  rcases List.mem_cons.mp mem with rfl|hs
  · have limit := CubicCap.cubicCap (by decide : 3≤23) hc
    omega
  · exact ⟨q,hs,hc⟩
end PackingEndpoint

namespace PackingAnswer
open PackingReduction
def CubicCapBound := ∀ k d, 3≤d → Cubic k d → k≤14
theorem result : PackingEndpoint.DescentLaw ∧ CubicCapBound ∧
    (Pack 16 23 → ∃ q∈PackingEndpoint.smaller,Cubic q.1 q.2) :=
  ⟨PackingEndpoint.split,fun _ _ => CubicCap.cubicCap,PackingEndpoint.finiteWindow⟩
end PackingAnswer

end B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914

-- Source: Packing34
namespace B_0cfb0ec2541b1d08cf4d9a01dca19b89f7eb7e55afd4e9173cacdcb47d19bd50
namespace LinkedCRT
open LinearMap Polynomial Finset
noncomputable section
abbrev F := ZMod 2
abbrev P := Polynomial F
variable {ι α : Type} [Fintype ι] [DecidableEq ι] (g : ι → P)
def total := ∑ i,(g i).natDegree
def other (i : ι) := ∏ j ∈ univ.erase i,g j
def localInverse (mon : Pairwise fun i j => IsCoprime (g i) (g j)) (i : ι) : P :=
  (IsCoprime.prod_left (fun j (mem : j ∈ univ.erase i) => mon (mem_erase.mp mem).1) :
    IsCoprime (other g i) (g i)).choose

private theorem strips (cop : Pairwise fun i j => IsCoprime (g i) (g j))
    (mon : ∀ i,(g i).Monic) (i : ι) (p : P) :
    (localInverse g cop i * (other g i * p)) %ₘ g i = p %ₘ g i := by
  let h : IsCoprime (other g i) (g i) := IsCoprime.prod_left (fun j mem => cop (mem_erase.mp mem).1)
  obtain ⟨b,hb⟩ := h.choose_spec
  change (h.choose * (other g i * p)) %ₘ g i = _
  have identity : h.choose*(other g i*p) + (b*p)*g i = p := by
    calc
      _ = (h.choose*other g i + b*g i)*p := by ring
      _ = p := by rw [hb,one_mul]
  have zero := (modByMonic_eq_zero_iff_dvd (mon i)).mpr (dvd_mul_left (g i) (b*p))
  have eq := congrArg (fun q : P => q %ₘ g i) identity
  simpa only [add_modByMonic,zero,add_zero] using eq

variable (e : ι → (α → F) →ₗ[F] P)
def encode : (α → F) →ₗ[F] P := ∑ i, (LinearMap.mulLeft F (other g i)).comp (e i)

private theorem encVal (u) : encode g e u = ∑ i, other g i*e i u := by
  simp [encode,LinearMap.sum_apply,LinearMap.mulLeft_apply]

def readAt (cop : Pairwise fun i j => IsCoprime (g i) (g j)) (i : ι) : P →ₗ[F] P :=
  (modByMonicHom (g i)).comp (LinearMap.mulLeft F ((localInverse g cop i)^2))

theorem localProduct (mon : ∀ i,(g i).Monic) (cop : Pairwise fun i j => IsCoprime (g i) (g j))
    (i : ι) (u v) :
    readAt g cop i (encode g e u * encode g e v) = (e i u * e i v) %ₘ g i := by
  let a := localInverse g cop i
  have eval (x : α → F) : (a*encode g e x) %ₘ g i = e i x %ₘ g i := by
    rw [encVal,Finset.mul_sum]
    change modByMonicHom (g i) (∑ j, a*(other g j*e j x)) = _
    rw [map_sum,Finset.sum_eq_single i]
    · exact strips g cop mon i _
    · intro j _ ne
      apply (modByMonic_eq_zero_iff_dvd (mon i)).mpr
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
        (Finset.dvd_prod_of_mem g (mem_erase.mpr ⟨Ne.symm ne,mem_univ i⟩) : g i ∣ other g j) _) _
    · simp
  change (a^2*(encode g e u*encode g e v)) %ₘ g i = _
  rw [show a^2*(encode g e u*encode g e v)=(a*encode g e u)*(a*encode g e v) by ring,
    mul_modByMonic,eval,eval,←mul_modByMonic]

theorem widthAndTop (mon : ∀ i,(g i).Monic) (pos : ∀ i,0<(g i).natDegree)
    (bound : ∀ i x,(e i x).natDegree ≤ (g i).natDegree-1) (u : α → F) :
    (encode g e u).natDegree≤total g-1 ∧
    (encode g e u).coeff (total g-1)=∑ i,(e i u).coeff ((g i).natDegree-1) := by
  have mh (i) : (other g i).Monic := monic_prod_of_monic _ _ (fun j _ => mon j)
  have size (i) : (other g i).natDegree+((g i).natDegree-1)=total g-1 := by
    have mass := Finset.sum_erase_add univ (fun j => (g j).natDegree) (mem_univ i)
    have hp := pos i
    rw [other,natDegree_prod_of_monic _ _ (fun j _ => mon j)]
    change _ = (∑ j,(g j).natDegree)-1
    omega
  rw [encVal]
  constructor
  · apply natDegree_sum_le_of_forall_le
    intro i _
    exact natDegree_mul_le.trans ((Nat.add_le_add_left (bound i u) _).trans (size i).le)
  · change lcoeff F (total g-1) (∑ i,other g i*e i u)=_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (other g i*e i u).coeff (total g-1)=_
    rw [←size i,coeff_mul_add_eq_of_natDegree_le (le_refl _) (bound i u),coeff_natDegree,(mh i).leadingCoeff,one_mul]
end
end LinkedCRT

namespace LinkedAssembly
open LinearMap Polynomial Finset
open LinkedCRT
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → P) (m : ι → ℕ)
abbrev Channels := (Σ i, Fin (m i))
abbrev V (α : Type) := α → F
def coords (i : ι) : V (Channels m) →ₗ[F] V (Fin (m i)) :=
  LinearMap.pi fun j => LinearMap.proj ⟨i,j⟩
variable (e : ∀ i,V (Fin (m i)) →ₗ[F] P) (p : ∀ i,P →ₗ[F] V (Fin (m i)))
variable (delta : ∀ i,V (Fin (m i)))
def E : V (Channels m) →ₗ[F] P := encode g (fun i => (e i).comp (coords m i))
def D (cop : Pairwise fun i j => IsCoprime (g i) (g j)) : P →ₗ[F] V (Channels m) :=
  LinearMap.pi fun s => (LinearMap.proj s.2).comp ((p s.1).comp (readAt g cop s.1) +
    (lcoeff F ((total g-1)+(total g-1))).smulRight (delta s.1))

theorem works (c : ι) (mon : ∀ i,(g i).Monic) (pos : ∀ i,0<(g i).natDegree)
    (cop : Pairwise fun i j => IsCoprime (g i) (g j))
    (bounds : ∀ i u,(e i u).natDegree ≤ (g i).natDegree-1)
    (silent : ∀ i,i≠c → ∀ u,(e i u).coeff ((g i).natDegree-1)=0)
    (ordinary : ∀ i,i≠c → delta i=0)
    (rec : ∀ i u v, p i ((e i u*e i v) %ₘ (g i)) +
      ((e i u).coeff ((g i).natDegree-1)*(e i v).coeff ((g i).natDegree-1)) • delta i = u*v) :
    (∀ u,(E g m e u).natDegree ≤ total g-1) ∧
    ∀ x y,D g m p delta cop (E g m e x*E g m e y)=x*y := by
  let loc (i) := (e i).comp (coords m i)
  have both (u) := widthAndTop g loc mon pos (fun i x => bounds i (coords m i x)) u
  have top (u) : (E g m e u).coeff (total g-1)=(loc c u).coeff ((g c).natDegree-1) := by
    refine (both u).2.trans ?_
    apply Finset.sum_eq_single c
    · intro i _ ne
      exact silent i ne _
    · simp
  refine ⟨fun u => (both u).1,?_⟩
  intro x y
  have leading : (E g m e x*E g m e y).coeff ((total g-1)+(total g-1))=
      (loc c x).coeff ((g c).natDegree-1)*(loc c y).coeff ((g c).natDegree-1) := by
    have dx : (E g m e x).natDegree ≤ total g-1 := (both x).1
    have dy : (E g m e y).natDegree ≤ total g-1 := (both y).1
    rw [coeff_mul_add_eq_of_natDegree_le dx dy,top,top]
  funext s
  obtain ⟨i,j⟩ := s
  change (p i (readAt g cop i (encode g loc x*encode g loc y)) +
    ((E g m e x*E g m e y).coeff ((total g-1)+(total g-1))) • delta i) j = _
  rw [localProduct g loc mon cop,leading]
  have target := congrFun (rec i (coords m i x) (coords m i y)) j
  by_cases same : i=c
  · subst i; exact target
  · rw [ordinary i same,smul_zero,add_zero]
    rw [ordinary i same,smul_zero,add_zero] at target
    exact target
end
end LinkedAssembly

namespace PackingBits
open Finset Polynomial
abbrev F := ZMod 2
abbrev Poly := Polynomial F
abbrev V (k : ℕ) := Fin k → F

def scalar (b : Bool) : F := if b then 1 else 0
private theorem scalar_false : scalar false = 0 := rfl
private theorem scalar_true : scalar true = 1 := rfl

private theorem scalar_xor (b c : Bool) : scalar (b ^^ c) = scalar b + scalar c := by
  cases b <;> cases c <;> decide

noncomputable def synth {w : Nat} (n : Nat) (x : BitVec w) : Poly :=
  ∑ k ∈ range n, monomial k (scalar (x.getLsbD k))

theorem synth_coeff {w : Nat} (n : Nat) (x : BitVec w) (i : Nat) :
    (synth n x).coeff i = if i < n then scalar (x.getLsbD i) else 0 := by
  simp only [synth, finsetSum_coeff, coeff_monomial_apply]
  rw [sum_ite_eq']; simp

theorem outside {w : Nat} (x : BitVec w) (k : Nat) (h : w ≤ k) :
    x.getLsbD k = false := by
  rw [← BitVec.testBit_toNat]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h))

theorem synth_full {w : Nat} (x : BitVec w) (k : Nat) :
    (synth w x).coeff k = scalar (x.getLsbD k) := by
  rw [synth_coeff]
  split <;> rename_i h
  · rfl
  · rw [outside _ _ (by omega)]; rfl

theorem synth_xor {w : Nat} (x y : BitVec w) :
    synth w (x ^^^ y) = synth w x + synth w y := by
  ext k
  simp only [coeff_add, synth_full, BitVec.getLsbD_xor, scalar_xor]

private theorem synth_zero (w : Nat) : synth w (0 : BitVec w) = 0 := by
  ext k
  simp [synth_full, scalar]

theorem synth_shift {d : ℕ} (x : BitVec d) (n : Nat) (hn : n < d) :
    synth (2*d-1) (x.setWidth (2*d-1) <<< n) = X^n * synth d x := by
  ext k
  rw [synth_full, coeff_X_pow_mul']
  simp only [BitVec.getLsbD_shiftLeft]
  by_cases hk : k < n
  · simp [hk, show ¬ n ≤ k by omega, scalar]
  · have hnk : n ≤ k := by omega
    by_cases hw : k < (2*d-1)
    · simp [hk, hnk, hw, synth_full, show k-n<(2*d-1) by omega]
    · simp [hk, hnk, hw,synth_full,outside x (k-n) (by omega), scalar]

def mulSteps {d : ℕ} (x y : BitVec d) : Nat → BitVec (2*d-1)
  | 0 => 0
  | n+1 => if x.getLsbD n then mulSteps x y n ^^^ (y.setWidth (2*d-1) <<< n) else mulSteps x y n

theorem mulSteps_spec {d : ℕ} (x y : BitVec d) (n : Nat) (hn : n ≤ d) :
    synth (2*d-1) (mulSteps x y n) = synth n x * synth d y := by
  induction n with
  | zero =>
    rw [mulSteps, synth_zero, show synth 0 x = 0 by simp [synth], zero_mul]
  | succ n ih =>
    have h := ih (by omega)
    have hs : synth (n+1) x = synth n x + monomial n (scalar (x.getLsbD n)) := by
      simp only [synth, sum_range_succ]
    rw [hs, add_mul, mulSteps]
    cases hx : x.getLsbD n
    · simp only [Bool.false_eq_true, ite_false, scalar_false, map_zero, zero_mul, add_zero, h]
    · simp only [ite_true, scalar_true, monomial_one_right_eq_X_pow, synth_xor, h,
        synth_shift y n (by omega)]


def project {k w : ℕ} (row : ℕ → BitVec k) (x : BitVec w) : ℕ → BitVec k
  | 0 => 0
  | n+1 => if x.getLsbD n then project row x n ^^^ row n else project row x n

noncomputable def decoder {k : ℕ} (width : ℕ) (row : ℕ → BitVec k) : Poly →ₗ[F] V k :=
  LinearMap.pi fun j => ∑ n ∈ range width, scalar ((row n).getLsbD j.val) • lcoeff F n

private theorem projectSpec {k w : ℕ} (row : ℕ → BitVec k) (x : BitVec w) (j : Fin k) (n : ℕ) :
    scalar ((project row x n).getLsbD j.val) =
      ∑ i ∈ range n, scalar ((row i).getLsbD j.val) * scalar (x.getLsbD i) := by
  induction n with
  | zero => simp [project,scalar]
  | succ n ih =>
    rw [sum_range_succ,project]
    cases h : x.getLsbD n <;> simp only [Bool.false_eq_true,ite_true,ite_false,scalar_false,
      scalar_true,mul_zero,mul_one,add_zero,BitVec.getLsbD_xor,scalar_xor,ih]

theorem decodeBits {k w : ℕ} (row : ℕ → BitVec k) (x : BitVec w) (j : Fin k) :
    decoder w row (synth w x) j = scalar ((project row x w).getLsbD j.val) := by
  rw [projectSpec]
  simp [decoder,LinearMap.sum_apply,synth_full,smul_eq_mul]

end PackingBits

namespace LinkedBits
open PackingBits
open Polynomial
abbrev Word := BitVec 15
abbrev Wide := BitVec 29
def word (x : ℕ) : Word := .ofNat 15 x
noncomputable def atom (x : ℕ) := synth 15 (word x)
def times (a b : ℕ) : Wide := mulSteps (word a) (word b) 15
theorem times_spec (a b : ℕ) : synth 29 (times a b) = atom a*atom b := mulSteps_spec _ _ 15 le_rfl

theorem expand15 (x : Word) : synth 29 (x.setWidth 29)=synth 15 x := by
  ext j
  rw [synth_full,synth_full,BitVec.getLsbD_setWidth]
  by_cases h : j<29 <;> simp [h]
  exact congrArg scalar (outside x j (by omega)).symm

theorem one29 : synth 29 (1 : Wide) = 1 := by
  ext j
  rcases Nat.eq_zero_or_pos j with rfl|pos
  · rw [synth_full,coeff_one]; rfl
  · rw [synth_full,coeff_one,if_neg (by omega)]
    have bit : (1:Wide).getLsbD j=false := by
      rw [←BitVec.testBit_toNat]
      change (1:ℕ).testBit j=false
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1<2^1) (Nat.pow_le_pow_right (by decide) pos))
    rw [bit]; rfl

theorem smallDegree (x d : ℕ) (bound : (word x).toNat < 2^d) :
    (atom x).degree < (d:WithBot ℕ) := by
  apply (degree_lt_iff_coeff_zero _ d).mpr
  intro j hj
  have bit : (word x).getLsbD j=false := by
    rw [← BitVec.testBit_toNat]
    exact Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide) hj))
  simp [atom,synth_full,bit,scalar]

theorem leading (x d : ℕ) (bound : (word x).toNat < 2^(d+1)) (top : (word x).getLsbD d=true) :
    (atom x).Monic ∧ (atom x).natDegree=d := by
  have bound' := smallDegree x (d+1) bound
  have atD : (atom x).coeff d=1 := by rw [atom,synth_full,top]; rfl
  have le : (atom x).natDegree≤d := by
    by_cases zero : atom x=0
    · simp [zero]
    · rw [degree_eq_natDegree zero] at bound'
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp bound')
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ le atD,natDegree_eq_of_le_of_coeff_ne_zero le (atD ▸ one_ne_zero)⟩

theorem coprimeOfBits (a b f g : ℕ) (h : times a f ^^^ times b g=1) :
    IsCoprime (atom f) (atom g) := by
  refine ⟨atom a,atom b,?_⟩
  rw [←times_spec,←times_spec,←synth_xor,h,one29]

theorem residueOfBits {a b f q r d : ℕ}
    (mon : (atom f).Monic) (degree : (atom f).natDegree=d) (small : (word r).toNat<2^d)
    (h : times a b = times q f ^^^ (word r).setWidth 29) :
    ((atom a)*(atom b)) %ₘ (atom f)=atom r := by
  have eq := congrArg (synth 29) h
  rw [synth_xor,times_spec,times_spec,expand15] at eq
  have z : ((atom q)*(atom f)) %ₘ (atom f)=0 :=
    (modByMonic_eq_zero_iff_dvd mon).mpr (dvd_mul_left _ _)
  rw [eq,add_modByMonic,z,zero_add]
  apply (modByMonic_eq_self_iff mon).mpr
  rw [degree_eq_natDegree mon.ne_zero,degree]
  exact smallDegree r d small
end LinkedBits

namespace LinkedBits
open PackingBits
open Polynomial Finset

structure Place where
  degree : ℕ
  code : ℕ
  cols : Array ℕ
  proj : Array ℕ
  delta : ℕ
deriving Inhabited

def arity (t : Place) := t.cols.size
def col (t : Place) (i : Fin (arity t)) := t.cols.getD i.val 0
def row (t : Place) (n : ℕ) : BitVec (arity t) := .ofNat _ (t.proj.getD n 0)

def splitPoly (x f : ℕ) : ℕ × ℕ := ((List.range 29).reverse.foldl (fun (s : ℕ × ℕ) i =>
  if f.log2 ≤ i && s.2.testBit i then
    (s.1 ^^^ (1 <<< (i-f.log2)),s.2 ^^^ (f <<< (i-f.log2)))
  else s) (0,x))

def carry (t : Place) : BitVec (arity t) := .ofNat _ t.delta
def Good (t : Place) : Prop :=
  0<t.degree ∧ (word t.code).toNat < 2^(t.degree+1) ∧ (word t.code).getLsbD t.degree=true ∧
  (∀ i : Fin (arity t),(word (col t i)).toNat<2^t.degree) ∧
  ∀ i j : Fin (arity t),
    let xy := times (col t i) (col t j)
    let qr := splitPoly xy.toNat t.code
    (word qr.2).toNat < 2^t.degree ∧ xy = times qr.1 t.code ^^^ (word qr.2).setWidth 29 ∧
    (project (row t) (word qr.2) 15 ^^^ (if xy.getLsbD ((t.degree-1)+(t.degree-1)) then carry t else 0)) =
      if i=j then (1 : BitVec (arity t)) <<< i.val else 0
instance (t : Place) : Decidable (Good t) := by unfold Good; infer_instance

noncomputable def localE (t : Place) : V (arity t) →ₗ[F] Poly :=
  ∑ i : Fin (arity t), (LinearMap.proj i : V (arity t) →ₗ[F] F).smulRight (atom (col t i))
noncomputable def localP (t : Place) : Poly →ₗ[F] V (arity t) := decoder 15 (row t)

private theorem hot {k : ℕ} (i l : Fin k) :
    scalar (((1 : BitVec k) <<< i.val).getLsbD l.val)=if i=l then 1 else 0 := by
  by_cases eq : i=l
  · subst l; simp [i.isLt,scalar]
  · have ne : i.val ≠ l.val := fun h => eq (Fin.ext h)
    by_cases small : l.val < i.val
    · simp [l.isLt,small,eq,scalar]
    · have diff : l.val-i.val ≠ 0 := by omega
      simp [l.isLt,small,eq,diff,scalar]

def deltaVec (t : Place) : V (arity t) := fun j => scalar ((carry t).getLsbD j.val)
def Silent (t : Place) : Prop := ∀ i : Fin (arity t),(word (col t i)).getLsbD (t.degree-1)=false
instance (t : Place) : Decidable (Silent t) := by unfold Silent; infer_instance

private theorem expand (t : Place) (u : V (arity t)) : localE t u=∑ i,u i • atom (col t i) := by
  simp [localE,LinearMap.sum_apply,LinearMap.smulRight_apply]

theorem bounded (t : Place) (ok : Good t) (u : V (arity t)) : (localE t u).natDegree ≤ t.degree-1 := by
  have pos := ok.1
  by_cases z : localE t u=0
  · simp [z]
  have deg : (localE t u).degree < (t.degree : WithBot ℕ) := by
    apply (degree_lt_iff_coeff_zero _ _).mpr
    intro n hn
    rw [expand,finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    change u i • (atom (col t i)).coeff n=0
    have bound := smallDegree (col t i) t.degree (ok.2.2.2.1 i)
    simp [(degree_lt_iff_coeff_zero _ _).mp bound n hn]
  rw [degree_eq_natDegree z] at deg
  have below : (localE t u).natDegree<t.degree := WithBot.coe_lt_coe.mp deg
  omega

theorem silentTop (t : Place) (h : Silent t) (u : V (arity t)) : (localE t u).coeff (t.degree-1)=0 := by
  rw [expand,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  change u i • (atom (col t i)).coeff (t.degree-1)=0
  simp [atom,synth_full,h i,scalar]

private theorem xorBit (a b : BitVec k) (j : Fin k) :
    scalar ((a ^^^ b).getLsbD j.val)=scalar (a.getLsbD j.val)+scalar (b.getLsbD j.val) := by
  rw [BitVec.getLsbD_xor]
  cases a.getLsbD j.val <;> cases b.getLsbD j.val <;> decide

private theorem carryBit (t : Place) (bit : Bool) (j : Fin (arity t)) :
    scalar (((if bit then carry t else 0)).getLsbD j.val)=scalar bit*(deltaVec t j) := by
  cases bit <;> simp [scalar,deltaVec]

theorem correct (t : Place) (ok : Good t) (u v : V (arity t)) :
    localP t (((localE t u)*(localE t v)) %ₘ (atom t.code)) +
    (((localE t u).coeff (t.degree-1))*((localE t v).coeff (t.degree-1))) • deltaVec t = u*v := by
  obtain ⟨mon,deg⟩ := leading t.code t.degree ok.2.1 ok.2.2.1
  let n := (t.degree-1)+(t.degree-1)
  let L := (localP t).comp (modByMonicHom (atom t.code)) + (lcoeff F n).smulRight (deltaVec t)
  have pairs (i j l : Fin (arity t)) :
      L (atom (col t i)*atom (col t j)) l=if i=j then (if i=l then 1 else 0) else 0 := by
    obtain ⟨small,eq,out⟩ := ok.2.2.2.2 i j
    let xy := times (col t i) (col t j)
    let r := (splitPoly xy.toNat t.code).2
    have mul := times_spec (col t i) (col t j)
    change localP t ((_ * _) %ₘ atom t.code) l + ((atom (col t i)*atom (col t j)).coeff n)*deltaVec t l=_
    rw [residueOfBits mon deg small eq,←mul,synth_full]
    change decoder 15 (row t) (synth 15 (word r)) l + scalar (xy.getLsbD n)*deltaVec t l=_
    rw [decodeBits,←carryBit,←xorBit]
    rw [show (project (row t) (word r) 15 ^^^ (if xy.getLsbD n then carry t else 0)) = _ from out]
    split
    · exact hot i l
    · simp [scalar]
  have solved : L (localE t u * localE t v)=u*v := by
    funext l
    simp only [expand,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,
      Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,pairs]
    simp [mul_ite,mul_comm]
  change localP t (_ %ₘ _) + ((localE t u*localE t v).coeff n) • deltaVec t = _ at solved
  rw [coeff_mul_add_eq_of_natDegree_le (bounded t ok u) (bounded t ok v)] at solved
  exact solved
end LinkedBits

namespace LinkedRange
open LinkedBits
open PackingBits Finset Polynomial
private def places : Array Place := #[
  ⟨12,6342,#[717,1362,2470,1434,1134,836,278,556],#[67,50,154,74,2,26,170,242,234,202,98,170],196⟩,
  ⟨3,11,#[1,2],#[1,0,2],0⟩,
  ⟨3,13,#[1,2],#[1,0,2],0⟩,
  ⟨4,31,#[1,2],#[1,0,2,0],0⟩,
  ⟨5,37,#[3,2,6],#[3,2,2,2,6],0⟩,
  ⟨5,41,#[3,2,6],#[3,2,2,2,6],0⟩,
  ⟨5,47,#[3,2,6],#[3,2,2,2,6],0⟩,
  ⟨5,55,#[3,2,6],#[3,2,2,2,6],0⟩,
  ⟨5,59,#[3,2,6],#[3,2,2,2,6],0⟩,
  ⟨5,61,#[3,2,6],#[3,2,2,2,6],0⟩,
  ⟨6,67,#[3,2,6],#[3,2,2,2,6,0],0⟩,
  ⟨6,73,#[3,2,6],#[3,2,2,2,6,0],0⟩,
  ⟨6,87,#[3,2,6],#[3,2,2,2,6,0],0⟩,
  ⟨6,91,#[3,2,6],#[3,2,2,2,6,0],0⟩,
  ⟨6,97,#[3,2,6],#[3,2,2,2,6,0],0⟩,
  ⟨6,103,#[3,2,6],#[3,2,2,2,6,0],0⟩,
  ⟨6,109,#[3,2,6],#[3,2,2,2,6,0],0⟩,
  ⟨6,115,#[3,2,6],#[3,2,2,2,6,0],0⟩,
  ⟨8,283,#[3,6,53,55],#[13,12,12,12,14,11,15,9],0⟩,
  ⟨8,285,#[3,6,51,49],#[13,12,12,12,14,11,15,11],0⟩,
  ⟨14,28086,#[5653,930,13334,4958,2710,6014,2508,5736,3758],#[211,242,66,402,442,178,146,106,426,482,154,130,74,474],388⟩,
  ⟨2,7,#[1],#[1,0],0⟩
]
private def bezoutRows : Array ℕ := #[
  0x41680f0097a01d47d380341f5a00e0047800205b6002c0e780041b7a00bc276801e06da00243a5800d1056005804880010d2e0028183800516ca006022080051e6e001c49d8006,
  0x8000c0011f53000a026000380c0000800cc003802e000400740030025000c00c4003803c000800ac001801c0008006c0008006000600200030019000400240028010000a00380018002,
  0x280020006657c00380aa00080384000800a000e00e8003003700060068002803e0004006c0030023000e00a0001800e000c007c002001100020018002801c0004003c003800c,
  0x1200080000000000600a800680b2000400240058022001000ac0078032000a00680018008001c0084000800600140054003000d000e003000580180008003c004001b,
  0x600010026d11c0058056001001340018004002400dc00b003f000c002c00c003d002600a000e003900080024008801c002800640010003003200780038006,
  0x3a000800a3711003a0340000800a000a00380080039001a00480070017001600500040011003c00dc009002f0004000c008801a00360040006000d,
  0x80003001e5594007806e003a030800b80380008003c00d8020000e00280098024002a00b80010005002400a400e8010001e002000f8014,
  0x140004009a775001e01780068042002a00880090025000c003400b802a003600b0002800e003c00a4009803c000e001800f8018,
  0x88002001055dc00d00a9001001bc00d8034000a0020003800c003800cc0018004002400f40098036002a00e8005800a,
  0x34000c00a25350002003000d00bb003a00f8008802c00120058005801200300094009003b001a00500078010,
  0x16000300081bdc01b00d50030019c01500350018002c01c00270036005800b80100034007401a0033,
  0x30000401da693004a022000d8064005000c400100030026006001d0023000800140088016,
  0x1c8002000a1a2400f0061004802fc008001b0014003400e0017005a00d00138020,
  0x3c0004017b5d90038018c01b80f0007200980018002005c00c4009801e,
  0x1680020056b82c00f0057003a017801e8036001000240080011,
  0x70000c01f3a370034013400c0043006800fc007800e,
  0xa00010002040c01080ec0064024c010802a,
  0x42000801bbbb10044036401d0085,
  0x6880020158ee7c03d807a,
  0x174000c0632fc9,
  0xa288001,
  0x0
]
private def t (i : Fin 22) := places.getD i.val default
private noncomputable def g (i : Fin 22) := atom (t i).code
private def m (i : Fin 22) := arity (t i)
set_option maxRecDepth 8192
private theorem good : ∀ i,Good (t i) := by decide +kernel
private theorem quiet : ∀ i : Fin 22, i≠0 → i≠20 → Silent (t i) ∧ (t i).delta=0 := by decide +kernel
private def validPair (i j : Fin 22) :=
  let ab := (bezoutRows.getD i.val 0) >>> (30*(j.val-i.val-1))
  times (ab%32768) (t i).code ^^^ times ((ab/32768)%32768) (t j).code == 1
private def separate (i j : Fin 22) : Bool :=
  !((i==0 && (j==20 || j==21)) || (i==3 && j==20))
private theorem allPairs : ∀ i j : Fin 22,i<j → separate i j=true → validPair i j=true := by decide +kernel
private def masks : Array ℕ := #[1015,1049590,1023,2039,263159,2047,4087,264183,4095,8183,266231,8191,16375,270327,16383,32759,278519,32767,65527,294903,65535,131063,327671,131071,262135,393207,262143,393215,524279,917495,524287,917503,1048567,2097142,1048575]
private def selected (k : ℕ) := Finset.univ.filter fun i : Fin 22 => (masks.getD (k-30) 0).testBit i.val
private def center (k : ℕ) : Fin 22 := if (masks.getD (k-30) 0).testBit 0 then 0 else 20
private def Checked (k : ℕ) : Prop :=
  center k ∈ selected k ∧ (∀ i∈selected k, i≠center k → i≠0 ∧ i≠20) ∧
  (∀ i∈selected k,∀ j∈selected k, i<j → separate i j=true) ∧
  (∑ i∈selected k,m i)=k ∧ (∑ i∈selected k,(t i).degree)=2*k-12
private instance (k : ℕ) : Decidable (Checked k) := by unfold Checked; infer_instance
private theorem checked : ∀ x : Fin 35,Checked (x.val+30) := by decide +kernel

noncomputable section
private theorem props (i) : (g i).Monic ∧ (g i).natDegree=(t i).degree :=
  leading _ _ (good i).2.1 (good i).2.2.1
private def reorder {α β : Type} (s : α → β) : (β → F) →ₗ[F] (α → F) :=
  LinearMap.pi fun i => LinearMap.proj (s i)

def Packing (k d : ℕ) := ∃ (e : V k → Poly) (p : Poly → V k),
    (∀ a b,e (a+b)=e a+e b) ∧ (∀ a b,p (a+b)=p a+p b) ∧
    (∀ a n,d≤n → (e a).coeff n=0) ∧ ∀ a b i,p (e a*e b) i=a i*b i

theorem result : ∀ k : ℕ,30≤k → k≤64 → Packing k (2*k-12) := by
  intro k lo hi
  let ix : Fin 35 := ⟨k-30,by omega⟩
  have yes := checked ix
  rw [show ix.val+30=k by dsimp [ix]; omega] at yes
  let S := ↥(selected k)
  let c : S := ⟨center k,yes.1⟩
  let gs (i : S) := g i.val
  let ms (i : S) := m i.val
  let e (i : S) := localE (t i.val)
  let p (i : S) := localP (t i.val)
  let delta (i : S) := deltaVec (t i.val)
  have cop : Pairwise fun i j : S => IsCoprime (gs i) (gs j) := by
    have forward (i j : S) (lt : i.val<j.val) : IsCoprime (gs i) (gs j) :=
      coprimeOfBits _ _ _ _ (beq_iff_eq.mp (allPairs _ _ lt (yes.2.2.1 _ i.property _ j.property lt)))
    intro i j ne
    have diff : i.val≠j.val := fun h => ne (Subtype.ext h)
    rcases lt_or_gt_of_ne diff with a|b
    · exact forward i j a
    · exact (forward j i b).symm
  have quietOn (i : S) (ne : i≠c) := quiet i.val
    (yes.2.1 _ i.property (fun eq => ne (Subtype.ext eq))).1
    (yes.2.1 _ i.property (fun eq => ne (Subtype.ext eq))).2
  have width : LinkedCRT.total gs=2*k-12 := by
    change (∑ i : S,(g i.val).natDegree)=_
    simp only [(props _).2]
    rw [Finset.sum_coe_sort (selected k) (fun i => (t i).degree)]
    exact yes.2.2.2.2
  let E := LinkedAssembly.E gs ms e
  let D := LinkedAssembly.D gs ms p delta cop
  obtain ⟨deg,mul⟩ := LinkedAssembly.works gs ms e p delta c
    (fun i => (props i.val).1) (fun i => (props i.val).2.symm ▸ (good i.val).1) cop
    (fun i u => (props i.val).2.symm ▸ bounded _ (good i.val) u)
    (fun i ne u => (props i.val).2.symm ▸ silentTop _ (quietOn i ne).1 u)
    (fun i ne => by
      funext j
      change scalar (((BitVec.ofNat _ (t i.val).delta)).getLsbD j.val)=0
      rw [(quietOn i ne).2]; simp [scalar])
    (fun i u v => by dsimp only [gs,e,p,delta]; rw [(props i.val).2]; exact correct _ (good i.val) u v)
  have size : Fintype.card (LinkedAssembly.Channels ms)=k := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
    change (∑ i : S,m i.val)=_
    rw [Finset.sum_coe_sort (selected k) m]
    exact yes.2.2.2.1
  let s : LinkedAssembly.Channels ms ≃ Fin k := (Fintype.equivFin _).trans (finCongr size)
  let ee := E.comp (reorder s)
  let pp := (reorder s.symm).comp D
  refine ⟨ee,pp,ee.map_add,pp.map_add,?_,?_⟩
  · intro a n hn
    have old : (E (reorder s a)).natDegree ≤ LinkedCRT.total gs-1 := deg (reorder s a)
    rw [width] at old
    exact coeff_eq_zero_of_natDegree_lt (show (E (reorder s a)).natDegree<n by omega)
  · intro a b i
    have out := congrFun (mul (reorder s a) (reorder s b)) (s.symm i)
    change D (E (reorder s a)*E (reorder s b)) (s.symm i)=_ at out ⊢
    simpa only [reorder,LinearMap.pi_apply,LinearMap.proj_apply,Pi.mul_apply,Equiv.apply_symm_apply] using out
end
end LinkedRange

end B_0cfb0ec2541b1d08cf4d9a01dca19b89f7eb7e55afd4e9173cacdcb47d19bd50

-- Source: PackedWidthPrior
namespace B_5a31c8191183879f3595f8349350fb467c6f7c6f8ee6a4b03e62c45007392258
namespace CubicWords
open Module LinearMap Finset Polynomial
abbrev F := ZMod 2
abbrev V (n : ℕ) := Fin n → F
def scalar (b : Bool) : F := if b then 1 else 0
def bit (w i : ℕ) := scalar (w.testBit i)
noncomputable def form (n w : ℕ) : V n →ₗ[F] F := ∑ i : Fin n, bit w i.val • LinearMap.proj i

private theorem sxor (a b : Bool) : scalar (a ^^ b)=scalar a+scalar b := by
  cases a <;> cases b <;> decide
@[simp] theorem bit_xor (a b i : ℕ) : bit (a ^^^ b) i=bit a i+bit b i := by
  simp only [bit,Nat.testBit_xor,sxor]
theorem form_xor (n a b : ℕ) : form n (a ^^^ b)=form n a+form n b := by
  simp [form,bit_xor,add_smul,Finset.sum_add_distrib]
@[simp] theorem form_zero (n : ℕ) : form n 0=0 := by simp [form,bit,scalar]
theorem form_single (n w : ℕ) (j : Fin n) : form n w (Pi.single j 1)=bit w j := by
  classical
  simp [form,LinearMap.sum_apply,Pi.single_apply,smul_eq_mul,LinearMap.smul_apply]
def spanWords : List ℕ → List ℕ
  | [] => [0]
  | a::l => let rest := spanWords l; rest ++ rest.map (fun v => a ^^^ v)

theorem agreeSpan {n : ℕ} {u v : V n} {l : List ℕ}
    (same : ∀ a∈l,form n a u=form n a v) {w} (hw : w∈spanWords l) : form n w u=form n w v := by
  induction l generalizing w with
  | nil => simp only [spanWords,List.mem_cons,List.not_mem_nil,or_false] at hw; subst w; simp
  | cons a l ih =>
    rcases List.mem_append.mp hw with old|new
    · exact ih (fun z hz => same z (List.mem_cons_of_mem _ hz)) old
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp new
      simp only [form_xor,LinearMap.add_apply]
      rw [same a (List.mem_cons_self ..),ih (fun z hz => same z (List.mem_cons_of_mem _ hz)) hy]
end CubicWords

namespace CubicMoment
open _root_.B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open Module LinearMap Polynomial Finset CubicWords
abbrev Poly := Polynomial F
def encode (n : ℕ) (f : ℕ → F) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin n => decide (f i.val=1))).toNat
theorem encoded {n i : ℕ} (f : ℕ → F) (hi : i<n) : bit (encode n f) i=f i := by
  change scalar ((BitVec.ofBoolListLE (List.ofFn fun j : Fin n => decide (f j.val=1))).getLsbD i)=_
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  have two : ∀ a : F,a=0 ∨ a=1 := by decide
  rcases two (f i) with h|h <;> simp [hi,h,scalar]
theorem encode_bound (n : ℕ) (f : ℕ → F) : encode n f<2^n := by
  unfold encode
  simpa using (BitVec.ofBoolListLE (List.ofFn fun i : Fin n => decide (f i.val=1))).isLt

def Rec (len mask : ℕ) (h : ℕ → F) := ∀ j, j<len-3 →
    ∑ i : Fin 4, bit mask i.val * h (j+i.val)=0

/-- A nonzero leading coefficient determines every interior moment once three boundary bits are fixed. -/
theorem unique {len mask r : ℕ} (r4 : r<4) (lead : bit mask r=1)
    (above : ∀ i : Fin 4, r < i.val → bit mask i.val=0)
    {a b : ℕ → F} (ra : Rec len mask a) (rb : Rec len mask b)
    (edge : ∀ (i : ℕ), i < len → (i < r ∨ len - 3 + r ≤ i) → a i=b i) :
    ∀ (i : ℕ), i < len → a i=b i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hlen
    by_cases bd : i < r ∨ len - 3 + r ≤ i
    · exact edge i hlen bd
    let j := i-r
    have ij : j+r=i := by dsimp [j]; omega
    have small : j<len-3 := by dsimp [j]; omega
    have diff : ∑ t : Fin 4,bit mask t.val*(a (j+t.val)-b (j+t.val))=0 := by
      simp only [mul_sub,Finset.sum_sub_distrib,ra j small,rb j small,sub_self]
    rw [Finset.sum_eq_single (⟨r,r4⟩ : Fin 4)] at diff
    · simpa only [lead,one_mul,ij,sub_eq_zero] using diff
    · intro t _ ne
      have neq : t.val≠r := fun eq => ne (Fin.ext eq)
      by_cases lt : t.val<r
      · rw [ih (j+t.val) (by omega) (by omega),sub_self,mul_zero]
      · rw [above t (by omega),zero_mul]
    · simp

theorem moments {d : ℕ} (hd : 4≤d) (p : Poly →ₗ[F] F) {g : Poly} (nz : g≠0)
    (short : PackingReduction.Short 4 g)
    (ann : ∀ q,PackingReduction.Short (2*d-4) q → p (g*q)=0) :
    ∃ mask : ℕ, 0<mask ∧ mask<16 ∧ Rec (2*d-1) mask (fun j => p (X^j)) := by
  let mask := encode 4 g.coeff
  have bound : mask<16 := encode_bound 4 _
  have ok (i : Fin 4) : bit mask i.val=g.coeff i.val := encoded _ i.isLt
  have pos : 0<mask := by
    by_contra! h
    have z : mask=0 := by omega
    apply nz
    ext j; rw [coeff_zero]
    by_cases hj : j<4
    · have eq := ok ⟨j,hj⟩
      rw [z] at eq; exact eq.symm.trans (by simp [bit,scalar])
    · exact short j (by omega)
  refine ⟨mask,pos,bound,?_⟩; intro j hj
  have hx : PackingReduction.Short (2*d-4) ((X:Poly)^j) := by
    intro t ht; simp [coeff_X_pow,show t≠j by omega]
  have result := ann _ hx
  have rep : g=∑ i : Fin 4,C (g.coeff i.val)*X^i.val := by
    have deg := (degree_lt_iff_coeff_zero g 4).mpr short
    have nd : g.natDegree<4 := by rw [degree_eq_natDegree nz] at deg; exact WithBot.coe_lt_coe.mp deg
    calc
      g = ofFn 4 (toFn 4 g) := (ofFn_comp_toFn_eq_id_of_natDegree_lt nd).symm
      _ = _ := by rw [ofFn_eq_sum_monomial]; simp [C_mul_X_pow_eq_monomial, toFn, lcoeff]
  rw [rep,Finset.sum_mul,map_sum] at result
  have term (t : Fin 4) : p (C (g.coeff t.val)*X^t.val*X^j)=bit mask t.val*p (X^(j+t.val)) := by
    rw [ok,mul_assoc,←pow_add,Nat.add_comm t.val j,←smul_eq_C_mul,map_smul,smul_eq_mul]
  simpa only [term] using result
end CubicMoment

namespace CubicBank
open CubicWords CubicMoment
def parity (m w j : ℕ) := ((m.testBit 0 && w.testBit j) ^^
  (m.testBit 1 && w.testBit (j+1))) ^^ ((m.testBit 2 && w.testBit (j+2)) ^^
  (m.testBit 3 && w.testBit (j+3)))
def edgeAt (len r z : ℕ) := if z<r then z else len-3+z
/-- The three initial-value sequences for each recurrence, through moment 36. -/
def columns : Array ℕ := #[
  0x0,0x0,0x0,0x1,0x0,0x0,0x1fffffffff,0x0,0x0,
  0x1,0x2,0x0,0x1555555555,0xaaaaaaaaa,0x0,0x1,0x1ffffffffe,0x0,
  0x1b6db6db6d,0xdb6db6db6,0x0,0x1,0x2,0x4,0x1249249249,0x492492492,0x924924924,
  0x1,0xaaaaaaaaa,0x1555555554,0xe9d3a74e9,0x13a74e9d3a,0x74e9d3a74,0x1,0x2,0x1ffffffffc,
  0xb972e5cb9,0x172e5cb972,0x5cb972e5c,0x1,0x16db6db6da,0x1b6db6db6c,0x1999999999,0xaaaaaaaaa,0xccccccccc]
def word (len m seed : ℕ) : ℕ :=
  let r := m.log2
  let col := fun i => if seed.testBit i then columns[(m-1)*3+i]?.getD 0 else 0
  let width := len-3+r
  ((col 0 ^^^ col 1 ^^^ col 2) % 2^width) ||| ((seed >>> r) <<< width)
def part (m w z : ℕ) := if m.testBit z then w >>> z else 0
def residual (m w : ℕ) := (part m w 0 ^^^ part m w 1) ^^^ (part m w 2 ^^^ part m w 3)
private theorem residualBit (m w j : ℕ) : (residual m w).testBit j=parity m w j := by
  have term (z) : (part m w z).testBit j=(m.testBit z && w.testBit (j+z)) := by
    cases h : m.testBit z <;> simp [part,h,Nat.add_comm]
  simp [residual,Nat.testBit_xor,term,parity]
def valid (len : ℕ) : Bool := (List.range 15).all fun m₀ =>
  let m := m₀+1
  let r := m.log2
  r<4 && m.testBit r && ((List.range 4).all fun t => t≤r || !m.testBit t) &&
  ((List.range 8).all fun s =>
    let w := word len m s
    ((List.range 3).all fun z => w.testBit (edgeAt len r z)==s.testBit z) &&
    ((residual m w)%2^(len-3)==0))

private theorem sumParity (m w j : ℕ) : (∑ i : Fin 4, bit m i.val*bit w (j+i.val))=scalar (parity m w j) := by
  have mulBool (a b : Bool) : scalar (a && b)=scalar a*scalar b := by cases a <;> cases b <;> decide
  have addBool (a b : Bool) : scalar (a ^^ b)=scalar a+scalar b := by cases a <;> cases b <;> decide
  simp [Fin.sum_univ_succ,parity,bit,mulBool,addBool,add_assoc]
theorem coverage {len m : ℕ} (long : 3≤len) (v : valid len=true) (mp : 0<m) (mb : m<16)
    (a : ℕ → F) (ha : Rec len m a) : ∃ s<8,∀ i, i<len → bit (word len m s) i=a i := by
  let r := m.log2
  let s := encode 3 (fun z => a (edgeAt len r z))
  have hs : s<8 := encode_bound 3 _
  have check := List.all_eq_true.mp v (m-1) (List.mem_range.mpr (by omega))
  rw [show m-1+1=m by omega] at check
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at check
  obtain ⟨⟨⟨r4,lead⟩,above⟩,seeds⟩ := check
  obtain ⟨edges,recs⟩ := seeds s hs
  refine ⟨s,hs,unique (r:=r) r4 (by simp [bit,r,lead,scalar]) ?_ ?_ ha ?_⟩
  · intro i gt
    rcases above i.val i.isLt with small|zero
    · exact (Nat.not_lt_of_ge small gt).elim
    · simp [bit,zero,scalar]
  · intro j hj
    have all := congrArg (fun n : ℕ => n.testBit j) recs
    have off : parity m (word len m s) j=false := by
      simpa only [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,residualBit,Nat.zero_testBit] using all
    rw [sumParity,off]; rfl
  · intro i hi bd
    obtain ⟨z,z3,ez⟩ : ∃ z, z<3 ∧ edgeAt len r z=i := by
      rcases bd with head|tail
      · exact ⟨i,by omega,if_pos head⟩
      · refine ⟨i-(len-3),by omega,?_⟩
        unfold edgeAt; rw [if_neg (by omega)]; omega
    rw [←ez]; change scalar (_)=_
    rw [edges z z3]
    exact encoded _ z3
end CubicBank

namespace CubicPair
open CubicWords CubicMoment Polynomial LinearMap
def chooseWord (v j rest : ℕ) := if v.testBit j then rest else 0
def row (d h j : ℕ) := (h >>> j) % 2^d
def rowOK (d h l a b : ℕ) := (List.range d).all fun j => row d h j ==
  (chooseWord l j l ^^^ chooseWord a j b ^^^ chooseWord b j a)
private theorem chooseBit (v j w t : ℕ) : bit (chooseWord v j w) t=bit v j*bit w t := by
  cases h : v.testBit j <;> simp [chooseWord,bit,h,scalar]
private theorem ofSingle {d : ℕ} (i : Fin d) : ofFn d (Pi.single i (1:F))=X^i.val := by
  ext j
  by_cases hj : j<d
  · rw [ofFn_coeff_eq_val_of_lt _ hj,coeff_X_pow,Pi.single_apply]
    simp [Fin.ext_iff,eq_comm]
  · rw [ofFn_coeff_eq_zero_of_ge _ (by omega), coeff_X_pow,ite_eq_right (by omega)]
noncomputable def tensor {d : ℕ} (a b : ℕ) : V d →ₗ[F] (V d →ₗ[F] F) :=
  (form d a).smulRight (form d b)
theorem expansion {d h l a b : ℕ} (p : Poly →ₗ[F] F)
    (mom : ∀ i, i<2*d-1 → bit h i=p (X^i)) (ok : rowOK d h l a b=true) (u v : V d) :
    p (ofFn d u*ofFn d v) = form d l u*form d l v + form d a u*form d b v + form d b u*form d a v := by
  let B := ((LinearMap.mul F Poly).compl₁₂ (ofFn d) (ofFn d)).compr₂ p
  have id : B=tensor l l+tensor a b+tensor b a := by
    apply (Pi.basisFun F (Fin d)).ext; intro i
    apply (Pi.basisFun F (Fin d)).ext; intro j
    simp only [Pi.basisFun_apply]
    change p (ofFn d (Pi.single i 1)*ofFn d (Pi.single j 1))=
      form d l (Pi.single i 1)*form d l (Pi.single j 1)+form d a (Pi.single i 1)*form d b (Pi.single j 1)+form d b (Pi.single i 1)*form d a (Pi.single j 1)
    rw [ofSingle,ofSingle,←pow_add,←mom _ (by omega)]
    simp only [form_single]
    have eq := List.all_eq_true.mp ok i.val (List.mem_range.mpr i.isLt)
    have val := congrArg (fun w => bit w j.val) (eq_of_beq eq)
    rw [bit_xor,bit_xor,chooseBit,chooseBit,chooseBit] at val
    simpa [row,bit,Nat.testBit_mod_two_pow,j.isLt] using val
  exact LinearMap.congr_fun (LinearMap.congr_fun id u) v

theorem restrictForms {k d l a b : ℕ} (E : V k → V d) (i : Fin k)
    (prod : ∀ u v, u i*v i=form d l (E u)*form d l (E v)+form d a (E u)*form d b (E v)+form d b (E u)*form d a (E v)) :
    (∀ u, form d l (E u)=u i) ∧ ((∀ u,form d a (E u)=0) ∨ (∀ u,form d b (E u)=0) ∨ (∀ u,form d (a ^^^ b) (E u)=0)) := by
  have diag : ∀ x y z : F,x*x+y*z+z*y=x := by decide
  have sq : ∀ x : F,x*x=x := by decide
  have output (u) : form d l (E u)=u i := by
    calc
      _ = _ := (diag _ (form d a (E u)) (form d b (E u))).symm
      _ = _ := (prod u u).symm
      _ = _ := sq _
  refine ⟨output,?_⟩
  by_cases h : ∀ u,form d a (E u)=0
  · exact Or.inl h
  · push Not at h
    obtain ⟨x,nz⟩ := h
    have split : ∀ t : F,t=0 ∨ t=1 := by decide
    have one := (split _).resolve_left nz
    have cross (u) := prod x u
    simp only [output,one,one_mul] at cross
    rcases split (form d b (E x)) with z|o
    · exact Or.inr (Or.inl (fun u => by simpa [z,add_assoc] using (cross u).symm))
    · refine Or.inr (Or.inr (fun u => ?_))
      rw [form_xor,LinearMap.add_apply,add_comm]
      simpa [o,add_assoc] using (cross u).symm
end CubicPair

namespace CubicTables
open CubicWords CubicBank CubicPair
structure Entry where
  h : ℕ
  l : ℕ
  a : ℕ
  b : ℕ
  group : ℕ
deriving DecidableEq, Repr
def base (d : ℕ) := [1,2^d-1,2^(d-1)]
def masks (g : ℕ) : List ℕ := match g with
  | 0 => [8] | 1 => [15] | 2 => [1] | 3 => [7,14,9] | 4 => [11] | 5 => [13] | _ => []
def words (d : ℕ) (ms : List ℕ) := ms.flatMap fun m => (List.range 8).map (word (2*d-1) m)
def describe (d h : ℕ) : Entry := Id.run do
  let l := (List.range d).foldl (fun w i => if h.testBit (2*i) then w ||| (1 <<< i) else w) 0
  let alt := fun t => row d h t ^^^ chooseWord l t l
  let t := (List.range d).find? fun i => alt i != 0
  let a := (t.map alt).getD 0
  let j := (List.range d).find? fun i => a.testBit i
  let b := (j.map alt).getD 0
  let group := ((List.range 6).find? fun g => (words d (masks g)).contains h).getD 6
  return ⟨h,l,a,b,group⟩
def entries (d : ℕ) := ((words d ((List.range 15).map (·+1))).eraseDups).map (describe d)
def constraints (e : Entry) := [e.a,e.b,e.a ^^^ e.b]
def known (d : ℕ) (e : Entry) := (spanWords (base d)).contains e.l
def groupRows (d g : ℕ) := ((words d (masks g)).eraseDups.map (describe d)).filter fun e => !known d e
def slots (d g : ℕ) := ((groupRows d g).flatMap constraints).eraseDups
def extend (initial : List ℕ) (rows : List ℕ) : List ℕ := Id.run do
  let mut extra := []
  let mut covered := spanWords initial
  for x in rows do
    if !covered.contains x then
      extra := x::extra
      covered := covered ++ covered.map (fun v => x ^^^ v)
  return extra
def extra (d g w : ℕ) := extend (w::base d) ((groupRows d g).map Entry.l)
def limit (g : ℕ) := if g<4 then 1 else 2
def rowCheck (d : ℕ) := (entries d).all fun e => rowOK d e.h e.l e.a e.b &&
  (known d e || (e.group<6 && (groupRows d e.group).contains e && (constraints e).all fun w => 0<w && w<2^d))
def groupCheck (d : ℕ) := (List.range 6).all fun g =>
  let rows := groupRows d g
  (slots d g).all fun w =>
    let ex := extend (w::base d) (rows.map Entry.l)
    ex.length≤limit g && (rows.all fun e => (spanWords (w::base d++ex)).contains e.l)

theorem member {d m s : ℕ} (hm : 0<m) (mb : m<16) (sb : s<8) :
    describe d (word (2*d-1) m s) ∈ entries d := by
  apply List.mem_map_of_mem
  simp only [List.mem_eraseDups,words,List.mem_flatMap,List.mem_map,List.mem_range]
  exact ⟨m,⟨m-1,by omega,by omega⟩,s,sb,rfl⟩
end CubicTables

namespace CubicSeparation
open CubicWords CubicTables
def groups (tag : ℕ) := (List.range 6).filter (fun g => tag.testBit g)
def cost (tag : ℕ) := 3+((groups tag).map limit).sum
def chosenSet (k d tag : ℕ) := (((groups tag).filter (· != 3)).take (d-k+1))
def systems (k d : ℕ) := (((List.range 64).filter (fun tag => decide (k≤cost tag))).map (chosenSet k d)).eraseDups
def dot : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => false
  | d+1,w,v => dot d w v ^^ (w.testBit d && v.testBit d)
def vector (d w : ℕ) : V d := fun j => bit w j.val
theorem pairing (d w v : ℕ) : form d w (vector d v)=scalar (dot d w v) := by
  have bx (a b : Bool) : scalar (a ^^ b)=scalar a+scalar b := by cases a <;> cases b <;> decide
  have ba (a b : Bool) : scalar (a && b)=scalar a*scalar b := by cases a <;> cases b <;> decide
  have s (n : ℕ) : (∑ i : Fin n, bit w i.val*bit v i.val)=scalar (dot n w v) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Fin.sum_univ_castSucc, dot,bx,ba,←ih]; rfl
  simpa [form,vector,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] using s d
def cut (d : ℕ) (rows : List ℕ) (w : ℕ) := match rows.find? (dot d w) with
  | none => rows
  | some p => ((rows.erase p).map (fun v => if dot d w v then v ^^^ p else v))
def targets (S : List ℕ) (g : ℕ) := S.filter (· != g)
def isolation (d : ℕ) (S : List ℕ) (g : ℕ) :=
  ((targets S g).flatMap (slots d)).foldl (cut d) ((List.range d).map (fun j => 1 <<< j))
def separated (d : ℕ) (S : List ℕ) := S.all fun g =>
  let others := (targets S g).flatMap (slots d)
  let vs := isolation d S g
  (slots d g).all fun w => vs.any fun v => dot d w v && others.all (fun a => !dot d a v)
def dimCheck (k d : ℕ) := (systems k d).all fun S =>
  d-k<S.length && S.Nodup && separated d S

theorem dimension {k d : ℕ} (E : V k →ₗ[F] V d) (inj : Function.Injective E)
    {S : List ℕ} (nd : S.Nodup) (sep : separated d S=true)
    (w : ℕ → ℕ) (good : ∀ g∈S, w g∈slots d g ∧ ∀ u,form d (w g) (E u)=0) :
    k+S.length≤d := by
  classical
  let A : V d →ₗ[F] V S.length := LinearMap.pi fun i => form d (w (S.get i))
  have onto : Function.Surjective A := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [←(Pi.basisFun F (Fin S.length)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    let g := S.get i
    have hg : g∈S := List.get_mem ..
    have hc := List.all_eq_true.mp (List.all_eq_true.mp sep g hg) (w g) (good g hg).1
    obtain ⟨v,_,hit,others⟩ := (by simpa only [List.any_eq_true,Bool.and_eq_true] using hc :
      ∃ v∈isolation d S g,dot d (w g) v=true ∧ ((targets S g).flatMap (slots d)).all (fun a => !dot d a v)=true)
    refine ⟨vector d v,?_⟩
    ext j
    rw [Pi.basisFun_apply,Pi.single_apply]
    change form d (w (S.get j)) (vector d v)=_
    by_cases same : j=i
    · subst j; rw [pairing,show dot d (w (S.get i)) v=true from hit]; simp [scalar]
    · have diff : S.get j≠g := fun h => same ((List.nodup_iff_injective_get.mp nd) h)
      have hj : S.get j∈S := List.get_mem ..
      have mem : w (S.get j)∈(targets S g).flatMap (slots d) := by
        apply List.mem_flatMap.mpr; exact ⟨_,List.mem_filter.mpr ⟨hj,by simpa using diff⟩,(good _ hj).1⟩
      have off := List.all_eq_true.mp others _ mem
      simp only [Bool.not_eq_true'] at off
      rw [pairing,off]; simp [scalar,same,Ne.symm same]
  let inc := E.codRestrict (LinearMap.ker A) (fun u => LinearMap.mem_ker.mpr (funext fun i => (good _ (List.get_mem S i)).2 u))
  have hi : Function.Injective inc := fun _ _ h => inj (congrArg Subtype.val h)
  have dim := LinearMap.finrank_le_finrank_of_injective hi
  have rank := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto] at rank
  simp only [V,finrank_top,Module.finrank_fin_fun] at dim rank
  omega
end CubicSeparation

namespace CubicSpectrum
open CubicWords CubicTables CubicSeparation
private theorem lenFlat {L : List ℕ} (f : ℕ → List ℕ)
    (bound : ∀ g∈L,(f g).length≤limit g) : (L.flatMap f).length≤(L.map limit).sum := by
  induction L with
  | nil => simp
  | cons g L ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (bound g (List.mem_cons_self ..)) (ih fun a ha => bound a (List.mem_cons_of_mem _ ha))

theorem exclude {k d : ℕ} (E : V k →ₗ[F] V d) (inj : Function.Injective E)
    (rows : rowCheck d=true) (table : groupCheck d=true) (dim : dimCheck k d=true)
    (real : ∀ i : Fin k, ∃ e∈entries d, (∀ u, form d e.l (E u)=u i) ∧
      ∃ w∈constraints e,∀ u, form d w (E u)=0) : False := by
  classical
  let Active (g : ℕ) := ∃ w∈slots d g,∀ u,form d w (E u)=0
  let pick (g : ℕ) := if h : Active g then h.choose else 0
  have ps {g} (h : Active g) : pick g∈slots d g ∧ ∀ u,form d (pick g) (E u)=0 := by
    simpa only [pick,dite_eq_left h] using h.choose_spec
  let bv := BitVec.ofBoolListLE (List.ofFn fun g : Fin 6 => decide (Active g.val))
  let tag := bv.toNat
  have bound : tag<64 := by simpa [tag,bv] using bv.isLt
  have active {g : ℕ} : g∈groups tag ↔ g<6 ∧ Active g := by
    simp only [groups,List.mem_filter,List.mem_range]
    by_cases small : g<6
    · simp only [small,true_and]
      change bv.getLsbD g=true ↔ Active g
      dsimp only [bv]
      rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
      simp [small]
    · simp [small]
  let f := fun g => extra d g (pick g)
  let L := base d ++ (groups tag).flatMap f
  have gains {g} (mem : g∈groups tag) :
      (f g).length≤limit g ∧ ∀ e∈groupRows d g, e.l∈spanWords (pick g::base d++f g) := by
    have ag := active.mp mem
    have yes := List.all_eq_true.mp (List.all_eq_true.mp table g (List.mem_range.mpr ag.1)) (pick g) (ps ag.2).1
    simpa only [extra,f,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] using yes
  let out : V k →ₗ[F] V L.length := LinearMap.pi fun j => (form d (L.get j)).comp E
  have unique : Function.Injective out := by
    intro u v eq; funext i
    have measured {w} (hw : w∈L) : form d w (E u)=form d w (E v) := by
      obtain ⟨j,hj⟩ := List.get_of_mem hw
      subst w; exact congrFun eq j
    have basic {w} (hw : w∈base d) := measured (List.mem_append_left _ hw)
    obtain ⟨e,he,output,w,hw,van⟩ := real i
    rw [←output u,←output v]
    by_cases basicRow : known d e=true
    · exact agreeSpan (fun a ha => basic ha) (List.contains_iff_mem.mp basicRow)
    have yes := List.all_eq_true.mp rows e he
    have no : known d e=false := Bool.eq_false_iff.mpr basicRow
    simp only [no,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at yes
    have small : e.group<6 := yes.2.1.1
    have gr : e∈groupRows d e.group := List.contains_iff_mem.mp yes.2.1.2
    have inS : w∈slots d e.group := by
      apply List.mem_eraseDups.mpr; exact List.mem_flatMap.mpr ⟨e,gr,hw⟩
    have ag : Active e.group := ⟨w,inS,van⟩
    have gm := active.mpr ⟨small,ag⟩
    apply agreeSpan _ ((gains gm).2 e gr)
    intro a ha
    rcases List.mem_cons.mp ha with rfl|hs
    · rw [(ps ag).2 u,(ps ag).2 v]
    · rcases List.mem_append.mp hs with hb|hex
      · exact basic hb
      · exact measured (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,gm,hex⟩))
  have rank := LinearMap.finrank_le_finrank_of_injective unique
  simp only [V,Module.finrank_fin_fun] at rank
  have lens := lenFlat f (fun g hg => (gains hg).1)
  have pay : k≤cost tag := by
    change k≤(base d ++ (groups tag).flatMap f).length at rank
    rw [List.length_append] at rank
    change k≤3+_; exact rank.trans (Nat.add_le_add_left lens 3)
  let S := chosenSet k d tag
  have ss : S∈systems k d := by
    apply List.mem_eraseDups.mpr; exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨List.mem_range.mpr bound,decide_eq_true pay⟩,rfl⟩
  have code := List.all_eq_true.mp dim S ss
  simp only [Bool.and_eq_true,decide_eq_true_eq] at code
  have upper := dimension E inj code.1.2 code.2 pick (fun g hg => by
    have hg' := List.mem_of_mem_take hg
    exact ps (active.mp (List.mem_filter.mp hg').1).2)
  omega
end CubicSpectrum

namespace CubicFinish
open _root_.B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open CubicWords CubicBank CubicTables CubicPair CubicMoment CubicSeparation Polynomial
def test (k d : ℕ) := valid (2*d-1) && rowCheck d && groupCheck d && dimCheck k d

theorem impossible {k d : ℕ} (long : 4≤d) (ok : test k d=true) : ¬PackingReduction.Cubic k d := by
  intro h
  obtain ⟨e,p,⟨he,short,prod⟩,hp,rec⟩ := h
  let E := (toFn d).comp (PackingReduction.linearize e he)
  have toPoly (u) : ofFn d (E u)=e u := by
    ext j
    by_cases hj : j<d
    · rw [ofFn_coeff_eq_val_of_lt _ hj]; rfl
    · rw [ofFn_coeff_eq_zero_of_ge _ (by omega),short u _ (by omega)]
  have inj : Function.Injective E := by
    intro x y heq; funext i
    have eq : e x=e y := by rw [←toPoly x,←toPoly y,heq]
    simpa only [prod,Pi.one_apply,mul_one] using congrArg (fun z => p (z*e 1) i) eq
  simp only [test,Bool.and_eq_true] at ok
  apply CubicSpectrum.exclude E inj ok.1.1.2 ok.1.2 ok.2
  intro i
  let f := (LinearMap.proj i).comp (PackingReduction.linearize p hp)
  obtain ⟨g,nz,sg,ann⟩ := rec i
  obtain ⟨m,mp,mb,recurrence⟩ := moments long f nz sg ann
  obtain ⟨s,sb,seq⟩ := coverage (by omega) ok.1.1.1 mp mb _ recurrence
  let h := word (2*d-1) m s
  let t := describe d h
  have ht : t∈entries d := member mp mb sb
  have cert := List.all_eq_true.mp ok.1.1.2 t ht
  simp only [Bool.and_eq_true] at cert
  have bil (u v) := expansion (h:=t.h) f seq cert.1 (E u) (E v)
  simp only [toPoly] at bil
  obtain ⟨output,alt⟩ := restrictForms E i (fun u v => (prod u v i).symm.trans (bil u v))
  refine ⟨t,ht,output,?_⟩
  rcases alt with a|b|ab
  · exact ⟨t.a,by simp [constraints],a⟩
  · exact ⟨t.b,by simp [constraints],b⟩
  · exact ⟨t.a ^^^ t.b,by simp [constraints],ab⟩
end CubicFinish

namespace CubicTests
open _root_.B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open CubicFinish CubicBank CubicTables CubicSeparation
set_option maxRecDepth 8192
private theorem certify {k d : ℕ} (a : valid (2*d-1)=true) (b : rowCheck d=true)
    (c : groupCheck d=true) (e : dimCheck k d=true) : test k d=true := by simp [test,a,b,c,e]
private theorem check19 : test 14 19=true := by apply certify <;> decide +kernel
private theorem check18 : test 13 18=true := by apply certify <;> decide +kernel
private theorem check17 : test 13 17=true := by apply certify <;> decide +kernel
private theorem check16 : test 12 16=true := by apply certify <;> decide +kernel
private theorem check15 : test 12 15=true := by apply certify <;> decide +kernel
private theorem check14 : test 11 14=true := by apply certify <;> decide +kernel
private theorem check13 : test 10 13=true := by apply certify <;> decide +kernel
private theorem check12 : test 10 12=true := by apply certify <;> decide +kernel
private theorem check11 : test 9 11=true := by apply certify <;> decide +kernel
private theorem check10 : test 9 10=true := by apply certify <;> decide +kernel
private theorem check9 : test 8 9=true := by apply certify <;> decide +kernel
private theorem check8 : test 7 8=true := by apply certify <;> decide +kernel
private theorem check7 : test 7 7=true := by apply certify <;> decide +kernel
private theorem check6 : test 6 6=true := by apply certify <;> decide +kernel
theorem noCase {q : ℕ × ℕ} (mem : q∈PackingEndpoint.smaller) : ¬PackingReduction.Cubic q.1 q.2 := by
  simp only [PackingEndpoint.smaller,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact impossible (by decide) check19
  · exact impossible (by decide) check18
  · exact impossible (by decide) check17
  · exact impossible (by decide) check16
  · exact impossible (by decide) check15
  · exact impossible (by decide) check14
  · exact impossible (by decide) check13
  · exact impossible (by decide) check12
  · exact impossible (by decide) check11
  · exact impossible (by decide) check10
  · exact impossible (by decide) check9
  · exact impossible (by decide) check8
  · exact impossible (by decide) check7
  · exact impossible (by decide) check6
end CubicTests

namespace ExactPacking
open CubicWords Polynomial
open _root_.B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
def PolyRMFE (k d : ℕ) : Prop :=
  ∃ (emb : (Fin k → ZMod 2) →ₗ[ZMod 2] Polynomial (ZMod 2))
    (proj : Polynomial (ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)),
    (∀ u, (emb u).degree < (d : WithBot ℕ)) ∧ ∀ u v, proj (emb u * emb v) = u * v
def Goal8_Rmfe16Tight := PolyRMFE 16 23

private theorem toPack {k d b : ℕ} (le : d≤b) (h : PolyRMFE k d) : PackingReduction.Pack k b := by
  obtain ⟨e,p,deg,mul⟩ := h
  refine ⟨e,p,⟨e.map_add,fun u j hj => (degree_lt_iff_coeff_zero _ d).mp (deg u) j (le.trans hj),fun u v i => congrFun (mul u v) i⟩,p.map_add⟩
private theorem restrict16 {k d : ℕ} (hk : 16≤k) (hd : d≤23) (h : PolyRMFE k d) : PackingReduction.Pack 16 23 := by
  obtain ⟨c⟩ := PackingReduction.code_of_pack (n:=22) (toPack hd h)
  have size : 16≤Module.finrank F (V k) := by simpa only [V,Module.finrank_fin_fun] using hk
  obtain ⟨e,p,_,hw,ha,_⟩ := PackingReduction.normalize c size
  exact ⟨e,p,hw,ha⟩

def LinearPacking (k d : ℕ) : Prop :=
  ∃ (e : V k → Polynomial F) (p : Polynomial F → V k), IsLinearMap F e ∧ IsLinearMap F p ∧
    (∀ u,(e u).degree < (d : WithBot ℕ)) ∧ ∀ u v,p (e u*e v)=u*v

/-- The selected representation and the original goal quantify over exactly the same maps. -/
theorem modelEquiv {k d : ℕ} : LinearPacking k d ↔ PolyRMFE k d := by
  constructor
  · rintro ⟨e,p,he,hp,deg,mul⟩
    exact ⟨IsLinearMap.mk' e he,IsLinearMap.mk' p hp,deg,mul⟩
  · rintro ⟨e,p,deg,mul⟩
    exact ⟨e,p,e.isLinear,p.isLinear,deg,mul⟩

private theorem anchorBound (reduce : PackingReduction.Pack 16 23 →
    ∃ q ∈ PackingEndpoint.smaller, PackingReduction.Cubic q.1 q.2) :
    ¬Goal8_Rmfe16Tight ∧ (∀ k d, d≤23 → PolyRMFE k d → k≤15) := by
  have no (h : PackingReduction.Pack 16 23) : False := by
    obtain ⟨q,mem,hc⟩ := reduce h
    exact CubicTests.noCase mem hc
  refine ⟨fun h => no (toPack (le_refl 23) h),?_⟩
  intro k d hd h; by_contra! large
  exact no (restrict16 (by omega) hd h)

/-- Width 23 cannot pack 16 binary products. Every input width up to 23 permits at most 15. -/
theorem result : ¬ LinearPacking 16 23 ∧ (∀ k d, d≤23 → LinearPacking k d → k≤15) := by
  refine And.casesOn PackingAnswer.result ?_
  intro _ red
  obtain ⟨negative,capacity⟩ := anchorBound red.2
  exact ⟨fun h => negative (modelEquiv.mp h),fun k d le h => capacity k d le (modelEquiv.mp h)⟩
end ExactPacking

end B_5a31c8191183879f3595f8349350fb467c6f7c6f8ee6a4b03e62c45007392258

namespace B_ec0f60edec414399a69382d5350dbfee78613360c1e659c9354c1da8becc1da1
namespace WidthLadder
section
open Module LinearMap Finset
open _root_.B_5a31c8191183879f3595f8349350fb467c6f7c6f8ee6a4b03e62c45007392258
open CubicWords CubicTables CubicSeparation

def independentRows : List ℕ → Bool
  | [] => true
  | a::l => !(spanWords l).contains a && independentRows l

private theorem spanShort {d : ℕ} {l : List ℕ} (small : ∀ a∈l,a<2^d) {w} (h : w∈spanWords l) :
    w<2^d := by
  induction l generalizing w with
  | nil => simp [spanWords] at h; rw [h]; exact Nat.two_pow_pos _
  | cons a l ih =>
    have hs x (hx : x∈l) := small x (List.mem_cons_of_mem _ hx)
    rcases List.mem_append.mp h with old|new
    · exact ih hs old
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp new
      exact Nat.xor_lt_two_pow (small _ (List.mem_cons_self ..)) (ih hs hv)

private theorem formInjective {d a b : ℕ} (ha : a<2^d) (hb : b<2^d)
    (h : form d a = form d b) : a=b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<d
  · have eq := LinearMap.congr_fun h (Pi.single (⟨i,hi⟩ : Fin d) 1)
    rw [form_single,form_single] at eq
    change scalar (a.testBit i) = scalar (b.testBit i) at eq
    cases ea : a.testBit i <;> cases eb : b.testBit i <;> simp [ea,eb,scalar] at eq ⊢
  · have hp : 2^d ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hp), Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hp)]

private noncomputable def measured (d : ℕ) (l : List ℕ) :=
  Submodule.span F (form d '' {x | x∈l})

private theorem measuredWord {d : ℕ} {l : List ℕ} {f} (h : f∈measured d l) :
    ∃ w∈spanWords l, form d w=f := by
  induction l generalizing f with
  | nil =>
    have zero : f=0 := by simpa [measured] using h
    exact ⟨0,by simp [spanWords],by rw [form_zero,zero]⟩
  | cons a l ih =>
    have decomp : measured d (a::l) = Submodule.span F {form d a} ⊔ measured d l := by
      have set : {x | x∈a::l} = insert a {x | x∈l} := by ext x; exact List.mem_cons
      simp only [measured,set,Set.image_insert_eq,Submodule.span_insert]
    rw [decomp] at h
    obtain ⟨x,hx,y,hy,eq⟩ := Submodule.mem_sup.mp h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨w,hw,rfl⟩ := ih hy
    have binary : ∀ t : F,t=0 ∨ t=1 := by decide
    rcases binary c with rfl|rfl
    · exact ⟨w,List.mem_append_left _ hw,by simpa using eq⟩
    · exact ⟨a ^^^ w,List.mem_append_right _ (List.mem_map.mpr ⟨_,hw,rfl⟩),by simpa [form_xor] using eq⟩

private theorem rowsRank (d : ℕ) (l : List ℕ) (ok : independentRows l=true) (small : ∀ a∈l,a<2^d) :
    l.length≤finrank F (measured d l) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    simp only [independentRows, Bool.and_eq_true, Bool.not_eq_true'] at ok
    have hs x (hx : x∈l) := small x (List.mem_cons_of_mem _ hx)
    have hsub : measured d l ≤ measured d (a::l) :=
      Submodule.span_mono (Set.image_mono (fun _ hx => List.mem_cons_of_mem _ hx))
    have ha : form d a ∈ measured d (a::l) := Submodule.subset_span ⟨a,List.mem_cons_self ..,rfl⟩
    have hn : form d a ∉ measured d l := by
      intro hin
      obtain ⟨w,hw,eq⟩ := measuredWord hin
      have hm : a∈spanWords l := (formInjective (spanShort hs hw) (small _ (List.mem_cons_self ..)) eq) ▸ hw
      simp at ok
      exact ok.1 hm
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hsub (fun eq => hn (eq.symm ▸ ha)))
    have h := ih ok.2 hs
    simp only [List.length_cons]; omega

theorem codimension {k d : ℕ} (E : V k →ₗ[F] V d) (inj : Function.Injective E) (l : List ℕ)
    (ok : independentRows l=true) (small : ∀ a∈l,a<2^d) (van : ∀ a∈l,∀ u, form d a (E u)=0) :
    k+l.length≤d := by
  have sub : measured d l ≤ (range E).dualAnnihilator := by
    apply Submodule.span_le.mpr
    rintro f ⟨w,hw,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨u,rfl⟩
    exact van w hw u
  have h := le_trans (rowsRank d l ok small) (Submodule.finrank_mono sub)
  have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq (range E)
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_fin_fun,Module.finrank_fin_fun] at dim
  exact (Nat.add_le_add_left h k).trans dim.le
end

section
open Module LinearMap Finset
open _root_.B_5a31c8191183879f3595f8349350fb467c6f7c6f8ee6a4b03e62c45007392258
open CubicWords CubicTables CubicSeparation

def mask (L : List ℕ) : ℕ := L.foldl (fun m w => m ||| (1 <<< w)) 0

private theorem maskBit (L : List ℕ) : ∀ a x, (a.testBit x=true ∨ x∈L) →
    (L.foldl (fun m w => m ||| (1 <<< w)) a).testBit x=true := by
  induction L with
  | nil => intro a x h; simpa using h
  | cons w L ih =>
    intro a x h
    rcases h with h|h
    · exact ih _ _ (Or.inl (by simp [Nat.testBit_or,h]))
    · rcases List.mem_cons.mp h with rfl|h
      · exact ih _ _ (Or.inl (by simp [Nat.testBit_or,Nat.testBit_shiftLeft]))
      · exact ih _ _ (Or.inr h)

def lastOK (m : ℕ) (sp : List ℕ) (w : ℕ) := sp.all fun x => !m.testBit x && !m.testBit (w ^^^ x)

def chooseM (d m : ℕ) : List ℕ → List ℕ → Bool
  | [], sp => sp.all fun x => !m.testBit x
  | g::gs, sp => (slots d g).all fun w => decide (w<2^d) && !sp.contains w &&
      match gs with
      | [] => lastOK m sp w
      | _ => chooseM d m gs (sp ++ sp.map (w ^^^ ·))

def altM (d : ℕ) : List ℕ → Bool
  | [] => true
  | f::rest => (slots d f).all (fun w => decide (w<2^d)) && chooseM d (mask (slots d f)) rest [0]

private theorem stepM {d m w : ℕ} {sp : List ℕ} : ∀ {gs : List ℕ},
    (match gs with | [] => lastOK m sp w | _ => chooseM d m gs (sp ++ sp.map (w ^^^ ·)))=true →
    chooseM d m gs (sp ++ sp.map (w ^^^ ·))=true
  | [], h => by
    simp only [lastOK,List.all_eq_true,Bool.and_eq_true] at h
    simp only [chooseM,List.all_append,List.all_map,Bool.and_eq_true,List.all_eq_true,Function.comp_apply]
    exact ⟨fun x hx => (h x hx).1,fun x hx => (h x hx).2⟩
  | _::_, h => h

private theorem chooseSound {d m wf : ℕ} (hf : m.testBit wf=true) (pick : ℕ → ℕ) :
    ∀ (gs seen : List ℕ), chooseM d m gs (spanWords seen)=true → independentRows seen=true →
    (∀ x∈seen,x<2^d) → (∀ g∈gs,pick g∈slots d g) →
    ∃ l : List ℕ, l.length=gs.length+seen.length+1 ∧ independentRows l=true ∧ (∀ a∈l,a=wf ∨ a<2^d) ∧
      ∀ a∈l, a=wf ∨ a∈seen ∨ ∃ g∈gs, a=pick g
  | [], seen, ok, ind, _, _ => by
    refine ⟨wf::seen,by simp,?_,by simp_all,by simp⟩
    simp only [chooseM,List.all_eq_true,Bool.not_eq_true'] at ok
    simp only [independentRows,ind,Bool.and_true,Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro hw
    have := ok _ (List.contains_iff_mem.mp hw)
    simp_all
  | g::gs, seen, ok, ind, small, ps => by
    have row := List.all_eq_true.mp ok (pick g) (ps g (List.mem_cons_self ..))
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at row
    obtain ⟨⟨lt,fresh⟩,more⟩ := row
    have ind' : independentRows (pick g::seen)=true := by
      simp only [independentRows,fresh,ind]; rfl
    obtain ⟨l,len,il,sl,ml⟩ := chooseSound hf pick gs (pick g::seen) (stepM more) ind'
      (by intro x hx; rcases List.mem_cons.mp hx with rfl|hx; exact lt; exact small x hx)
      (fun a ha => ps a (List.mem_cons_of_mem _ ha))
    refine ⟨l,by simp only [len,List.length_cons]; omega,il,sl,?_⟩
    intro a ha
    rcases ml a ha with h|h|⟨g',hg,rfl⟩
    · exact Or.inl h
    · rcases List.mem_cons.mp h with rfl|h
      · exact Or.inr (Or.inr ⟨g,List.mem_cons_self ..,rfl⟩)
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨g',List.mem_cons_of_mem _ hg,rfl⟩)

private theorem altBound {k d : ℕ} (E : V k →ₗ[F] V d) (inj : Function.Injective E) :
    ∀ (H : List ℕ), altM d H=true → (∀ g∈H,∃ w∈slots d g,∀ u, form d w (E u)=0) → k+H.length≤d
  | [], _, _ => by simpa using codimension E inj [] rfl (by simp) (by simp)
  | f::rest, ok, each => by
    classical
    let pick (g : ℕ) := if h : ∃ w∈slots d g,∀ u, form d w (E u)=0 then h.choose else 0
    have ps {g} (hg : g∈f::rest) : pick g∈slots d g ∧ ∀ u, form d (pick g) (E u)=0 := by
      have h := each g hg; simp only [pick,dite_eq_left h]; exact h.choose_spec
    simp only [altM,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    have pf := ps (List.mem_cons_self ..)
    obtain ⟨l,len,il,sl,ml⟩ := chooseSound (d:=d) (maskBit _ 0 _ (Or.inr pf.1)) pick rest [] ok.2 rfl
      (by simp) (fun g hg => (ps (List.mem_cons_of_mem _ hg)).1)
    have bound := codimension E inj l il
      (fun a ha => by rcases sl a ha with rfl|h; exact ok.1 _ pf.1; exact h)
      (fun a ha u => by
        rcases ml a ha with rfl|h|⟨g,hg,rfl⟩
        · exact pf.2 u
        · simp at h
        · exact (ps (List.mem_cons_of_mem _ hg)).2 u)
    simp only [List.length_cons,List.length_nil] at len ⊢; omega

private def dualWords : ℕ → ℕ → ℕ → List ℕ
  | 5,1,0 => [4,1]
  | 5,2,1 => [8,16,4]
  | 5,4,2 => [4,16]
  | 5,16,4 => [8,16,4]
  | 5,32,5 => [8,16,4]
  | 7,3,0 => [68,17]
  | 7,3,1 => [64,16]
  | 7,5,0 => [4,1]
  | 7,5,2 => [16,64]
  | 7,17,0 => [116,49]
  | 7,17,4 => [32,16,64]
  | 7,33,0 => [52,81]
  | 7,33,5 => [64,16,32]
  | 7,6,1 => [8,2]
  | 7,6,2 => [120,34,68]
  | 7,18,1 => [88,98,116]
  | 7,18,4 => [120,34,68]
  | 7,34,1 => [114,104]
  | 7,34,5 => [120,34,68]
  | 7,20,2 => [88,98,116]
  | 7,20,4 => [8,2,4]
  | 7,36,2 => [104,114]
  | 7,36,5 => [8,2,4]
  | 7,48,4 => [104,114,52]
  | 7,48,5 => [88,98,116]
  | 10,7,0 => [68,17]
  | 10,7,1 => [64,16]
  | 10,7,2 => [960,272,544]
  | 10,19,0 => [420,801]
  | 10,19,1 => [784,928,704]
  | 10,19,4 => [960,272,544]
  | 10,35,0 => [884,497]
  | 10,35,1 => [912,416]
  | 10,35,5 => [960,272,544]
  | 10,21,0 => [116,49]
  | 10,21,2 => [704,784,928]
  | 10,21,4 => [32,16,64]
  | 10,37,0 => [52,81]
  | 10,37,2 => [832,912]
  | 10,37,5 => [64,16,32]
  | 10,49,0 => [516,129]
  | 10,49,4 => [416,832,912]
  | 10,49,5 => [704,784,928]
  | 10,22,1 => [88,98,116]
  | 10,22,2 => [210,840]
  | 10,22,4 => [120,34,68]
  | 10,38,1 => [114,104]
  | 10,38,2 => [600,994,884]
  | 10,38,5 => [120,34,68]
  | 10,50,1 => [1016,258,516]
  | 10,50,4 => [600,994,884]
  | 10,50,5 => [840,210,420]
  | 10,52,2 => [1016,258,516]
  | 10,52,4 => [104,114,52]
  | 10,52,5 => [88,98,116]
  | 12,23,0 => [420,105]
  | 12,23,1 => [352,464,392]
  | 12,23,2 => [840,3360]
  | 12,23,4 => [480,272,136]
  | 12,39,0 => [300,497]
  | 12,39,1 => [456,416]
  | 12,39,2 => [3976,3536]
  | 12,39,5 => [480,272,136]
  | 12,51,0 => [2580,2193]
  | 12,51,1 => [4064,1032,2064]
  | 12,51,4 => [3976,2400,3536]
  | 12,51,5 => [3360,840,1680]
  | 12,53,0 => [508,129]
  | 12,53,2 => [4064,2064,1032]
  | 12,53,4 => [416,208,456]
  | 12,53,5 => [392,352,464]
  | 12,54,1 => [508,129,258]
  | 12,54,2 => [2193,2580]
  | 12,54,4 => [497,442,300]
  | 12,54,5 => [105,210,420]
  | 15,55,0 => [2580,2193]
  | 15,55,1 => [4064,1032,2064]
  | 15,55,2 => [20640,17544]
  | 15,55,4 => [3976,2400,3536]
  | 15,55,5 => [3360,840,1680]
  | _,_,_ => []

private def fastSep (d : ℕ) (S : List ℕ) := S.all fun g =>
  let others := (targets S g).flatMap (slots d)
  let vs := (dualWords d (S.foldl (fun b i => b ||| (1 <<< i)) 0) g)
  (slots d g).all fun w => vs.any fun v => dot d w v && others.all (fun a => !dot d a v)

private theorem fastDimension {k d : ℕ} (E : V k →ₗ[F] V d) (inj : Function.Injective E)
    {S : List ℕ} (nd : S.Nodup) (sep : fastSep d S=true)
    (w : ℕ → ℕ) (good : ∀ g∈S, w g∈slots d g ∧ ∀ u,form d (w g) (E u)=0) :
    k+S.length≤d := by
  classical
  let A : V d →ₗ[F] V S.length := LinearMap.pi fun i => form d (w (S.get i))
  have onto : Function.Surjective A := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [←(Pi.basisFun F (Fin S.length)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    let g := S.get i
    have hg : g∈S := List.get_mem ..
    have hc := List.all_eq_true.mp (List.all_eq_true.mp sep g hg) (w g) (good g hg).1
    obtain ⟨v,_,hit,others⟩ := (by simpa only [List.any_eq_true,Bool.and_eq_true] using hc :
      ∃ v∈(dualWords d (S.foldl (fun b i => b ||| (1 <<< i)) 0) g),dot d (w g) v=true ∧ ((targets S g).flatMap (slots d)).all (fun a => !dot d a v)=true)
    refine ⟨vector d v,?_⟩
    ext j
    rw [Pi.basisFun_apply,Pi.single_apply]
    change form d (w (S.get j)) (vector d v)=_
    by_cases same : j=i
    · subst j; rw [pairing,show dot d (w (S.get i)) v=true from hit]; simp [scalar]
    · have diff : S.get j≠g := fun h => same ((List.nodup_iff_injective_get.mp nd) h)
      have hj : S.get j∈S := List.get_mem ..
      have mem : w (S.get j)∈(targets S g).flatMap (slots d) := by
        apply List.mem_flatMap.mpr; exact ⟨_,List.mem_filter.mpr ⟨hj,by simpa using diff⟩,(good _ hj).1⟩
      have off := List.all_eq_true.mp others _ mem
      simp only [Bool.not_eq_true'] at off
      rw [pairing,off]; simp [scalar,same]
  let inc := E.codRestrict (LinearMap.ker A) (fun u => LinearMap.mem_ker.mpr (funext fun i => (good _ (List.get_mem S i)).2 u))
  have hi : Function.Injective inc := fun _ _ h => inj (congrArg Subtype.val h)
  have dim := LinearMap.finrank_le_finrank_of_injective hi
  have rank := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto] at rank
  simp only [V,finrank_top,Module.finrank_fin_fun] at dim rank
  omega

def ordinary (k d tag : ℕ) := let S := chosenSet k d tag
  decide (d-k<S.length) && decide S.Nodup && fastSep d S

def alternate (k d tag : ℕ) := let G := (groups tag).take (d-k+1)
  let H := G.filter (· == 3) ++ G.filter (· != 3)
  decide (d-k<H.length) && altM d H

def tested (k d : ℕ) := (List.range 64).all fun t =>
  decide (cost t < k) || ordinary k d t || alternate k d t

private def ordinarySet (m d : ℕ) (S : List ℕ) :=
  decide (d-m<S.length) && decide S.Nodup && fastSep d S

private def fallback (m d tag : ℕ) := decide ((chosenSet m d tag).length≤d-m)

def compactTest (m d : ℕ) :=
  let allTags := (List.range 64).filter fun tag => decide (m≤cost tag)
  let ordinaryTags := allTags.filter (fun tag => !fallback m d tag)
  let extraTags := allTags.filter (fallback m d)
  ((ordinaryTags.map (chosenSet m d)).eraseDups.all (ordinarySet m d)) &&
    extraTags.all (alternate m d)

theorem expandTest {m d : ℕ} (yes : compactTest m d=true) : tested m d=true := by
  simp only [compactTest,Bool.and_eq_true,List.all_eq_true] at yes
  apply List.all_eq_true.mpr
  intro tag ht
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  by_cases pay : m≤cost tag
  · have member : tag ∈ (List.range 64).filter (fun t => decide (m≤cost t)) := List.mem_filter.mpr ⟨ht,decide_eq_true pay⟩
    by_cases alt : fallback m d tag=true
    · exact Or.inr (yes.2 tag (List.mem_filter.mpr ⟨member,alt⟩))
    · apply Or.inl ∘ Or.inr
      apply yes.1 (chosenSet m d tag)
      apply List.mem_eraseDups.mpr
      exact List.mem_map.mpr ⟨tag,List.mem_filter.mpr ⟨member,by simpa using alt⟩,rfl⟩
  · exact Or.inl (Or.inl (by omega))

theorem impossibleTag {k m d t : ℕ} (E : V k →ₗ[F] V d) (inj : Function.Injective E)
    (tb : t<64) (pay : k≤cost t) (minK : m≤k) (ok : tested m d=true)
    (pick : ℕ → ℕ) (ps : ∀ g∈groups t,pick g∈slots d g ∧ ∀ u,form d (pick g) (E u)=0) : False := by
  have check := List.all_eq_true.mp ok t (List.mem_range.mpr tb)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at check
  rcases check with (no|old)|extra
  · omega
  · simp only [ordinary,Bool.and_eq_true,decide_eq_true_eq] at old
    have bound := fastDimension E inj old.1.2 old.2 pick (by
      intro g hg
      exact ps g (List.mem_filter.mp (List.mem_of_mem_take hg)).1)
    omega
  · simp only [alternate,Bool.and_eq_true,decide_eq_true_eq] at extra
    have bound := altBound E inj _ extra.2 (fun g hg => ⟨pick g,ps g (by
      rcases List.mem_append.mp hg with h|h <;> exact List.mem_of_mem_take (List.mem_filter.mp h).1)⟩)
    omega
end

section
open _root_.B_5a31c8191183879f3595f8349350fb467c6f7c6f8ee6a4b03e62c45007392258
open _root_.B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open CubicWords CubicBank CubicTables CubicPair CubicMoment CubicSeparation Polynomial

private theorem lenFlat {L : List ℕ} (f : ℕ → List ℕ)
    (bound : ∀ g∈L,(f g).length≤limit g) : (L.flatMap f).length≤(L.map limit).sum := by
  induction L with
  | nil => simp
  | cons g L ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (bound g (List.mem_cons_self ..)) (ih fun a ha => bound a (List.mem_cons_of_mem _ ha))

private theorem exclude {k m d : ℕ} (E : V k →ₗ[F] V d) (inj : Function.Injective E)
    (rows : rowCheck d=true) (table : groupCheck d=true) (minK : m≤k) (dim : tested m d=true)
    (real : ∀ i : Fin k, ∃ e∈entries d, (∀ u, form d e.l (E u)=u i) ∧
      ∃ w∈constraints e,∀ u, form d w (E u)=0) : False := by
  classical
  let Active (g : ℕ) := ∃ w∈slots d g,∀ u,form d w (E u)=0
  let pick (g : ℕ) := if h : Active g then h.choose else 0
  have ps {g} (h : Active g) : pick g∈slots d g ∧ ∀ u,form d (pick g) (E u)=0 := by
    simpa only [pick,dite_eq_left h] using h.choose_spec
  let bv := BitVec.ofBoolListLE (List.ofFn fun g : Fin 6 => decide (Active g.val))
  let tag := bv.toNat
  have bound : tag<64 := by simpa [tag,bv] using bv.isLt
  have active {g : ℕ} : g∈groups tag ↔ g<6 ∧ Active g := by
    simp only [groups,List.mem_filter,List.mem_range]
    by_cases small : g<6
    · simp only [small,true_and]
      change bv.getLsbD g=true ↔ Active g
      dsimp only [bv]
      rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
      simp [small]
    · simp [small]
  let f := fun g => extra d g (pick g)
  let L := base d ++ (groups tag).flatMap f
  have gains {g} (mem : g∈groups tag) :
      (f g).length≤limit g ∧ ∀ e∈groupRows d g, e.l∈spanWords (pick g::base d++f g) := by
    have ag := active.mp mem
    have yes := List.all_eq_true.mp (List.all_eq_true.mp table g (List.mem_range.mpr ag.1)) (pick g) (ps ag.2).1
    simpa only [extra,f,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] using yes
  let out : V k →ₗ[F] V L.length := LinearMap.pi fun j => (form d (L.get j)).comp E
  have unique : Function.Injective out := by
    intro u v eq; funext i
    have measured {w} (hw : w∈L) : form d w (E u)=form d w (E v) := by
      obtain ⟨j,hj⟩ := List.get_of_mem hw
      subst w; exact congrFun eq j
    have basic {w} (hw : w∈base d) := measured (List.mem_append_left _ hw)
    obtain ⟨e,he,output,w,hw,van⟩ := real i
    rw [←output u,←output v]
    by_cases basicRow : known d e=true
    · exact agreeSpan (fun a ha => basic ha) (List.contains_iff_mem.mp basicRow)
    have yes := List.all_eq_true.mp rows e he
    have no : known d e=false := Bool.eq_false_iff.mpr basicRow
    simp only [no,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at yes
    have small : e.group<6 := yes.2.1.1
    have gr : e∈groupRows d e.group := List.contains_iff_mem.mp yes.2.1.2
    have inS : w∈slots d e.group := by
      apply List.mem_eraseDups.mpr; exact List.mem_flatMap.mpr ⟨e,gr,hw⟩
    have ag : Active e.group := ⟨w,inS,van⟩
    have gm := active.mpr ⟨small,ag⟩
    apply agreeSpan _ ((gains gm).2 e gr)
    intro a ha
    rcases List.mem_cons.mp ha with rfl|hs
    · rw [(ps ag).2 u,(ps ag).2 v]
    · rcases List.mem_append.mp hs with hb|hex
      · exact basic hb
      · exact measured (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,gm,hex⟩))
  have rank := LinearMap.finrank_le_finrank_of_injective unique
  simp only [V,Module.finrank_fin_fun] at rank
  have lens := lenFlat f (fun g hg => (gains hg).1)
  have pay : k≤cost tag := by
    change k≤(base d ++ (groups tag).flatMap f).length at rank
    rw [List.length_append] at rank
    change k≤3+_; exact rank.trans (Nat.add_le_add_left lens 3)
  exact impossibleTag E inj bound pay minK dim pick (fun g hg => ps (active.mp hg).2)

theorem excludeCubic {k m d : ℕ} (long : 4≤d) (a : valid (2*d-1)=true) (b : rowCheck d=true)
    (c : groupCheck d=true) (minK : m≤k) (evidence : tested m d=true) : ¬PackingReduction.Cubic k d := by
  intro h
  obtain ⟨e,p,⟨he,short,prod⟩,hp,rec⟩ := h
  let E := (toFn d).comp (PackingReduction.linearize e he)
  have toPoly (u) : ofFn d (E u)=e u := by
    ext j
    by_cases hj : j<d
    · rw [ofFn_coeff_eq_val_of_lt _ hj]; rfl
    · rw [ofFn_coeff_eq_zero_of_ge _ (by omega),short u _ (by omega)]
  have inj : Function.Injective E := by
    intro x y heq; funext i
    have eq : e x=e y := by rw [←toPoly x,←toPoly y,heq]
    simpa only [prod,Pi.one_apply,mul_one] using congrArg (fun z => p (z*e 1) i) eq
  apply exclude E inj b c minK evidence
  intro i
  let f := (LinearMap.proj i).comp (PackingReduction.linearize p hp)
  obtain ⟨g,nz,sg,ann⟩ := rec i
  obtain ⟨m,mp,mb,recurrence⟩ := moments long f nz sg ann
  obtain ⟨s,sb,seq⟩ := coverage (by omega) a mp mb _ recurrence
  let h := word (2*d-1) m s
  let t := describe d h
  have ht : t∈entries d := member mp mb sb
  have cert := List.all_eq_true.mp b t ht
  simp only [Bool.and_eq_true] at cert
  have bil (u v) := expansion (h:=t.h) f seq cert.1 (E u) (E v)
  simp only [toPoly] at bil
  obtain ⟨output,alt⟩ := restrictForms E i (fun u v => (prod u v i).symm.trans (bil u v))
  refine ⟨t,ht,output,?_⟩
  rcases alt with a|b|ab
  · exact ⟨t.a,by simp [constraints],a⟩
  · exact ⟨t.b,by simp [constraints],b⟩
  · exact ⟨t.a ^^^ t.b,by simp [constraints],ab⟩
end

section
open Module LinearMap Polynomial
open _root_.B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open PackingReduction PackingShorten Apolar

theorem inputWidth {k d : ℕ} (h : Pack k d) : k≤d := by
  obtain ⟨e,p,⟨he,short,prod⟩,_⟩ := h
  let E := (linearize e he).codRestrict (degreeLT F d) (fun u =>
    mem_degreeLT.mpr ((degree_lt_iff_coeff_zero _ _).mpr (short u)))
  have inj : Function.Injective E := by
    intro x y eq; funext j
    have ee : e x = e y := congrArg Subtype.val eq
    simpa only [prod,Pi.one_apply,mul_one] using congrArg (fun z => p (z*e 1) j) ee
  let : Module.Finite F (degreeLT F d) := Module.Finite.of_surjective (degreeLTEquiv F d).symm.toLinearMap (degreeLTEquiv F d).symm.surjective
  have size := finrank_le_finrank_of_injective inj
  have ambient := (degreeLTEquiv F d).finrank_eq
  rw [Module.finrank_fin_fun] at size ambient
  exact size.trans ambient.le

theorem shortenCubic {k d : ℕ} (h : Cubic (k+1) (d+2)) : Cubic k (d+1) := by
  obtain ⟨e,p,⟨he,short,prod⟩,hp,rec⟩ := h
  let E := linearize e he
  let L := (lcoeff F (d+1)).comp E
  let S := ker L
  have hdim := L.finrank_range_add_finrank_ker
  have hrow := Submodule.finrank_le (range L)
  rw [Module.finrank_self] at hrow
  rw [Module.finrank_fin_fun] at hdim
  have cap : k ≤ finrank F S := by change k ≤ finrank F (ker L); omega
  let enc := (E.comp S.subtype).codRestrict (D d) (by
    intro u
    apply mem_degreeLT.mpr
    apply (degree_lt_iff_coeff_zero _ _).mpr
    intro j hj
    by_cases hj' : d+2≤j
    · exact short u.val j hj'
    · have eq : j=d+1 := by omega
      subst j
      exact u.property)
  have ei : Function.Injective enc := by
    intro x y eq
    apply Subtype.ext; funext j
    have ee : e x.val = e y.val := congrArg Subtype.val eq
    simpa only [prod,Pi.one_apply,mul_one] using congrArg (fun z => p (z*e 1) j) ee
  let c : Code S (k+1) d := ⟨enc,ei,S.subtype,S.subtype_injective,
    fun j => (LinearMap.proj j).comp (linearize p hp),fun j u v => prod u.val v.val j⟩
  obtain ⟨enc2,read2,pick,works,add,read⟩ := normalize c cap
  refine ⟨enc2,read2,works,add,?_⟩
  intro i
  obtain ⟨g,nz,bound,kill⟩ := rec (pick i)
  refine ⟨g,nz,bound,fun a ha => ?_⟩
  rw [read]
  exact kill a (fun j hj => ha j (by omega))
end

section
open _root_.B_5a31c8191183879f3595f8349350fb467c6f7c6f8ee6a4b03e62c45007392258
open _root_.B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914.PackingReduction
open CubicBank CubicTables
def widthTest (m d : ℕ) := valid (2*d-1) && rowCheck d && groupCheck d && tested m d
set_option maxRecDepth 8192
private theorem certify {m d : ℕ} (a : valid (2*d-1)=true) (b : rowCheck d=true)
    (c : groupCheck d=true) (e : tested m d=true) : widthTest m d=true := by simp [widthTest,a,b,c,e]
private theorem fromEarlier {m k d : ℕ} (h : CubicFinish.test k d=true) (e : tested m d=true) :
    widthTest m d=true := by
  simp only [CubicFinish.test,Bool.and_eq_true] at h
  exact certify h.1.1.1 h.1.1.2 h.1.2 e
private theorem cert5 : widthTest 5 5=true := by
  apply certify
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact expandTest (by decide +kernel)
private theorem cert7 : widthTest 6 7=true := fromEarlier CubicTests.check7 (expandTest (by decide +kernel))
private theorem cert10 : widthTest 8 10=true := fromEarlier CubicTests.check10 (expandTest (by decide +kernel))
private theorem cert12 : widthTest 9 12=true := fromEarlier CubicTests.check12 (expandTest (by decide +kernel))
private theorem cert15 : widthTest 11 15=true := fromEarlier CubicTests.check15 (expandTest (by decide +kernel))
private theorem cert17 : widthTest 12 17=true := fromEarlier CubicTests.check17 (expandTest (by decide +kernel))
private theorem cert19 : widthTest 13 19=true := fromEarlier CubicTests.check19 (expandTest (by decide +kernel))

private theorem useWidth {m k d : ℕ} (long : 4≤d) (minK : m≤k) (certified : widthTest m d=true) :
    ¬Cubic k d := by
  simp only [widthTest,Bool.and_eq_true] at certified
  exact excludeCubic long certified.1.1.1 certified.1.1.2 certified.1.2 minK certified.2

-- In the missing widths the first forbidden pair lies one step above an already excluded pair.
theorem budgetSmall {k d : ℕ} (lo : 5≤d) (hi : d≤19) (cap : k≤14) (width : k≤d)
    (h : Cubic k d) :
    5*k≤3*d+8 := by
  induction d using Nat.strong_induction_on generalizing k with
  | ind d ih =>
    by_contra! excess
    by_cases base : d=5 ∨ d=7 ∨ d=10 ∨ d=12 ∨ d=15 ∨ d=17 ∨ d=19
    · rcases base with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact useWidth (by decide) (by omega) cert5 h
      · exact useWidth (by decide) (by omega) cert7 h
      · exact useWidth (by decide) (by omega) cert10 h
      · exact useWidth (by decide) (by omega) cert12 h
      · exact useWidth (by decide) (by omega) cert15 h
      · exact useWidth (by decide) (by omega) cert17 h
      · exact useWidth (by decide) (by omega) cert19 h
    · have step : d=6 ∨ d=8 ∨ d=9 ∨ d=11 ∨ d=13 ∨ d=14 ∨ d=16 ∨ d=18 := by omega
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
      rcases step with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals
        have prev := shortenCubic h
        have := ih _ (by omega) (by omega) (by omega) (by omega : j≤14) (by omega) prev
        omega

theorem noThirteen19 : ¬Cubic 13 19 := useWidth (by decide) (by decide) cert19
end

section
open Module LinearMap Polynomial
open _root_.B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open PackingReduction Apolar
open _root_.B_5a31c8191183879f3595f8349350fb467c6f7c6f8ee6a4b03e62c45007392258
open ExactPacking

theorem asPolynomials {k d : ℕ} (h : Pack k d) : PolyRMFE k d := by
  obtain ⟨e,p,⟨he,short,prod⟩,hp⟩ := h
  exact ⟨linearize e he, linearize p hp,fun u => (degree_lt_iff_coeff_zero _ d).mpr (short u),
    fun u v => funext (prod u v)⟩


private theorem cubicBudget {k d : ℕ} (width : k≤d) (lo : 4≤d) (h : Cubic k d) :
    5*k≤3*d+8 := by
  have cap := PackingAnswer.result.2.1 k d (by omega) h
  by_contra! excess
  have small : 5≤d ∧ d≤20 := by omega
  by_cases maxD : d=20
  · have maxK : k=14 := by omega
    subst k; subst d
    exact noThirteen19 (shortenCubic h)
  · have := budgetSmall small.1 (by omega) cap width h
    omega

theorem generalBudget (d : ℕ) : ∀ k, Pack k d → 5*k≤3*d+8 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k h
    have width := inputWidth h
    by_contra! excess
    by_cases prior : d≤23 ∧ 16≤k
    · have cap := ExactPacking.result.2 k d prior.1 (modelEquiv.mpr (asPolynomials h))
      omega
    have lo : 5≤d := by omega
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
    obtain cube | ⟨r,s,large,bound,_,loss,_,res⟩ :=
      PackingAnswer.result.1 k n (by omega) (by omega) h
    · have := cubicBudget width (by omega) cube
      omega
    · have smaller := ih (n-r+1) (by omega) s res
      have price : 5*k≤5*s+3*r := by omega
      omega
end

section
open Polynomial
open _root_.B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914.PackingReduction
open _root_.B_5a31c8191183879f3595f8349350fb467c6f7c6f8ee6a4b03e62c45007392258.ExactPacking

private theorem toPack {k d : ℕ} (h : LinearPacking k d) : Pack k d := by
  obtain ⟨e,p,deg,prod⟩ := modelEquiv.mp h
  exact ⟨e,p,⟨e.map_add,fun u => (degree_lt_iff_coeff_zero _ _).mp (deg u),
    fun u v i => congrFun (prod u v) i⟩,p.map_add⟩

/-- Unconditional lower bounds on coefficient width across the Frontier ladder. -/
theorem rate : (∀ k d, LinearPacking k d → 5*k≤3*d+8) ∧
    (∀ d, LinearPacking 32 d → 51≤d) ∧ (∀ d, LinearPacking 64 d → 104≤d) := by
  have bound (k d) (h : LinearPacking k d) := generalBudget d k (toPack h)
  refine ⟨bound,fun d h => ?_,fun d h => ?_⟩
  · have := bound 32 d h; omega
  · have := bound 64 d h; omega
end
end WidthLadder

end B_ec0f60edec414399a69382d5350dbfee78613360c1e659c9354c1da8becc1da1

-- Source: Archived #102 proof (written-note credit only)
namespace MixedPlace
open Module LinearMap
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
abbrev F := ZMod 2

/-- For a reader supported at one simple place, the compressed input costs at most half the residue degree, rounded up. -/
theorem place_rank {K U : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (e : U →ₗ[F] K) (bit : U →ₗ[F] F) (reader : K →ₗ[F] F) (nz : reader ≠ 0)
    (observe : ∀ x y, reader (e x * e y) = bit x * bit y) :
    2 * finrank F (range e) ≤ finrank F K + 1 := by
  classical
  let B : LinearMap.BilinForm F K := (LinearMap.mul F K).compr₂ reader
  have inj : Function.Injective B := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm _ bot_le
    intro a ha
    change a = 0
    by_contra ne
    apply nz
    ext x
    have h : B a = 0 := ha
    have z := congrArg (fun f : K →ₗ[F] F => f (a⁻¹ * x)) h
    change reader (a * (a⁻¹ * x)) = 0 at z
    simpa [←mul_assoc, ne] using z
  have symm (a b : K) : B a b = B b a := by
    change reader (a*b) = reader (b*a)
    rw [mul_comm]
  have bound := ReaderCompression.restrict_rank B symm e bit observe
  have same : finrank F (range (LinearMap.comp B e)) = finrank F (range e) := by
    rw [LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective B inj (range e)).finrank_eq.symm
  simpa [same, finrank_range_of_inj inj] using bound

end MixedPlace

namespace MixedPlaceAssembly
open Module LinearMap
abbrev F := ZMod 2

def cap (j : Fin 11) : ℕ := if j.val < 5 then 2 else 3

/-- Local images need only separate the trimmed space; they need not be independent. -/
theorem capacity {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (trim : U →ₗ[F] (Fin 11 → F)) {K : Fin 11 → Type}
    [∀ j, AddCommGroup (K j)] [∀ j, Module F (K j)] [∀ j, FiniteDimensional F (K j)]
    (place : ∀ j, ker trim →ₗ[F] K j)
    (small : ∀ j, finrank F (range (place j)) ≤ cap j)
    (separate : ∀ x, (∀ j, place j x = 0) → x = 0) : finrank F U ≤ 39 := by
  classical
  let code := LinearMap.pi fun j => (place j).rangeRestrict
  have inj : Function.Injective code := by
    intro x y h
    apply sub_eq_zero.mp
    apply separate
    intro j
    have z := congrArg Subtype.val (congrFun h j)
    change place j x = place j y at z
    rw [map_sub, z, sub_self]
  have size := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype] at size
  have total : ∑ j : Fin 11, cap j = 28 := by decide
  have kernelSmall : finrank F (ker trim) ≤ 28 :=
    size.trans ((Finset.sum_le_sum fun j _ => small j).trans total.le)
  have trimSmall := Submodule.finrank_le (range trim)
  rw [finrank_fin_fun] at trimSmall
  have dim := trim.finrank_range_add_finrank_ker
  omega
end MixedPlaceAssembly

namespace MixedPlaceAssembly
open Module LinearMap

/-- Assigning any number of readers to one place charges its image only once. -/
theorem capacity_of_readers {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {m : ℕ} (trim : U →ₗ[F] (Fin 11 → F)) (bits : ker trim →ₗ[F] (Fin m → F))
    (bits_inj : Function.Injective bits) {K : Fin 11 → Type}
    [∀ j, Field (K j)] [∀ j, Algebra F (K j)] [∀ j, FiniteDimensional F (K j)]
    (atP : ∀ j, ker trim →ₗ[F] K j) (degree : ∀ j, finrank F (K j) ≤ 2 * cap j)
    (cover : ∀ i, (∀ x, bits x i = 0) ∨ ∃ j, ∃ f : K j →ₗ[F] F, f ≠ 0 ∧
      ∀ x y, f (atP j x * atP j y) = bits x i * bits y i) : finrank F U ≤ 39 := by
  classical
  let active (j : Fin 11) := ∃ i : Fin m, ∃ f : K j →ₗ[F] F, f ≠ 0 ∧
    ∀ x y, f (atP j x * atP j y) = bits x i * bits y i
  let obs (j : Fin 11) : ker trim →ₗ[F] K j := if active j then atP j else 0
  apply capacity trim obs
  · intro j
    by_cases h : active j
    · rw [show obs j = atP j by simp [obs,h]]
      obtain ⟨i,f,ne,eq⟩ := h
      have bound := MixedPlace.place_rank (atP j) ((LinearMap.proj i).comp bits) f ne eq
      change 2 * finrank F (range (atP j)) ≤ finrank F (K j) + 1 at bound
      have d := degree j
      omega
    · rw [show obs j = 0 by exact if_neg h, LinearMap.range_zero, finrank_bot]
      exact Nat.zero_le _
  · intro x hx
    apply bits_inj
    rw [map_zero]
    funext i
    change bits x i = 0
    rcases cover i with z|⟨j,f,ne,eq⟩
    · exact z x
    · have h : active j := ⟨i,f,ne,eq⟩
      have at0 : atP j x = 0 := by simpa [obs,h] using hx j
      have v := eq x x
      rw [at0,zero_mul,map_zero] at v
      exact (mul_eq_zero.mp v.symm).elim id id
end MixedPlaceAssembly

namespace MixedReader
open Polynomial
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914.Apolar

/-- PR 23's annihilator only kills multiples with a bounded quotient. A bound on the product suffices. -/
theorem killMultiple (f : Func) (g z : P) (m : ℕ) (ng : g ≠ 0)
    (kill : ∀ q ∈ D m, f (g*q)=0) (dvd : g ∣ z) (bound : z.natDegree ≤ m) : f z=0 := by
  obtain ⟨q,rfl⟩ := dvd
  by_cases hq : q=0
  · simp [hq]
  apply kill
  apply mem_degreeLT.mpr
  rw [degree_eq_natDegree hq]
  rw [natDegree_mul ng hq] at bound
  exact WithBot.coe_lt_coe.mpr (show q.natDegree < m+1 by omega)

/-- A reader with annihilator dividing L² times a single place only sees a residue on trimmed inputs. -/
theorem residual (f : Func) (g L p u v : P) (n r : ℕ) (ng : g ≠ 0)
    (kill : ∀ q ∈ D (2*n-r), f (g*q)=0) (cover : g ∣ L^2*p)
    (inputBound : ((L*u)*(L*v)).natDegree ≤ 2*n-r)
    (repBound : (L^2*((u*v)%ₘp)).natDegree ≤ 2*n-r) :
    f ((L*u)*(L*v))=f (L^2*((u*v)%ₘp)) := by
  let a := (u*v)%ₘp
  have dv : g ∣ L^2*a - (L*u)*(L*v) := by
    obtain ⟨w,hw⟩ := dvd_modByMonic_sub (u*v) p
    apply dvd_trans cover
    use w
    calc
      L^2*a - (L*u)*(L*v) = L^2*(a-u*v) := by ring
      _ = (L^2*p)*w := by change L^2*((u*v)%ₘp-u*v) = _; rw [hw]; ring
  have hb : (L^2*a - (L*u)*(L*v)).natDegree ≤ 2*n-r :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le repBound inputBound)
  have z := killMultiple f g _ _ ng kill dv hb
  rw [map_sub, sub_eq_zero] at z
  exact z.symm

end MixedReader

namespace MixedPlace
noncomputable section
open Polynomial Module LinearMap
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914.Apolar (P D Func)

def atPlace (p : P) {U : Type} [AddCommGroup U] [Module F U] (u : U →ₗ[F] P) :
    U →ₗ[F] AdjoinRoot p := (AdjoinRoot.mkₐ p).toLinearMap.comp u

def localRead {p : P} (mon : p.Monic) (L : P) (f : Func) : AdjoinRoot p →ₗ[F] F :=
  f.comp (((LinearMap.mul F P) (L^2)).comp (AdjoinRoot.modByMonicHom mon))

theorem localObserve {p : P} (mon : p.Monic) {U : Type} [AddCommGroup U] [Module F U]
    (u : U →ₗ[F] P) (L g : P) (f : Func) (n r : ℕ) (ng : g ≠ 0)
    (kill : ∀ a ∈ D (2*n-r), f (g*a)=0) (cover : g ∣ L^2*p)
    (inputBound : ∀ x y, ((L*u x)*(L*u y)).natDegree ≤ 2*n-r)
    (repBound : ∀ x y, (L^2*((u x*u y)%ₘp)).natDegree ≤ 2*n-r)
    (x y : U) :
    localRead mon L f (atPlace p u x * atPlace p u y) = f ((L*u x)*(L*u y)) := by
  change f (L^2 * AdjoinRoot.modByMonicHom mon
    (AdjoinRoot.mk p (u x) * AdjoinRoot.mk p (u y))) = _
  rw [←map_mul, AdjoinRoot.modByMonicHom_mk]
  exact (MixedReader.residual f g L p _ _ n r ng kill cover (inputBound x y) (repBound x y)).symm

theorem localDim {p : P} [Fact (Irreducible p)] (mon : p.Monic)
    {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (u : U →ₗ[F] P) (L : P) (f : Func) (bit : U →ₗ[F] F)
    (active : localRead mon L f ≠ 0)
    (read : ∀ x y, localRead mon L f (atPlace p u x * atPlace p u y) = bit x * bit y) :
    2 * finrank F (range (atPlace p u)) ≤ p.natDegree+1 := by
  letI : Module.Finite F (AdjoinRoot p) := mon.finite_adjoinRoot
  have h := place_rank (atPlace p u) bit (localRead mon L f) active read
  rwa [(AdjoinRoot.powerBasis' mon).finrank] at h

end
end MixedPlace

namespace MixedPoly
open Polynomial
open B_0cfb0ec2541b1d08cf4d9a01dca19b89f7eb7e55afd4e9173cacdcb47d19bd50.PackingBits
open B_0cfb0ec2541b1d08cf4d9a01dca19b89f7eb7e55afd4e9173cacdcb47d19bd50.LinkedBits

def bits (n : Nat) (p : Poly) := BitVec.ofBoolListLE (List.ofFn fun j : Fin n => decide (p.coeff j.val = 1))

theorem represent {p : Poly} {n : Nat} (short : p.degree < (n : WithBot Nat)) (hn : n ≤ 15) :
    ∃ i < 2^n, atom i = p := by
  let b := bits n p
  have hb : b.toNat < 2^n := by simpa [b,bits] using b.isLt
  have hw : (word b.toNat).toNat = b.toNat := by
    exact Nat.mod_eq_of_lt (hb.trans_le (Nat.pow_le_pow_right (by decide) hn))
  refine ⟨b.toNat,hb,?_⟩
  ext k
  rw [atom,synth_full,← BitVec.testBit_toNat,hw,BitVec.testBit_toNat]
  by_cases h : k < n
  · have bin : ∀ x : F, x=0 ∨ x=1 := by decide
    change scalar ((BitVec.ofBoolListLE _).getLsbD k) = _
    rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
    rcases bin (p.coeff k) with z|z <;> simp [h,z,scalar]
  · have hz := (degree_lt_iff_coeff_zero _ n).mp short k (by omega)
    have out : b.getLsbD k = false := by
      rw [← BitVec.testBit_toNat]
      exact Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [out,hz]; rfl
end MixedPoly

namespace PlaceTables
open B_0cfb0ec2541b1d08cf4d9a01dca19b89f7eb7e55afd4e9173cacdcb47d19bd50.LinkedBits
open B_0cfb0ec2541b1d08cf4d9a01dca19b89f7eb7e55afd4e9173cacdcb47d19bd50.PackingBits
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
def labels : Array Nat := #[1,11,13,19,25,31,37,41,47,55,59,61]
def low : Nat := 360
def a : Array Nat := #[1,1,2,3,4,5,6,7,8,9,10,1,12,1,14,15,8,15,18,1,20,7,2,3,24,1,2,27,28,3,30,1,8,3,30,7,36,1,2,5,40,1,14,3,4,45,6,1,24,7,2,15,4,3,54,1,56,5,6,1,60,1,2,9]
def b : Array Nat := #[1,1,1,1,1,1,1,1,1,1,1,11,1,13,1,1,2,3,1,19,1,7,11,13,1,25,13,1,1,11,1,31,4,31,3,13,1,37,19,11,1,41,7,25,11,1,13,47,2,11,25,5,13,19,1,55,1,13,11,59,1,61,31,7]
def s : Array Nat := #[360,360,180,216,90,72,108,120,45,40,36,360,54,360,60,56,45,56,20,360,18,120,180,216,27,360,180,24,30,216,28,360,45,216,28,120,10,360,180,72,9,360,60,216,90,8,108,360,27,120,180,56,90,216,12,360,15,72,108,360,14,360,180,40]
def t : Array Nat := #[360,360,360,360,360,360,360,360,360,360,360,360,360,360,360,360,180,216,360,360,360,120,360,360,360,360,360,360,360,360,360,360,90,360,216,360,360,360,360,360,360,360,120,360,360,360,360,360,180,360,360,72,360,360,360,360,360,360,360,360,360,360,360,120]
def j : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,1,0,2,0,0,0,0,0,3,0,0,1,2,0,4,2,0,0,1,0,5,0,5,0,2,0,6,3,1,0,7,0,4,1,0,2,8,0,1,4,0,2,3,0,9,0,2,1,10,0,11,5,0]
def z : Array Nat := #[1,1,3,1,1,3,1,1,1,2,1,2,1,1,3,2,1,1,1,1,1,2,1,3,1,1,3,1,1,2,1,1,1,2,1,1,1,1,1,1,1,2,1,1,3,2,1,3,1,1,3,1,1,1,1,1,3,2,1,2,1,1,1,1,1,3]
def v : Array Nat := #[5,6,7,2,3,4,6,4,3,7,2,5,9,14,13,11,7,6,12,8,6,15,4,14,15,10,8,6,5,9,18,28,9,23,14,12,20,24,10,8,12,29,23,26,28,19,13,16,27,18,22,14,9,10,29,22,19,27,11,17,30,20,15,12,10,26]
def checkCover (i : Nat) : Bool :=
  j[i]! < 12 && times a[i]! b[i]! == (word i).setWidth 29 &&
  times a[i]! s[i]! == (word low).setWidth 29 && times b[i]! t[i]! == times low labels[j[i]!]!

theorem checkedCover : (List.range 63).all (fun i => checkCover (i+1)) = true := by decide

def checkBezout (i : Nat) : Bool :=
  (times z[i]! labels[i/6+1]! ^^^ times v[i]! (i%6+2)) == 1

theorem checkedBezout : (List.range 66).all checkBezout = true := by decide

theorem coprimeSmall (i : Fin 66) : IsCoprime (atom labels[i.val/6+1]!) (atom (i.val%6+2)) := by
  apply coprimeOfBits z[i.val]! v[i.val]!
  exact beq_iff_eq.mp (List.all_eq_true.mp checkedBezout i.val (List.mem_range.mpr i.isLt))

theorem coverWord {i : Nat} (lo : 0 < i) (hi : i < 64) :
    j[i]! < 12 ∧ atom i ∣ atom low ^ 2 * atom labels[j[i]!]! := by
  have h := List.all_eq_true.mp checkedCover (i-1) (List.mem_range.mpr (by omega))
  rw [show i-1+1=i by omega] at h
  simp only [checkCover, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨idx,hh⟩,hs⟩,ht⟩ := h
  have hm := congrArg (synth 29) hh
  have hn := congrArg (synth 29) hs
  have hp := congrArg (synth 29) ht
  rw [times_spec,expand15] at hm hn
  rw [times_spec,times_spec] at hp
  refine ⟨idx, atom s[i]! * atom t[i]!, ?_⟩
  change atom low ^ 2 * atom labels[j[i]!]! = atom i * _
  change atom a[i]! * atom b[i]! = atom i at hm
  change atom a[i]! * atom s[i]! = atom low at hn
  calc
    _ = atom low * (atom low * atom labels[j[i]!]!) := by ring
    _ = (atom a[i]!*atom s[i]!) * (atom b[i]!*atom t[i]!) := by rw [hn,hp]
    _ = atom i * _ := by rw [←hm]; ring
end
end PlaceTables

namespace CertifiedPlaces
open Polynomial PlaceTables
open B_0cfb0ec2541b1d08cf4d9a01dca19b89f7eb7e55afd4e9173cacdcb47d19bd50.LinkedBits
open B_0cfb0ec2541b1d08cf4d9a01dca19b89f7eb7e55afd4e9173cacdcb47d19bd50.PackingBits
noncomputable section
def P (k : Fin 11) := atom labels[k.val+1]!
def deg (k : Fin 11) : Nat := if k.val < 2 then 3 else if k.val < 5 then 4 else 5

theorem oneAtom : atom 1 = 1 := by
  have h := expand15 (word 1)
  exact h.symm.trans one29

theorem zeroAtom : atom 0 = 0 := by
  ext k
  simp [atom,synth_full,word,scalar]

theorem covers {g : Poly} (ng : g ≠ 0) (h : g.degree < (6 : WithBot Nat)) :
    g ∣ atom low ^ 2 ∨ ∃ k : Fin 11, g ∣ atom low ^ 2 * P k := by
  obtain ⟨i,hi,e⟩ := MixedPoly.represent h (by decide)
  subst g
  have pos : 0 < i := by by_contra! z; exact ng (by simpa [Nat.eq_zero_of_le_zero z] using zeroAtom)
  obtain ⟨idx,div⟩ := coverWord pos hi
  by_cases zero : j[i]! = 0
  · left; rw [zero,show labels[0]! = 1 by decide,oneAtom,mul_one] at div; exact div
  · right; let k : Fin 11 := ⟨j[i]!-1,by omega⟩
    refine ⟨k,?_⟩; unfold P; rw [show k.val+1=j[i]! by dsimp [k]; omega]; exact div

theorem degrees (k : Fin 11) : (P k).Monic ∧ (P k).natDegree = deg k := by
  have tab : ∀ k : Fin 11, (word labels[k.val+1]!).toNat < 2^(deg k + 1) ∧
    (word labels[k.val+1]!).getLsbD (deg k) = true := by decide
  exact leading _ _ (tab k).1 (tab k).2

theorem irreducible (k : Fin 11) : Irreducible (P k) := by
  obtain ⟨mon,nd⟩ := degrees k
  have bounds : 3 ≤ deg k ∧ deg k ≤ 5 := by unfold deg; split <;> simp_all <;> split <;> decide
  have ne : P k ≠ 1 := by intro eq; rw [eq,natDegree_one] at nd; omega
  apply (mon.irreducible_iff_lt_natDegree_lt ne).mpr
  intro q mq sz dvd
  rw [Finset.mem_Ioc,nd] at sz
  have short : q.degree < (3 : WithBot Nat) :=
    (natDegree_lt_iff_degree_lt (n := 3) mq.ne_zero).mp (show q.natDegree < (3 : Nat) by omega)
  obtain ⟨i,hi,eq⟩ := MixedPoly.represent short (by decide)
  have lo : 2 ≤ i := by
    by_contra! low
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact mq.ne_zero (eq.symm.trans zeroAtom)
    · rw [←eq,oneAtom,natDegree_one] at sz; omega
  let t : Fin 66 := ⟨6*k.val+(i-2),by have := k.isLt; change i < 8 at hi; omega⟩
  have co := coprimeSmall t
  rw [show t.val/6 = k.val by dsimp [t]; change i < 8 at hi; omega,
    show t.val%6+2 = i by dsimp [t]; change i < 8 at hi; omega,eq] at co
  have un := co.symm.isUnit_of_dvd dvd
  have nq := natDegree_eq_zero_of_isUnit un
  omega
end
end CertifiedPlaces

namespace MixedDichotomy
noncomputable section
open Polynomial
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914.Apolar
open B_0cfb0ec2541b1d08cf4d9a01dca19b89f7eb7e55afd4e9173cacdcb47d19bd50.LinkedBits (atom leading)
open MixedPlace (localObserve localRead atPlace)

abbrev L := atom PlaceTables.low

theorem lowDegree : L.Monic ∧ L.natDegree = 8 := leading _ _ (by decide) (by decide)

theorem dichotomy {U : Type} [AddCommGroup U] [Module F U]
    (u : U →ₗ[F] P) (bit : U → F) (f : Func) (g : P) (n r : Nat)
    (wide : 39 ≤ n) (rank : r ≤ 5) (ng : g ≠ 0) (small : g.degree < (6 : WithBot Nat))
    (kill : ∀ a ∈ D (2*n-r), f (g*a)=0) (trim : ∀ x, (L*u x).natDegree ≤ n-3)
    (read : ∀ x y, f ((L*u x)*(L*u y)) = bit x * bit y) :
    (∀ x, bit x = 0) ∨ ∃ j : Fin 11, ∃ h : AdjoinRoot (CertifiedPlaces.P j) →ₗ[F] F,
      h ≠ 0 ∧ ∀ x y, h (atPlace (CertifiedPlaces.P j) u x * atPlace (CertifiedPlaces.P j) u y) = bit x * bit y := by
  have prod (x y : U) : ((L*u x)*(L*u y)).natDegree ≤ 2*n-r :=
    (natDegree_mul_le).trans (by have := trim x; have := trim y; omega)
  rcases CertifiedPlaces.covers ng small with low|⟨j,co⟩
  · left; intro x
    have dv : L^2 ∣ (L*u x)*(L*u x) := ⟨u x*u x,by ring⟩
    have z := MixedReader.killMultiple f g _ _ ng kill (dvd_trans low dv) (prod x x)
    rw [read] at z; exact (mul_eq_zero.mp z).elim id id
  · let p := CertifiedPlaces.P j
    have mon : p.Monic := (CertifiedPlaces.degrees j).1
    have deg : p.natDegree ≤ 5 := (CertifiedPlaces.degrees j).2.le.trans (by unfold CertifiedPlaces.deg; split <;> simp_all <;> split <;> decide)
    have pn : p ≠ 1 := (CertifiedPlaces.irreducible j).ne_one
    have rep (x y : U) : (L^2*((u x*u y)%ₘp)).natDegree ≤ 2*n-r := by
      have z := natDegree_modByMonic_lt (u x*u y) mon pn
      have l : (L^2).natDegree = 16 := by rw [natDegree_pow,lowDegree.2]
      apply natDegree_mul_le.trans; omega
    have eq (x y : U) := (localObserve mon u L g f n r ng kill co prod rep x y).trans (read x y)
    by_cases h : localRead mon L f = 0
    · left; intro x; have z := eq x x; rw [h] at z
      exact (mul_eq_zero.mp z.symm).elim id id
    · exact Or.inr ⟨j,localRead mon L f,h,eq⟩
end
end MixedDichotomy

namespace MixedTrim
noncomputable section
open Polynomial LinearMap
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open Apolar PackingReduction
variable {U : Type} [AddCommGroup U] [Module F U]

def trim (E : U →ₗ[F] P) (L : P) (n : Nat) : U →ₗ[F] (Fin 11 → F) :=
  LinearMap.pi fun j => if j.val < 8 then
    (lcoeff F j.val).comp ((linearize (fun a : P => a %ₘ L) add_modByMonic).comp E)
    else (lcoeff F (n-(j.val-8))).comp E

def quotient (E : U →ₗ[F] P) (L : P) (n : Nat) : ker (trim E L n) →ₗ[F] P :=
  (linearize (fun a : P => a /ₘ L) add_divByMonic).comp (E.comp (ker (trim E L n)).subtype)

theorem factor {E : U →ₗ[F] P} {L : P} {n : Nat} (mon : L.Monic) (deg : L.degree=8)
    (x : ker (trim E L n)) : L * quotient E L n x = E x := by
  have tr := LinearMap.mem_ker.mp x.property
  have rem : E x %ₘ L = 0 := by
    ext k; rw [coeff_zero]
    by_cases h : k < 8
    · have atK := congrFun tr (⟨k,by omega⟩ : Fin 11)
      simpa [trim,h,linearize] using atK
    · have bound := degree_modByMonic_lt (E x) mon
      rw [deg] at bound
      exact (degree_lt_iff_coeff_zero _ 8).mp bound k (by omega)
  have e := modByMonic_add_div (E x) L
  rw [rem,zero_add] at e
  exact e

theorem shortened {E : U →ₗ[F] P} {L : P} {n : Nat} (enc : ∀ y, (E y).natDegree ≤ n)
    (x : ker (trim E L n)) : (E x).natDegree ≤ n-3 := by
  by_contra! big
  have le := enc x
  have nz : E x ≠ 0 := by intro z; rw [z,natDegree_zero] at big; omega
  let k := (E x).natDegree
  let j : Fin 11 := ⟨8+(n-k),by dsimp [k]; omega⟩
  have atJ := congrFun (LinearMap.mem_ker.mp x.property) j
  have high : ¬j.val < 8 := by dsimp [j]; omega
  have id : n-(j.val-8)=k := by dsimp [j,k]; omega
  have z : (E x).coeff k=0 := by simpa [trim,high,id] using atJ
  rw [show k=(E x).natDegree by rfl,coeff_natDegree] at z
  exact (leadingCoeff_ne_zero.mpr nz) z
end
end MixedTrim

namespace RankFive
noncomputable section
open Module LinearMap Polynomial
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open Apolar PackingShorten
open MixedDichotomy (L)

theorem capacity {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {m n : Nat} (c : Code U m n) (low : ∀ i, width (c.read i) n n ≤ 5) : finrank F U ≤ 39 := by
  classical
  by_cases wide : 39 ≤ n
  swap
  · have h := upper c; omega
  let E := (D n).subtype.comp c.enc
  let trim := MixedTrim.trim E L n
  let u := MixedTrim.quotient E L n
  let bits := c.bits.comp (ker trim).subtype
  have bitInj : Function.Injective bits := c.bits_inj.comp Subtype.val_injective
  have lm := MixedDichotomy.lowDegree
  have ld : L.degree = 8 := by rw [degree_eq_natDegree lm.1.ne_zero,lm.2]; rfl
  have fact (x : ker trim) : L*u x = E x := MixedTrim.factor lm.1 ld x
  have enc (y : U) : (E y).natDegree ≤ n := by
    by_cases nz : E y = 0
    · simp [nz]
    · have h := (natDegree_lt_iff_degree_lt nz).mpr (mem_degreeLT.mp (c.enc y).property)
      omega
  have short (x : ker trim) : (L*u x).natDegree ≤ n-3 := by
    rw [fact]; exact MixedTrim.shortened enc x
  letI (j : Fin 11) : Fact (Irreducible (CertifiedPlaces.P j)) := ⟨CertifiedPlaces.irreducible j⟩
  letI (j : Fin 11) : Module.Finite F (AdjoinRoot (CertifiedPlaces.P j)) :=
    (CertifiedPlaces.degrees j).1.finite_adjoinRoot
  apply MixedPlaceAssembly.capacity_of_readers trim bits bitInj
    (fun j => MixedPlace.atPlace (CertifiedPlaces.P j) u)
  · intro j
    have limits : ∀ k : Fin 11, CertifiedPlaces.deg k ≤ 2 * MixedPlaceAssembly.cap k := by decide
    calc
      _ = (CertifiedPlaces.P j).natDegree := (AdjoinRoot.powerBasis' (CertifiedPlaces.degrees j).1).finrank
      _ = CertifiedPlaces.deg j := (CertifiedPlaces.degrees j).2
      _ ≤ _ := limits j
  · intro i
    let r := width (c.read i) n n
    have lr : r ≤ 5 := low i
    obtain ⟨g,nz,gd,kill⟩ := annihilator (c.read i) n r rfl (by omega)
    have sm : g ∈ D 5 := degreeLT_mono (by omega : r+1 ≤ 5+1) gd
    apply MixedDichotomy.dichotomy u (fun x => bits x i) (c.read i) g n r wide lr nz (mem_degreeLT.mp sm) kill short
    intro x y
    rw [fact,fact]
    exact c.exact_prod i x y
end
end RankFive

namespace MixedPlaceWidth

/-- Transform a verified low-reader capacity and the usual width/rank shortening law into the public width bound. -/
theorem of_shortening (pack : Nat → Nat → Prop)
    (base : ∀ k d, pack k d → 5*k ≤ 3*d+8)
    (shrink : ∀ k d, pack k d → 39 < k → d+1 < 2*k →
      ∃ r s, 6 ≤ r ∧ r < d ∧ 2*k ≤ 2*s+r+1 ∧ pack s (d-r)) :
    ∀ k d, pack k d → 7*k ≤ 4*d+23 := by
  intro k d
  induction d using Nat.strong_induction_on generalizing k with
  | ind d ih =>
    intro h
    by_cases hk : k ≤ 39
    · have prior := base k d h
      omega
    by_cases hnear : d+1 < 2*k
    · obtain ⟨r,s,lb,ub,loss,hshort⟩ := shrink k d h (by omega) hnear
      have prev := ih (d-r) (by omega) s hshort
      by_cases r = 6 <;> omega
    · omega

end MixedPlaceWidth

namespace MixedWidth
open Module Polynomial
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open Apolar PackingReduction PackingShorten
open B_ec0f60edec414399a69382d5350dbfee78613360c1e659c9354c1da8becc1da1.WidthLadder
open B_5a31c8191183879f3595f8349350fb467c6f7c6f8ee6a4b03e62c45007392258.ExactPacking (LinearPacking modelEquiv)

private theorem bound : ∀ k d, Pack k d → 7*k ≤ 4*d+23 := by
  apply MixedPlaceWidth.of_shortening Pack (fun k d => generalBudget d k)
  intro k d pack large near
  have kd := inputWidth pack
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨c⟩ := code_of_pack pack
  have dim : finrank F (V k) = k := by rw [finrank_fin_fun]
  have big : ∃ i, 6 ≤ width (c.read i) n n := by
    by_contra! allSmall
    have h := RankFive.capacity c (fun i => by have := allSmall i; omega)
    rw [dim] at h; omega
  obtain ⟨i,hi⟩ := big
  let r := width (c.read i) n n
  have cap := rank_cap c i
  change r+2*finrank F (V k) ≤ 2*(n+1)+1 at cap
  rw [dim] at cap
  have rn : r ≤ n := by omega
  obtain ⟨S,short,loss⟩ := shrink c i r rfl rn
  rw [dim] at loss
  obtain ⟨e,p,_,works,add,_⟩ := normalize short (k:=finrank F S) le_rfl
  refine ⟨r,finrank F S,hi,by omega,loss,?_⟩
  rw [show n+1-r=n-r+1 by omega]
  exact ⟨e,p,works,add⟩

/-- Width lower bound for unrestricted binary polynomial multiplication packing. -/
theorem width (k d : Nat) (h : LinearPacking k d) : 7*k ≤ 4*d+23 := by
  obtain ⟨e,p,deg,prod⟩ := modelEquiv.mp h
  exact bound k d ⟨e,p,⟨e.map_add,fun u => (degree_lt_iff_coeff_zero _ _).mp (deg u),
    fun u v i => congrFun (prod u v) i⟩,p.map_add⟩
end MixedWidth

-- Source: Canonical #93 field obstruction
namespace FieldPacking
open Module LinearMap
abbrev F := ZMod 2
abbrev V (k : ℕ) := Fin k → F
private def unitVec {k : ℕ} (i : Fin k) : V k := fun j => if i = j then 1 else 0
private theorem insertZeroInj {k : ℕ} :
  Function.Injective (Fin.cons (α:=fun _ : Fin (k+1) => F) 0) := by
  intro x y h
  funext j
  exact congrFun h j.succ
private def insertZero (k : ℕ) : V k →ₗ[F] V (k+1) where
  toFun := Fin.cons (α:=fun _ : Fin (k+1) => F) 0
  map_add' x y := by ext j; cases j using Fin.cases <;> simp [Fin.cons]
  map_smul' t x := by ext j; cases j using Fin.cases <;> simp [Fin.cons]

private theorem noTight {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    {k : ℕ} (hk : 3 ≤ k) (E : V (k+1) →ₗ[F] K) (D : K →ₗ[F] V (k+1))
    (law : ∀ x y, D (E x * E y) = x * y) :
    2 * (k+1) ≤ finrank F K := by
  classical
  have ei : Function.Injective E := by
    intro x y h
    simpa using (law x 1).symm.trans ((congrArg (fun u => D (u*E 1)) h).trans (law y 1))
  have ds : Function.Surjective D := fun x => ⟨E x * E 1, by simpa using law x 1⟩
  let u : Fin (k+1) → K := fun i => E (unitVec i)
  have um (i : Fin (k+1)) : u i ≠ 0 := by
    intro h
    have : unitVec i = (0 : V (k+1)) := ei (h.trans (map_zero E).symm)
    simpa [unitVec] using congrFun this i
  have ui : Function.Injective u := by
    intro i j h
    have eq := congrFun (ei h) i
    by_contra ne
    simp [unitVec,Ne.symm ne] at eq
  have kill (i j : Fin (k+1)) (h : i ≠ j) : D (u i * u j) = 0 := by
    rw [show u i * u j = E (unitVec i) * E (unitVec j) from rfl,law]
    ext t
    by_cases it : i = t
    · subst t; simp [unitVec,Ne.symm h]
    · simp [unitVec,it]
  -- The products with the anchor word inject the zero-coordinate hyperplane into ker D.
  let lin : V k →ₗ[F] K := ((Algebra.lmul F K (u 0)).comp E).comp (insertZero k)
  have lin_apply (x : V k) : lin x = u 0 * E (Fin.cons (α:=fun _ : Fin (k+1) => F) 0 x) := rfl
  have inker (x : V k) : lin x ∈ ker D := by
    rw [LinearMap.mem_ker,lin_apply,show u 0 = E (unitVec 0) from rfl,law]
    ext i
    cases i using Fin.cases <;> simp [unitVec,Ne.symm (Fin.succ_ne_zero _)]
  let embed : V k →ₗ[F] ker D := lin.codRestrict _ inker
  have einj : Function.Injective embed := by
    intro x y eq
    exact insertZeroInj (ei (mul_left_cancel₀ (um 0) (congrArg Subtype.val eq)))
  have dims : finrank F (ker D) + (k+1) = finrank F K := by
    have eq := D.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr ds,finrank_top,Module.finrank_pi] at eq
    simpa [Nat.add_comm] using eq
  by_contra small
  have kg : k ≤ finrank F (ker D) := by
    simpa only [Module.finrank_pi,Fintype.card_fin] using LinearMap.finrank_le_finrank_of_injective einj
  have eqdim : finrank F (V k) = finrank F (ker D) := by
    rw [Module.finrank_pi,Fintype.card_fin]; omega
  have es := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqdim).mp einj
  have lift (p q : Fin (k+1)) (hpq : p ≠ q) : ∃ w : V (k+1), w 0 = 0 ∧ u 0 * E w = u p * u q := by
    obtain ⟨x,hx⟩ := es ⟨u p * u q, kill p q hpq⟩
    exact ⟨Fin.cons (α:=fun _ : Fin (k+1) => F) 0 x, rfl, congrArg Subtype.val hx⟩
  -- In the extremal dimension every distinct pair lifts. Associativity forbids a third coordinate.
  have prod (i j : Fin (k+1)) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
      u i * u j = u 0 * (u i + u j) := by
    obtain ⟨w,w0,hw⟩ := lift i j hij
    have ws (t : Fin (k+1)) (ti : t ≠ i) (tj : t ≠ j) : w t = 0 := by
      obtain ⟨v,_,hv⟩ := lift j t tj.symm
      have eq : E w * u t = u i * E v := by
        apply mul_left_cancel₀ (um 0)
        calc
          u 0 * (E w * u t) = (u 0 * E w) * u t := (mul_assoc ..).symm
          _ = u i * (u j * u t) := by rw [hw,mul_assoc]
          _ = u 0 * (u i * E v) := by rw [← hv,mul_left_comm]
      have dsame := congrFun (congrArg D eq) t
      change D (E w * E (unitVec t)) t = D (E (unitVec i) * E v) t at dsame
      simpa [law,unitVec,Ne.symm ti] using dsame
    have bits (s : F) : s = 0 ∨ s = 1 := (by decide : ∀ v : ZMod 2, v=0 ∨ v=1) s
    -- Binary support on just one coordinate forces zero or its basis vector.
    have wo (a b : Fin (k+1))
        (zeros : ∀ t, t ≠ a → t ≠ b → w t=0) (ha : w a=0) :
        w=0 ∨ w=unitVec b := by
      rcases bits (w b) with hz|ho
      · left; funext t; by_cases h : t=a
        · simpa [h] using ha
        · by_cases v : t=b
          · simpa [v] using hz
          · exact zeros t h v
      · right; funext t; by_cases h : t=b
        · subst t; simp [unitVec,ho]
        · have hz : w t=0 := by
            by_cases v : t=a
            · simpa [v] using ha
            · exact zeros t v h
          simp [unitVec,Ne.symm h,hz]
    have nzw : w ≠ 0 := by
      intro h
      rw [h,map_zero,mul_zero] at hw
      exact (mul_ne_zero (um i) (um j)) hw.symm
    have wi : w i = 1 := (bits _).resolve_left fun h => by
      have he := (wo i j ws h).resolve_left nzw
      rw [he] at hw
      exact hi (ui (mul_right_cancel₀ (um j) hw).symm)
    have wj : w j = 1 := (bits _).resolve_left fun h => by
      have he := (wo j i (fun t a b => ws t b a) h).resolve_left nzw
      rw [he,mul_comm (u i) (u j)] at hw
      exact hj (ui (mul_right_cancel₀ (um i) hw).symm)
    have we : w=unitVec i + unitVec j := by
      ext t
      by_cases ti : i=t
      · subst t; simp [unitVec,wi,hij.symm]
      · by_cases tj : j=t
        · subst t; simp [unitVec,wj,hij]
        · simp [unitVec,ti,tj,ws t (Ne.symm ti) (Ne.symm tj)]
    simpa only [we,map_add] using hw.symm
  let i : Fin (k+1) := ⟨1,by omega⟩
  let j : Fin (k+1) := ⟨2,by omega⟩
  let t : Fin (k+1) := ⟨3,by omega⟩
  have ni : i ≠ 0 := by intro h; have := congrArg Fin.val h; simp [i] at this
  have nj : j ≠ 0 := by intro h; have := congrArg Fin.val h; simp [j] at this
  have nt : t ≠ 0 := by intro h; have := congrArg Fin.val h; simp [t] at this
  have ij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  have it : i ≠ t := by intro h; have := congrArg Fin.val h; simp [i,t] at this
  have jt : j ≠ t := by intro h; have := congrArg Fin.val h; simp [j,t] at this
  have a := prod i j ni nj ij
  have b := prod i t ni nt it
  have c : (u i-u 0)*(u j-u t)=0 := by linear_combination a-b
  rcases mul_eq_zero.mp c with h|h
  · exact ni (ui (sub_eq_zero.mp h))
  · exact jt (ui (sub_eq_zero.mp h))

open Polynomial
abbrev P := Polynomial F

private theorem residueBound :
    ∀ (k : ℕ), 4 ≤ k → ∀ (g : P), g.Monic → Irreducible g →
      ∀ (E : V k →ₗ[F] P) (D : P →ₗ[F] V k),
      (∀ x y, D ((E x * E y) %ₘ g) = x * y) → 2*k ≤ g.natDegree := by
  intro k hk g hg irr E D h
  let _ : Fact (Irreducible g) := ⟨irr⟩
  let _ : FiniteDimensional F (AdjoinRoot g) := hg.finite_adjoinRoot
  let enc := (AdjoinRoot.mkₐ g).toLinearMap.comp E
  let dec := D.comp (AdjoinRoot.modByMonicHom hg)
  have exactMul (x y : V k) : dec (enc x * enc y) = x * y := by
    change D (AdjoinRoot.modByMonicHom hg (AdjoinRoot.mk g (E x) * AdjoinRoot.mk g (E y))) = _
    rw [← map_mul,AdjoinRoot.modByMonicHom_mk]
    exact h x y
  have dim : finrank F (AdjoinRoot g) = g.natDegree :=
    finrank_quotient_span_eq_natDegree
  cases k with
  | zero => omega
  | succ k => exact (noTight (K:=AdjoinRoot g) (by omega) enc dec exactMul).trans_eq dim
theorem result :
    let sumPoly : P → P → P := (·+·)
    let mulPoly : P → P → P := (·*·)
    let residue : P → P → P := (·%ₘ·)
    let plus : F → F → F := (·+·)
    let times : F → F → F := (·*·)
    let encAdd (k : ℕ) (e : V k → P) := ∀ x y, e (fun i => plus (x i) (y i)) = sumPoly (e x) (e y)
    let decAdd (k : ℕ) (d : P → V k) := ∀ u v i, d (sumPoly u v) i = plus (d u i) (d v i)
    let recovers (k : ℕ) (g : P) (e : V k → P) (d : P → V k) :=
      ∀ x y i, d (residue (mulPoly (e x) (e y)) g) i = times (x i) (y i)
    (∀ (k w : ℕ), 0 < w → ∀ (e : V k → P) (d : P → V k),
      (∀ x, (e x).natDegree < w) →
      (∀ x y i, d (mulPoly (e x) (e y)) i = times (x i) (y i)) →
      ∀ g : P, g.Monic → 2*w - 1 ≤ g.natDegree → recovers k g e d) ∧
    (∀ (k : ℕ), 4 ≤ k → ∀ g : P, g.Monic → Irreducible g →
      ∀ (e : V k → P) (d : P → V k), encAdd k e → decAdd k d → recovers k g e d → 2*k ≤ g.natDegree) := by
  dsimp only
  constructor
  · intro k w _ e d bound law g hg n x y i
    have lt : (e x * e y).natDegree < g.natDegree := by
      have := natDegree_mul_le (p:=e x) (q:=e y)
      have := bound x
      have := bound y
      omega
    rw [(modByMonic_eq_self_iff hg).mpr (degree_lt_degree lt)]
    exact law x y i
  · intro k hk g mon ir e d he hd h
    let em : V k →+ P := AddMonoidHom.mk' e he
    let dm : P →+ V k := AddMonoidHom.mk' d fun x y => funext (hd x y)
    exact residueBound k hk g mon ir (em.toZModLinearMap 2) (dm.toZModLinearMap 2) fun x y => funext (h x y)
end FieldPacking

-- Source: FieldGroupCut
namespace FieldGroupCut
open FieldPacking

theorem group_bound {U : Type*} [AddCommGroup U] [Module F U] {s : ℕ}
    (g : P) (hg : g.Monic) (hirr : Irreducible g) (hs : 4 ≤ s)
    (bits : U →ₗ[F] V s) (onto : Function.Surjective bits)
    (ev : U →ₗ[F] AdjoinRoot g) (readers : AdjoinRoot g →ₗ[F] V s)
    (law : ∀ x y, readers (ev x * ev y) = bits x * bits y) : 2*s ≤ g.natDegree := by
  obtain ⟨j, hj⟩ := bits.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have section_law (x : V s) : bits (j x) = x := LinearMap.congr_fun hj x
  let encode := (AdjoinRoot.modByMonicHom hg).comp (ev.comp j)
  let decode := readers.comp (AdjoinRoot.mkₐ g).toLinearMap
  apply FieldPacking.result.2 s hs g hg hirr encode decode
  · exact fun x y => encode.map_add x y
  · exact fun x y i => congrFun (decode.map_add x y) i
  · intro x y i
    have prod_law := law (j x) (j y)
    rw [section_law, section_law] at prod_law
    have lift (z : V s) : AdjoinRoot.mk g (encode z) = ev (j z) :=
      AdjoinRoot.mk_leftInverse hg _
    have reduced (p : P) : AdjoinRoot.mk g (p %ₘ g) = AdjoinRoot.mk g p := by
      rw [← AdjoinRoot.modByMonicHom_mk hg]; exact AdjoinRoot.mk_leftInverse hg _
    change readers (AdjoinRoot.mk g ((encode x * encode y) %ₘ g)) i = _
    rw [reduced, map_mul, lift, lift, prod_law]; rfl

theorem degree_seven {U : Type*} [AddCommGroup U] [Module F U] {s : ℕ}
    (g : P) (hg : g.Monic) (hirr : Irreducible g) (deg : g.natDegree ≤ 7)
    (bits : U →ₗ[F] V s) (onto : Function.Surjective bits)
    (ev : U →ₗ[F] AdjoinRoot g) (readers : AdjoinRoot g →ₗ[F] V s)
    (law : ∀ x y, readers (ev x * ev y) = bits x * bits y) : s ≤ 3 := by
  by_contra! h
  have := group_bound g hg hirr h bits onto ev readers law
  omega
end FieldGroupCut
#print axioms FieldGroupCut.degree_seven

-- Source: FieldGroupAssembly
namespace FieldGroupCut
open FieldPacking Module LinearMap

/-- The local readout need not be onto: first select actual coordinate rows on its range. -/
theorem range_seven {U : Type} [AddCommGroup U] [Module F U] {m : ℕ}
    (g : P) (hg : g.Monic) (hirr : Irreducible g) (deg : g.natDegree ≤ 7)
    (bits : U →ₗ[F] V m) (ev : U →ₗ[F] AdjoinRoot g) (readers : AdjoinRoot g →ₗ[F] V m)
    (law : ∀ x y, readers (ev x * ev y) = bits x * bits y) : finrank F (range bits) ≤ 3 := by
  classical
  obtain ⟨pick, t, ht⟩ := B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914.PackingCoordinates.select (range bits).subtype (range bits).subtype_injective
  let read := LinearMap.pi fun i => (LinearMap.proj (pick i)).comp readers
  apply degree_seven g hg hirr deg (t.toLinearMap.comp bits.rangeRestrict)
    (t.surjective.comp bits.surjective_rangeRestrict) ev read
  intro x y
  funext i
  change readers (ev x * ev y) (pick i) = t (bits.rangeRestrict x) i * t (bits.rangeRestrict y) i
  rw [law,ht,ht]; rfl

/-- Distinct residual places need not give linearly independent groups. -/
theorem grouped_trim {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (trim : U →ₗ[F] V 22) (m : Fin 36 → ℕ) (bits : ∀ j, ker trim →ₗ[F] V (m j))
    (separate : ∀ x, (∀ j, bits j x = 0) → x = 0)
    (small : ∀ j, finrank F (range (bits j)) ≤ (if j.val < 3 then 2 else 3)) :
    finrank F U ≤ 127 := by
  classical
  let code := LinearMap.pi fun j => (bits j).rangeRestrict
  have inj : Function.Injective code := by
    intro x y h
    apply sub_eq_zero.mp; apply separate; intro j
    have eq := congrArg Subtype.val (congrFun h j)
    change bits j x = bits j y at eq
    rw [map_sub,eq,sub_self]
  have size := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype] at size
  have total : ∑ j : Fin 36, (if j.val < 3 then 2 else 3 : ℕ) = 105 := by decide
  have dim := trim.finrank_range_add_finrank_ker
  have smalltrim := Submodule.finrank_le (range trim)
  rw [finrank_fin_fun] at smalltrim
  have kerle := size.trans ((Finset.sum_le_sum fun j _ => small j).trans total.le)
  omega
end FieldGroupCut
#print axioms FieldGroupCut.range_seven
#print axioms FieldGroupCut.grouped_trim

-- Source: FieldGroupReaders
namespace FieldGroupCut
open FieldPacking Module LinearMap

/-- A place may serve several original bits; taking all eligible bits also allows a bit
    to have more than one support. No disjointness of their images is required. -/
theorem from_reader_cover {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {m : ℕ} (trim : U →ₗ[F] V 22) (bits : ker trim →ₗ[F] V m) (inj : Function.Injective bits)
    (K : Fin 36 → Type) [∀ j, Ring (K j)] [∀ j, Module F (K j)]
    (ev : ∀ j, ker trim →ₗ[F] K j)
    (cover : ∀ i, (∀ x, bits x i = 0) ∨ ∃ j, ∃ f : K j →ₗ[F] F,
      ∀ x y, f (ev j x * ev j y) = bits x i * bits y i)
    (localCap : ∀ j (rows : ker trim →ₗ[F] V m) (read : K j →ₗ[F] V m),
      (∀ x y, read (ev j x * ev j y) = rows x * rows y) →
      finrank F (range rows) ≤ (if j.val < 3 then 2 else 3)) : finrank F U ≤ 127 := by
  classical
  let eligible (j : Fin 36) (i : Fin m) := ∃ f : K j →ₗ[F] F,
    ∀ x y, f (ev j x * ev j y) = bits x i * bits y i
  let rows (j : Fin 36) := LinearMap.pi fun i : Fin m =>
    if eligible j i then (LinearMap.proj i).comp bits else 0
  let read (j : Fin 36) := LinearMap.pi fun i : Fin m =>
    if h : eligible j i then h.choose else 0
  apply grouped_trim trim (fun _ => m) rows
  · intro x z
    apply inj
    rw [map_zero]; funext i
    change bits x i = 0
    rcases cover i with h|⟨j,h⟩
    · exact h x
    · have he : eligible j i := h
      have v := congrFun (z j) i
      simpa [rows, he] using v
  · intro j
    apply localCap j _ (read j)
    intro x y; funext i
    by_cases he : eligible j i
    · simpa [rows,read,he] using he.choose_spec x y
    · simp [rows,read,he]
end FieldGroupCut
#print axioms FieldGroupCut.from_reader_cover

-- Source: FieldGroupCaps
namespace FieldGroupCut
open FieldPacking Module LinearMap

theorem range_four {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U] {m : ℕ}
    (g : P) (hg : g.Monic) (hirr : Irreducible g) (deg : g.natDegree = 4)
    (bits : U →ₗ[F] V m) (ev : U →ₗ[F] AdjoinRoot g) (readers : AdjoinRoot g →ₗ[F] V m)
    (law : ∀ x y, readers (ev x * ev y) = bits x * bits y) : finrank F (range bits) ≤ 2 := by
  classical
  let _ : Fact (Irreducible g) := ⟨hirr⟩
  let _ : FiniteDimensional F (AdjoinRoot g) := hg.finite_adjoinRoot
  have dim : finrank F (AdjoinRoot g) = g.natDegree := finrank_quotient_span_eq_natDegree
  have vanish (x : U) (h : ev x = 0) : bits x = 0 := by
    have eq := law x x; rw [h,zero_mul,map_zero] at eq
    funext i; have sq := congrFun eq.symm i
    exact (mul_eq_zero.mp sq).elim id id
  have incl : ker ev ≤ ker bits := fun x hx => vanish x (LinearMap.mem_ker.mp hx)
  have leker := Submodule.finrank_mono incl
  have db := bits.finrank_range_add_finrank_ker
  have de := ev.finrank_range_add_finrank_ker
  by_cases active : ∃ i : Fin m, (LinearMap.proj i).comp readers ≠ 0
  · obtain ⟨i, hi⟩ := active
    have rank := MixedPlace.place_rank ev ((LinearMap.proj i).comp bits) ((LinearMap.proj i).comp readers) hi (fun x y => congrFun (law x y) i)
    change 2 * finrank F (range ev) ≤ finrank F (AdjoinRoot g) + 1 at rank
    rw [dim, deg] at rank
    omega
  · push Not at active
    have bz : bits = 0 := by
      ext x i
      have z := LinearMap.congr_fun (active i) (ev x * ev x)
      change readers (ev x * ev x) i = 0 at z
      rw [law] at z; exact (mul_eq_zero.mp z).elim id id
    rw [bz, LinearMap.range_zero,finrank_bot]; decide

/-- After routing readers, only the place list and its degrees are inputs, not image bounds. -/
theorem capacity_of_cover {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {m : ℕ} (trim : U →ₗ[F] V 22) (bits : ker trim →ₗ[F] V m) (inj : Function.Injective bits)
    (p : Fin 36 → P) (mon : ∀ j, (p j).Monic) (irr : ∀ j, Irreducible (p j))
    (quart : ∀ j : Fin 36, j.val < 3 → (p j).natDegree = 4) (deg : ∀ j, (p j).natDegree ≤ 7)
    (ev : ∀ j, ker trim →ₗ[F] AdjoinRoot (p j))
    (cover : ∀ i, (∀ x, bits x i = 0) ∨ ∃ j, ∃ f : AdjoinRoot (p j) →ₗ[F] F,
      ∀ x y, f (ev j x * ev j y) = bits x i * bits y i) : finrank F U ≤ 127 := by
  apply from_reader_cover trim bits inj (fun j => AdjoinRoot (p j)) ev cover
  intro j rows read h
  split_ifs with hj
  · exact range_four (p j) (mon j) (irr j) (quart j hj) rows (ev j) read h
  · exact range_seven (p j) (mon j) (irr j) (deg j) rows (ev j) read h
end FieldGroupCut
#print axioms FieldGroupCut.range_four
#print axioms FieldGroupCut.capacity_of_cover

-- Source: RankSevenTrim
-- Degree-18 remainder and four leading coefficients; specialization of the #102 trim.

namespace RankSevenTrim
noncomputable section
open Polynomial LinearMap
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open Apolar PackingReduction
variable {U : Type} [AddCommGroup U] [Module F U]

def trim (E : U →ₗ[F] P) (L : P) (n : Nat) : U →ₗ[F] (Fin 22 → F) :=
  LinearMap.pi fun j => if j.val < 18 then
    (lcoeff F j.val).comp ((linearize (fun a : P => a %ₘ L) add_modByMonic).comp E)
    else (lcoeff F (n-(j.val-18))).comp E

def quotient (E : U →ₗ[F] P) (L : P) (n : Nat) : ker (trim E L n) →ₗ[F] P :=
  (linearize (fun a : P => a /ₘ L) add_divByMonic).comp (E.comp (ker (trim E L n)).subtype)

theorem factor {E : U →ₗ[F] P} {L : P} {n : Nat} (mon : L.Monic) (deg : L.degree=18)
    (x : ker (trim E L n)) : L * quotient E L n x = E x := by
  have tr := LinearMap.mem_ker.mp x.property
  have rem : E x %ₘ L = 0 := by
    ext k; rw [coeff_zero]
    by_cases h : k < 18
    · have atK := congrFun tr (⟨k,by omega⟩ : Fin 22)
      simpa [trim,h,linearize] using atK
    · have bound := degree_modByMonic_lt (E x) mon
      rw [deg] at bound
      exact (degree_lt_iff_coeff_zero _ 18).mp bound k (by omega)
  have e := modByMonic_add_div (E x) L
  rw [rem,zero_add] at e
  exact e

theorem shortened {E : U →ₗ[F] P} {L : P} {n : Nat} (enc : ∀ y, (E y).natDegree ≤ n)
    (x : ker (trim E L n)) : (E x).natDegree ≤ n-4 := by
  by_contra! big
  have le := enc x
  have nz : E x ≠ 0 := by intro z; rw [z,natDegree_zero] at big; omega
  let k := (E x).natDegree
  let j : Fin 22 := ⟨18+(n-k),by dsimp [k]; omega⟩
  have atJ := congrFun (LinearMap.mem_ker.mp x.property) j
  have high : ¬j.val < 18 := by dsimp [j]; omega
  have id : n-(j.val-18)=k := by dsimp [j,k]; omega
  have z : (E x).coeff k=0 := by simpa [trim,high,id] using atJ
  rw [show k=(E x).natDegree by rfl,coeff_natDegree] at z
  exact (leadingCoeff_ne_zero.mpr nz) z
end
end RankSevenTrim

-- Source: RankSevenReaders
namespace RankSevenReaders
noncomputable section
open Module LinearMap Polynomial
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open Apolar PackingShorten

theorem capacity {U : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {m n : Nat} (c : Code U m n) (low : ∀ i, width (c.read i) n n ≤ 7)
    (L : P) (lm : L.Monic) (ld : L.natDegree = 18)
    (p : Fin 36 → P) (mon : ∀ j, (p j).Monic) (irr : ∀ j, Irreducible (p j))
    (quart : ∀ j : Fin 36, j.val < 3 → (p j).natDegree = 4) (deg : ∀ j, (p j).natDegree ≤ 7)
    (table : ∀ g : P, g ≠ 0 → g ∈ D 7 → g ∣ L^2 ∨ ∃ j, g ∣ L^2 * p j) : finrank F U ≤ 127 := by
  classical
  by_cases wide : 127 ≤ n
  swap
  · have h := upper c; omega
  let E := (D n).subtype.comp c.enc
  let trim := RankSevenTrim.trim E L n
  let u := RankSevenTrim.quotient E L n
  let bits := c.bits.comp (ker trim).subtype
  have fac (x : ker trim) : L*u x = E x := RankSevenTrim.factor lm (by rw [degree_eq_natDegree lm.ne_zero,ld]; rfl) x
  have enc (y : U) : (E y).natDegree ≤ n := by
    by_cases nz : E y = 0
    · simp [nz]
    · have h := (natDegree_lt_iff_degree_lt nz).mpr (mem_degreeLT.mp (c.enc y).property); omega
  have short (x : ker trim) : (L*u x).natDegree ≤ n-4 := by
    rw [fac]; exact RankSevenTrim.shortened enc x
  apply FieldGroupCut.capacity_of_cover trim bits (c.bits_inj.comp Subtype.val_injective) p mon irr quart deg (fun j => MixedPlace.atPlace (p j) u)
  intro i
  let f := c.read i
  let r := width f n n
  have lr : r ≤ 7 := low i
  obtain ⟨g,nz,gd,kill⟩ := annihilator f n r rfl (by omega)
  have small : g ∈ D 7 := degreeLT_mono (by omega : r+1 ≤ 7+1) gd
  have input (x y : ker trim) : ((L*u x)*(L*u y)).natDegree ≤ 2*n-r :=
    natDegree_mul_le.trans (by have := short x; have := short y; omega)
  have read (x y : ker trim) : f ((L*u x)*(L*u y)) = bits x i * bits y i := by
    rw [fac,fac]; exact c.exact_prod i x y
  rcases table g nz small with dv|⟨j,dv⟩
  · left; intro x
    have divides : L^2 ∣ (L*u x)*(L*u x) := ⟨u x*u x,by ring⟩
    have z := MixedReader.killMultiple f g _ _ nz kill (dv.trans divides) (input x x)
    rw [read] at z; exact (mul_eq_zero.mp z).elim id id
  · right; refine ⟨j,MixedPlace.localRead (mon j) L f,?_⟩; intro x y
    have rep (x y : ker trim) : (L^2*((u x*u y)%ₘp j)).natDegree ≤ 2*n-r := by
      have z := natDegree_modByMonic_lt (u x*u y) (mon j) (irr j).ne_one
      have l : (L^2).natDegree = 36 := by rw [natDegree_pow,ld]
      apply natDegree_mul_le.trans; have := deg j; omega
    exact (MixedPlace.localObserve (mon j) u L g f n r nz kill dv input rep x y).trans (read x y)
end
end RankSevenReaders
#print axioms RankSevenReaders.capacity

-- Source: RankSevenPackStep

namespace RankSevenPackStep
open Module LinearMap Polynomial
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open Apolar PackingReduction PackingShorten

/-- The 256-channel consequence needs only #102's +23, not #122's +22. -/
theorem width (prior : ∀ k d, Pack k d → 7*k ≤ 4*d+23)
    (cut : ∀ k n (c : Code (V k) k n), (∀ i, Apolar.width (c.read i) n n ≤ 7) → k ≤ 127) :
    ∀ k d, Pack k d → 9*k ≤ 5*d+60 := by
  intro k d
  induction d using Nat.strong_induction_on generalizing k with
  | ind d ih =>
    intro pack
    have old := prior k d pack
    by_cases large : 127 < k
    swap
    · omega
    by_cases near : d+1 < 2*k
    swap
    · omega
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    obtain ⟨c⟩ := code_of_pack pack
    obtain ⟨i,hi⟩ : ∃ i, 8 ≤ Apolar.width (c.read i) n n := by
      by_contra! h
      have := cut k n c (fun i => by have := h i; omega)
      omega
    let r := Apolar.width (c.read i) n n
    have dim : finrank F (V k) = k := by rw [finrank_fin_fun]
    have cap := rank_cap c i
    change r+2*finrank F (V k) ≤ 2*(n+1)+1 at cap
    rw [dim] at cap
    have rn : r ≤ n := by omega
    obtain ⟨S,short,loss⟩ := shrink c i r rfl rn
    rw [dim] at loss
    obtain ⟨e,p,_,works,add,_⟩ := normalize short (k:=finrank F S) le_rfl
    have smaller : Pack (finrank F S) (n-r+1) := ⟨e,p,works,add⟩
    change 8 ≤ r at hi
    have child := ih (n-r+1) (by omega) _ smaller
    by_cases r=8 <;> omega

theorem at256 (d : Nat) (h : 9*256 ≤ 5*d+60) : 449 ≤ d := by omega
end RankSevenPackStep
#print axioms RankSevenPackStep.width
#print axioms RankSevenPackStep.at256

-- Source: RankSevenPrimes
namespace RankSevenPrimes
noncomputable section
open Polynomial
open B_0cfb0ec2541b1d08cf4d9a01dca19b89f7eb7e55afd4e9173cacdcb47d19bd50.LinkedBits
open B_0cfb0ec2541b1d08cf4d9a01dca19b89f7eb7e55afd4e9173cacdcb47d19bd50.PackingBits
set_option maxRecDepth 10000
def labels : Array Nat := #[1,19,25,31,37,41,47,55,59,61,67,73,87,91,97,103,109,115,117,131,137,143,145,157,167,171,185,191,193,203,211,213,229,239,241,247,253]
private def z : Array Nat := #[1,1,3,2,1,1,7,1,7,2,7,3,1,7,1,1,1,2,1,3,1,4,7,7,1,4,3,2,1,1,3,1,1,2,3,2,1,5,7,7,5,1,1,1,1,2,1,1,5,1,7,5,1,2,1,2,1,1,1,1,1,2,1,2,1,2,1,5,5,4,1,1,3,2,1,3,3,4,7,6,7,1,3,7,1,1,3,1,1,1,3,1,1,3,7,4,1,4,1,1,3,2,1,2,7,2,7,1,7,6,5,2,1,1,1,1,1,3,5,4,1,4,1,3,3,1,1,1,3,2,1,3,7,4,7,3,7,7,3,2,1,1,1,2,1,1,1,1,7,4,1,6,1,7,1,1,3,2,1,2,3,2,7,7,7,2,5,7,1,1,3,1,1,1,7,1,1,6,7,5,1,1,1,1,1,2,1,2,1,2,7,6,1,3,5,2,1,1,3,1,1,3,3,4,1,2,7,6,3,1,1,1,1,1,1,1,5,1,1,7,1,7,1,4,1,1,3,1,1,2,7,2,1,4,7,1,5,4,1,1,1,2,1,3,5,4,7,1,1,5,3,7,1,1,3,1,1,1,7,1,1,5,7,6,1,4,1,1,1,1,1,3,1,4,1,6,1,7,3,1,1,1,3,2,1,2,3,2,7,2,7,4,5,2,1,1,1,2,1,1,1,1,7,3,1,5,1,2,1,1,1,1,1,2,5,2,1,1,1,2,5,4,1,1,3,2,1,1,3,1,7,1,7,7,1,7,1,1,3,1,1,2,7,2,1,3,7,3,5,1,1,1,1,2,1,2,1,2,7,5,1,1,5,7,1,1,3,1,1,3,3,4,1,7,7,5,3,4,1,1,1,2,1,3,1,4,7,2,1,2,3,7,1,1,3,2,1,1,7,1,7,7,7,1,1,2,1,1,3,1,1,3,7,4,1,1,7,4,3,1,1,1,1,2,1,2,5,2,7,4,1,7,5,2,1,1,1,1,1,3,5,4,1,3,1,1,3,4,1,1,3,1,1,1,3,1,1,4,7,2,1,1,1,1,1,1,1,2,1,2,1,7,1,6,5,1,1,1,3,2,1,3,3,4,7,5,7,3,3,2,1,1,1,2,1,1,5,1,7,6,1,4,1,7]
private def v : Array Nat := #[9,14,13,11,7,6,15,2,12,5,10,4,3,8,12,8,6,15,4,14,3,13,11,10,2,9,7,5,15,10,8,6,5,9,4,7,3,14,13,12,11,2,18,28,9,23,14,12,22,4,25,16,7,15,6,13,20,24,10,8,12,29,5,11,4,9,6,28,26,31,23,26,28,19,13,16,14,21,30,25,17,6,8,20,27,18,22,14,9,10,11,6,7,8,31,17,5,23,29,22,19,27,11,17,20,15,16,6,24,31,21,9,30,20,15,12,10,26,25,29,6,27,5,14,13,4,33,62,49,43,31,44,57,37,52,28,46,40,22,25,36,56,18,47,28,24,9,8,51,43,14,35,12,34,43,50,62,35,25,57,31,23,58,60,39,27,55,44,45,54,59,18,27,30,48,10,9,49,32,62,15,14,48,32,24,63,16,45,12,27,47,37,8,26,38,21,51,34,42,30,17,56,21,53,15,29,59,55,28,10,54,36,27,28,18,20,59,12,14,46,9,58,10,47,57,46,37,26,23,33,43,31,13,51,50,10,41,39,58,44,29,55,22,50,52,61,33,12,11,32,25,62,65,126,97,42,63,54,113,18,21,74,94,79,27,103,68,120,34,40,60,94,17,77,20,117,30,86,47,24,71,122,100,83,61,105,50,39,110,45,89,113,115,49,72,112,36,95,56,48,18,16,103,62,28,100,24,53,78,116,39,44,58,101,93,35,22,20,29,63,124,111,83,98,122,67,49,58,61,22,114,18,75,68,29,92,85,102,127,34,51,113,106,47,17,52,76,44,109,30,92,104,46,79,52,125,23,43,123,84,26,24,98,82,95,106,112,38,53,64,56,85,19,116,69,122,32,119,96,64,48,127,32,118,24,109,95,57,16,39,59,106,101,70,87,123,35,46,78,26,88,80,116,18,23,41,105,78,93,58,39,124,71,101,29,30,122,65,62,22,106,76,53,119,38,85,112,51,81,123,19,114,64,45,114,92,57,52,46,98,110,125,26,42,23,20,49,79,119,90,76,54,45,34,38,30,27,99,97,43,17,18,120,80,60,48,40,77,30,59,24,66,20,115,94,16,123,82,70,99,41,104,35,117,74,118,111,56,52,33,126,84,63,103,42,36,97,28,77,93,21,89,18,118]
def P (k : Fin 36) := atom labels[k.val+1]!
def deg (k : Fin 36) : Nat := if k.val<3 then 4 else if k.val<9 then 5 else if k.val<18 then 6 else 7
private def check (i : Nat) := (times z[i]! labels[i/14+1]! ^^^ times v[i]! (i%14+2)) == 1

private theorem batch0 : (List.range 56).all (fun j => check (j+0)) = true := by decide
private theorem batch1 : (List.range 56).all (fun j => check (j+56)) = true := by decide
private theorem batch2 : (List.range 56).all (fun j => check (j+112)) = true := by decide
private theorem batch3 : (List.range 56).all (fun j => check (j+168)) = true := by decide
private theorem batch4 : (List.range 56).all (fun j => check (j+224)) = true := by decide
private theorem batch5 : (List.range 56).all (fun j => check (j+280)) = true := by decide
private theorem batch6 : (List.range 56).all (fun j => check (j+336)) = true := by decide
private theorem batch7 : (List.range 56).all (fun j => check (j+392)) = true := by decide
private theorem batch8 : (List.range 56).all (fun j => check (j+448)) = true := by decide
private theorem cert (i : Fin 504) : check i.val=true := by
  have h := i.isLt
  have bound : i.val/56 < 9 := by omega
  have mem : i.val%56 ∈ List.range 56 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  interval_cases e : i.val/56
  · have z := List.all_eq_true.mp batch0 (i.val%56) mem; rwa [show i.val%56+0=i.val by omega] at z
  · have z := List.all_eq_true.mp batch1 (i.val%56) mem; rwa [show i.val%56+56=i.val by omega] at z
  · have z := List.all_eq_true.mp batch2 (i.val%56) mem; rwa [show i.val%56+112=i.val by omega] at z
  · have z := List.all_eq_true.mp batch3 (i.val%56) mem; rwa [show i.val%56+168=i.val by omega] at z
  · have z := List.all_eq_true.mp batch4 (i.val%56) mem; rwa [show i.val%56+224=i.val by omega] at z
  · have z := List.all_eq_true.mp batch5 (i.val%56) mem; rwa [show i.val%56+280=i.val by omega] at z
  · have z := List.all_eq_true.mp batch6 (i.val%56) mem; rwa [show i.val%56+336=i.val by omega] at z
  · have z := List.all_eq_true.mp batch7 (i.val%56) mem; rwa [show i.val%56+392=i.val by omega] at z
  · have z := List.all_eq_true.mp batch8 (i.val%56) mem; rwa [show i.val%56+448=i.val by omega] at z
private theorem coprimeSmall (i : Fin 504) : IsCoprime (atom labels[i.val/14+1]!) (atom (i.val%14+2)) :=
  coprimeOfBits z[i.val]! v[i.val]! _ _ (beq_iff_eq.mp (cert i))

theorem degrees (k : Fin 36) : (P k).Monic ∧ (P k).natDegree = deg k := by
  have tab : ∀ k : Fin 36, (word labels[k.val+1]!).toNat < 2^(deg k + 1) ∧
    (word labels[k.val+1]!).getLsbD (deg k) = true := by decide
  exact leading _ _ (tab k).1 (tab k).2

private theorem zeroAtom : atom 0=0 := by ext k; simp [atom,synth_full,word,scalar]
private theorem oneAtom : atom 1=1 := (expand15 (word 1)).symm.trans one29

theorem irreducible (k : Fin 36) : Irreducible (P k) := by
  obtain ⟨mon,nd⟩ := degrees k
  have bounds : 4 ≤ deg k ∧ deg k ≤ 7 := by unfold deg; split_ifs <;> decide
  have ne : P k ≠ 1 := by intro eq; rw [eq,natDegree_one] at nd; omega
  apply (mon.irreducible_iff_lt_natDegree_lt ne).mpr
  intro q mq sz dvd
  rw [Finset.mem_Ioc,nd] at sz
  have short : q.degree < (4 : WithBot Nat) :=
    (natDegree_lt_iff_degree_lt (n := 4) mq.ne_zero).mp (show q.natDegree < (4 : Nat) by omega)
  obtain ⟨i,hi,eq⟩ := MixedPoly.represent short (by decide)
  have lo : 2 ≤ i := by
    by_contra! low
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact mq.ne_zero (eq.symm.trans zeroAtom)
    · rw [←eq,oneAtom,natDegree_one] at sz; omega
  let t : Fin 504 := ⟨14*k.val+(i-2),by have := k.isLt; change i < 16 at hi; omega⟩
  have co := coprimeSmall t
  rw [show t.val/14 = k.val by dsimp [t]; change i < 16 at hi; omega,
    show t.val%14+2 = i by dsimp [t]; change i < 16 at hi; omega,eq] at co
  have un := co.symm.isUnit_of_dvd dvd
  have nq := natDegree_eq_zero_of_isUnit un
  omega
end
end RankSevenPrimes
#print axioms RankSevenPrimes.irreducible

-- Source: RankSevenConcrete
namespace RankSevenConcrete
noncomputable section
open Polynomial Module
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open Apolar PackingReduction PackingShorten
open B_0cfb0ec2541b1d08cf4d9a01dca19b89f7eb7e55afd4e9173cacdcb47d19bd50.LinkedBits
open B_0cfb0ec2541b1d08cf4d9a01dca19b89f7eb7e55afd4e9173cacdcb47d19bd50.PackingBits (synth_full scalar)

def trimPolynomial : Apolar.P := atom 980 * atom 700

def WordCover : Prop := ∀ i : Fin 255, atom (i.val+1) ∣ trimPolynomial^2 ∨
    ∃ j : Fin 36, atom (i.val+1) ∣ trimPolynomial^2 * RankSevenPrimes.P j

theorem capacity (cover : WordCover) {k n : Nat} (c : Code (V k) k n)
    (low : ∀ i, width (c.read i) n n ≤ 7) : k ≤ 127 := by
  have a := leading 980 9 (by decide) (by decide)
  have b := leading 700 9 (by decide) (by decide)
  have mon : trimPolynomial.Monic := a.1.mul b.1
  have deg : trimPolynomial.natDegree = 18 := by
    rw [trimPolynomial,natDegree_mul a.1.ne_zero b.1.ne_zero,a.2,b.2]
  have result := RankSevenReaders.capacity c low trimPolynomial mon deg RankSevenPrimes.P
    (fun j => (RankSevenPrimes.degrees j).1) RankSevenPrimes.irreducible
    (fun j hj => (RankSevenPrimes.degrees j).2.trans (by simp [RankSevenPrimes.deg,hj]))
    (fun j => (RankSevenPrimes.degrees j).2.le.trans (by unfold RankSevenPrimes.deg; split_ifs <;> decide)) (by
      intro g nz small
      obtain ⟨u,hu,hg⟩ := MixedPoly.represent (n:=8) (mem_degreeLT.mp small) (by decide)
      have pos : u ≠ 0 := by
        rintro rfl
        have zero : atom 0 = 0 := by ext i; simp [atom,synth_full,word,scalar]
        exact nz (hg.symm.trans zero)
      change u < 256 at hu
      let idx : Fin 255 := ⟨u-1,by omega⟩
      have eq : idx.val+1=u := by dsimp [idx]; omega
      have step := cover idx
      rwa [eq,hg] at step)
  rwa [finrank_fin_fun] at result

theorem width256 (cover : WordCover) (prior : ∀ k d, Pack k d → 7*k ≤ 4*d+23)
    {d : Nat} (h : Pack 256 d) : 449 ≤ d :=
  RankSevenPackStep.at256 d (RankSevenPackStep.width prior (fun _ _ c low => capacity cover c low) 256 d h)
end
end RankSevenConcrete
#print axioms RankSevenConcrete.width256

-- Source: RankSevenPrior
namespace RankSevenConcrete
open Polynomial
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914.PackingReduction
open B_ec0f60edec414399a69382d5350dbfee78613360c1e659c9354c1da8becc1da1.WidthLadder (asPolynomials)
open B_5a31c8191183879f3595f8349350fb467c6f7c6f8ee6a4b03e62c45007392258.ExactPacking (LinearPacking modelEquiv)

/-- The only extra certificate input is the 255-entry polynomial cover. -/
theorem width256_of_wordCover (cover : WordCover) {d : Nat} (h : LinearPacking 256 d) : 449 ≤ d := by
  obtain ⟨e,p,deg,prod⟩ := modelEquiv.mp h
  apply width256 cover (fun k d pack => MixedWidth.width k d (modelEquiv.mpr (asPolynomials pack)))
  exact ⟨e,p,⟨e.map_add,fun u => (degree_lt_iff_coeff_zero _ _).mp (deg u),
    fun u v i => congrFun (prod u v) i⟩,p.map_add⟩
end RankSevenConcrete
#print axioms RankSevenConcrete.width256_of_wordCover
