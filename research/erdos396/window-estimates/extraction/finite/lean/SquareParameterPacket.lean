import PairedEndpoints

/-! Eleven consecutive square endpoints passing the width-70 ordinary tests
force a width-19 factorial square. The only finite calculation is a table of
prime powers and incompatible resultant residues. -/
namespace Erdos396.SquareParameterPacket
open Finset

private def primes : Finset ℕ := {3,5,7,11,13,17,19,23,29,31}

private def modulus : ℕ → ℕ
  | 3 => 3^16
  | 5 => 5^10
  | 7 => 7^7
  | 11 => 11^4
  | 13 => 13^3
  | 17 => 17^3
  | 19 => 19^3
  | 23 => 23^3
  | 29 => 29^2
  | 31 => 31^2
  | 37 => 37^2
  | _ => 1

private def possible (p j : ℕ) : Prop := ∃ i : Fin 19, Nat.ModEq p (2*i.val) (2*j+1)
private instance (p j : ℕ) : Decidable (possible p j) := by unfold possible; infer_instance
private def relation (q u v h : ℕ) : Prop :=
  Nat.ModEq q (v^2+(u+2*h^2)^2) (2*v*(u+2*h^2)+8*h^2*u)
private instance (q u v h : ℕ) : Decidable (relation q u v h) := by unfold relation; infer_instance

set_option maxRecDepth 100000 in
private theorem moduli : ∀ p : Fin 38, p.val.Prime → p.val≠2 →
    (p.val∈primes ∨ p.val=37) ∧
    modulus p.val = p.val^(1+((51:ℕ).factorial.factorization p.val -
      (18:ℕ).factorial.factorization p.val)) := by decide +kernel

set_option maxRecDepth 100000 in
private theorem at37 : ∀ j : Fin 19, possible 37 j.val →
    ∀ r : Fin 1369, ¬Nat.ModEq 1369 (2*r.val^2) (2*j.val+1) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem no_collisions : ∀ p : Fin 38, p.val∈primes →
    ∀ j : Fin 19, possible p.val j.val → ∀ l : Fin 19, possible p.val l.val →
    ∀ h : Fin 11, 0<h.val →
      ¬relation (modulus p.val) (2*j.val+1) (2*l.val+1) h.val := by decide +kernel

private theorem resultant {x h q u v : ℕ} (hu : Nat.ModEq q (2*x^2) u)
    (hv : Nat.ModEq q (2*(x+h)^2) v) : relation q u v h := by
  have left := (hv.pow 2).add ((hu.add_right (2*h^2)).pow 2)
  have right := ((hv.mul_left 2).mul (hu.add_right (2*h^2))).add (hu.mul_left (8*h^2))
  apply left.symm.trans
  convert right using 1
  ring

private theorem obstruction (x : ℕ) (h : (x^2).descFactorial 70 ∣ (x^2).centralBinom)
    (bad : ¬ (x^2).factorial^2 ∣ (2*(x^2-19)).factorial) :
    ∃ p : ℕ, p∈primes ∧ ∃ j : Fin 19, possible p j.val ∧
      Nat.ModEq (modulus p) (2*x^2) (2*j.val+1) := by
  have h70 : 70 ≤ x^2 := Nat.descFactorial_pos.mp
    (Nat.pos_of_dvd_of_pos h (Nat.centralBinom_pos _))
  have hx : x^2-19+19=x^2 := by omega
  obtain ⟨p,hp,hpt,hsize,i,hi,j,hj,hm,hq⟩ := PairedEndpoints.deficit_forces_residue
    (m:=x^2-19) (d:=19) (k:=51) (by decide) (by decide)
    (by simpa only [hx] using h) (by decide +kernel) (by simpa only [hx] using bad)
  simp only [hx] at hm hq
  have hp38 : p<38 := by omega
  obtain ⟨hmemb,he⟩ := moduli ⟨p,hp38⟩ hp hpt
  have hpq : p ∣ modulus p := by rw [he]; exact dvd_pow_self _ (by omega)
  rw [← he] at hq
  have hpos : possible p j := ⟨⟨i,hi⟩,(hm.mul_left 2).symm.trans (hq.of_dvd hpq)⟩
  rcases hmemb with hpr | h37
  · exact ⟨p,hpr,⟨j,hj⟩,hpos,hq⟩
  · change p=37 at h37
    subst p
    have hred : Nat.ModEq 1369 (x%1369) x := Nat.mod_modEq _ _
    exact False.elim (at37 ⟨j,hj⟩ hpos ⟨x%1369,Nat.mod_lt _ (by decide)⟩
      (((hred.pow 2).mul_left 2).trans hq))

private theorem count_primes : primes.card < (univ : Finset (Fin 11)).card := by decide +kernel

private theorem pigeonhole (t : ℕ) (p : Fin 11 → ℕ) (hp : ∀ i, p i∈primes)
    (j : Fin 11 → Fin 19) (hj : ∀ i, possible (p i) (j i).val)
    (hq : ∀ i : Fin 11, Nat.ModEq (modulus (p i)) (2*(t+i.val)^2) (2*(j i).val+1)) : False := by
  have hc := count_primes
  obtain ⟨a,_,b,_,hne,heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc (fun i _ => hp i)
  have clash (u v : Fin 11) (hlt : u.val<v.val) (hprime : p u=p v) : False := by
    have bound : p u<38 := by
      have hu := hp u
      simp [primes] at hu
      omega
    let h : Fin 11 := ⟨v.val-u.val,by omega⟩
    have hpos : 0<h.val := by dsimp [h]; omega
    have hsum : t+v.val=t+u.val+h.val := by dsimp [h]; omega
    have vq : Nat.ModEq (modulus (p u)) (2*(t+u.val+h.val)^2) (2*(j v).val+1) := by
      rw [hprime,←hsum]
      exact hq v
    have hvj : possible (p u) (j v).val := by rw [hprime]; exact hj v
    exact no_collisions ⟨p u,bound⟩ (hp u) (j u) (hj u) (j v)
      hvj h hpos (resultant (x:=t+u.val) (h:=h.val) (q:=modulus (p u))
        (u:=2*(j u).val+1) (v:=2*(j v).val+1) (hq u) vq)
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact clash a b hab heq
  · exact clash b a hba heq.symm

private theorem no_cover (t : ℕ) (h : ∀ i : Fin 11, ∃ p : ℕ, p∈primes ∧
    ∃ j : Fin 19, possible p j.val ∧ Nat.ModEq (modulus p) (2*(t+i.val)^2) (2*j.val+1)) :
    False := by
  choose p hp j hj hq using h
  exact pigeonhole t p hp j hj hq

/-- Input a common parameter whose eleven consecutive squares all pass the
ordinary width-70 descending test. One of those squares ends a width-19
factorial square at the corresponding lower endpoint. -/
theorem eleven_squares (t : ℕ) (hw : ∀ i : Fin 11,
    ((t+i.val)^2).descFactorial 70 ∣ ((t+i.val)^2).centralBinom) :
    ∃ i : Fin 11, ((t+i.val)^2).factorial^2 ∣ (2*((t+i.val)^2-19)).factorial := by
  apply Classical.byContradiction
  intro hempty
  apply no_cover t
  intro i
  exact obstruction (t+i.val) (hw i) (fun h => hempty ⟨i,h⟩)

end Erdos396.SquareParameterPacket

#print axioms Erdos396.SquareParameterPacket.eleven_squares
