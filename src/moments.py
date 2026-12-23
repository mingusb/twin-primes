"""Pick integer parameters for the checked base-2 bound.

For N = 2^j = 2X + 2 the rendered allowance is (4j+8) N / 2^a.
A ticket is a sufficient certificate. Lean checks the old maximum, the
new feasible value and the comparison. It does not need to trust the
search or assume the new value is optimal.
"""
from math import isqrt

SIZES=(256,1024,2048,4096,16384,65536,262144,1048576)


def parameters(j,a):
    if type(j) is not int or type(a) is not int or not 1<=a<=j:
        raise ValueError('Require positive integers a <= j')
    m=(j//a-1)//3
    # For fixed m the objective (u+1)^(m+1)/(j+1)^u increases until
    # its adjacent ratio drops below one. Work only with integers.
    lo,hi=0,m+1
    while lo<hi:
        u=(lo+hi)//2
        if (u+2)**(m+1)>(j+1)*(u+1)**(m+1):
            lo=u+1
        else:
            hi=u
    return m,lo


def affordable(j,a,m,u):
    return a+3*a*m<=j and (1<<a)*(j+1)**u <= (j+1)*(u+1)**(m+1)


def choose(j):
    if type(j) is not int or j<4:
        raise ValueError('j must be an integer of at least four')
    old=(isqrt(12*j+1)-1)//6
    lo,hi=old,j+1
    while lo+1<hi:
        a=(lo+hi)//2
        m,u=parameters(j,a)
        if affordable(j,a,m,u):
            lo=a
        else:
            hi=a
    m,u=parameters(j,lo)
    if not (affordable(j,lo,m,u) and old+3*old*old<=j<(old+1)*(3*old+4)):
        raise ArithmeticError('No valid admission ticket')
    return dict(j=j,old=old,new=lo,m=m,u=u,saved=lo-old)


def study():
    return [choose(j) for j in SIZES]


def source(rows):
    lines=['import TunedFermat','',
        '/-! Certificate rows from moments.py. The first exponent is maximal',
        'under the former room condition. The new exponent is feasible. -/',
        'namespace SingleBase.Tuned','open ShiftTest SieveKit ShiftTransfer','',
        'structure Pick (j e a m u gain : ℕ) : Prop where',
        '  former : e+3*e*e ≤ j',
        '  stops : j < (e+1)+3*(e+1)*(e+1)',
        '  room : a+3*a*m ≤ j',
        '  price : 2^a*(j+1)^u ≤ (j+1)*(u+1)^(m+1)',
        '  rise : a = e+gain','',
        'theorem Pick.compare {j e a m u g X : ℕ} (p : Pick j e a m u g)',
        '    (size : 2*X+2 = 2^j) (hx : 3 ≤ X) {s : Screen} (test : usesTwo s) :',
        '    (∀ z, 2^(z+3*z*z) ≤ 2*X+2 → z ≤ e) ∧',
        '    2^g*(2^e*(pairCount X s - T X)) ≤ (4*j+8)*(2*X+2) := by',
        '  constructor',
        '  · intro z h',
        '    rw [size] at h',
        '    have fine := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h',
        '    by_contra! more',
        '    have le := Nat.mul_le_mul (show 3*(e+1) ≤ 3*z by omega) more',
        '    exact p.stops.not_ge ((Nat.add_le_add more le).trans fine)',
        '  · rw [← mul_assoc,←pow_add,add_comm g,←p.rise]',
        '    have t : Ticket (2*X+2) j a m u :=',
        '      ⟨(Nat.pow_le_pow_right (by decide) p.room).trans_eq size.symm,size.le,p.price⟩',
        '    exact (pair test hx t).2','',
        'set_option exponentiation.threshold 8192','']
    for r in rows:
        lines+=['theorem sample{j} : Pick {j} {old} {new} {m} {u} {saved} := by'.format(**r),
                '  constructor <;> decide','']
    return '\n'.join(lines+['#print axioms Pick.compare','#print axioms sample4096',
                              '#print axioms sample1048576','end SingleBase.Tuned',''])


if __name__=='__main__':
    print(source(study()),end='')
