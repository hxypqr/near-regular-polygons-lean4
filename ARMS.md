# Physical reflection words for the two arms

This gives the physical paths for the two arm types in Section 5. [OrbitArmExplicit](Polygon/OrbitArmExplicit.lean) defines the lists and proves their periodic decompositions. [OrbitArmMargin](Polygon/OrbitArmMargin.lean) proves the scalar endpoint tests. [OrbitArmTracks](Polygon/OrbitArmTracks.lean) proves traversal of the full lists. [OrbitArmInterceptLaunch](Polygon/OrbitArmInterceptLaunch.lean) proves the physical trajectory, its endpoints and the reference frames. [OrbitArmConstruction](Polygon/OrbitArmConstruction.lean) supplies both moving first variations.

## Indices

Start at vertex zero of the counterclockwise unit-side regular polygon. Take $\theta=\pi/n$, $C=\cot\theta$, $c=\cos\theta$, $w_h=\sin(h\theta)$, $q_h=w_h/w_1$, $m=4na$ and $\ell=2nb$, where $a,b$ are positive integers. Write $R(i,h,k)$ for the list of $k$ labels $i+hj$ with $0\le j<k$, taken modulo $n$. Concatenation is in traversal order.

* For the side arm take the $\ell$ blocks $[2t]\,R(2t+1,2,m+1)$ in increasing order, starting at $t=0$. Delete just the initial label zero. This reflection fixes the starting vertex even during a deformation.
* For the chord arm first take $\ell$ blocks of type A and then $\ell$ blocks of type B, restarting $t$ at zero. In A put $i=1-6t$ and concatenate $R(i,1,m-1)$, $R(i,3,m)$, $R(i+1,5,m-1)$ and $R(i-5,3,m)$. For $n=5$ replace the third row by the singleton $[i+1]$. In B put $i=1-2t$ and concatenate $R(i,1,m+1)$ and $R(i+2,3,m-1)$.

## Development

Write $d=1,2$ for the span, $e$ for the corresponding unit chord direction and $J$ for positive quarter turn. Use coordinates $T,Z$ along $e,SJe$ with $S=1$ for the side and $S=-1$ for the chord. The target is $(Y,X)$, with $Y=\lambda X$.

| Arm | $X$ | $\lambda$ |
| --- | --- | --- |
| Side | $\ell w_2$ | $(m+1)C+1/X$ |
| Chord | $\ell(A+B)$ | $mC-\cot(2\theta)+q_2/X$ |

Here $A=w_1+2w_3+w_5=4c^2 w_3$ and $B=w_1+w_3=4c^2w_1$. These values agree with the two shears at angles $-\theta$ and $2\theta$.

Let $o$ be $+1$ before the first impact and change its sign at each impact. In a row of step $h$ the developed edge is directed at angle $oh\theta$ from $e$. Use $h=0$ for the intervening side-arm singletons. The advance in the index between rows $h,k$ is $(h+k)/2$ modulo $n$. The directed midpoint recurrence follows by summing consecutive side vectors and then reflecting in the first side.

$$
\Delta T=\tfrac C2(w_h+w_k),\qquad
\Delta Z=\tfrac{SoC}{2}(\cos(k\theta)-\cos(h\theta)).
$$

In particular, consecutive midpoints in one row differ by $(Cw_h,0)$. At a change of row the second component is $(w_h+w_k)/2$. Hence a row of $r$ walls takes the lower left coordinates $(T_0,Z_0)$ to $(T_0+rCw_h,Z_0+w_h)$. Its first midpoint is $(T_0+Cw_h/2,Z_0+w_h/2)$. The first lower left coordinates are $(1/2,0)$ for the side and $(c,0)$ for the chord.

## Crossing inequalities

Set $D=T_0-\lambda Z_0$ at a row boundary. Write $L=Cw_h$ and $u=So\cos(h\theta)$. The lower and upper endpoints of the first edge have offsets $D+(L-u)/2$ and $D+(L+u)/2-\lambda w_h$ from the ray. After $j$ steps add $jL$ to both offsets and multiply $u$ by $(-1)^j$. For $1\le h<n$ we have $L\ge|\cos(h\theta)|$, so only the first lower and last upper inequalities need to be checked. At a zero-height singleton the two endpoints are ordered by the same formulas. The required inequalities are
$$
D_{\rm start}>-(L-u_{\rm first})/2,\qquad D_{\rm end}<(L-u_{\rm last})/2.
$$

For the side, at the boundaries of the $h=2$ row the offsets are $1/2-t/\ell$ and $1/2-(t+1)/\ell$. Both margins are $1/2$. The singleton at each intermediate boundary also has margin $1/2$ and $0<t+1<\ell$.

For the chord put $\varepsilon=q_2/X$, $g=q_3/q_2$ and $W=q_4/2$. For a row of length $r$ the increment of $D+\varepsilon Z_0$ is $((r-m)C+\cot(2\theta))w_h$. The following table records successive values at the row boundaries, including both ends.

| Block | $D+\varepsilon Z_0$ | Margins at the same boundaries |
| --- | --- | --- |
| A | $c,\ g-c,\ W,\ g-W,\ c$ | $c,\ c,\ W,\ W,\ c$ |
| B | $c,\ c+g,\ c$ | $c,\ c,\ c$ |

Indeed, $C-\cot(2\theta)=1/w_2$, $g=2c-1/(2c)$, and $2W-g=w_5/w_2\ge0$. The values of $\varepsilon Z_0$ increase from zero to $g$ through the A blocks and then to $2c$ through the B blocks. Internal row boundaries lie strictly inside these respective intervals. The pentagon's zero-height third row has two coinciding boundaries strictly inside the interval. These facts give both strict inequalities for every row by the table.

The orientation of each crossing is outward from its current tile. Strict open-edge intersections in this order give the path by convexity. In the last row the final label is $-1$. For the side the row ends with $o=1$ and the last midpoint is $(Y-1/2-Cw_2/2,X-w_2/2)$. The vector from that midpoint to the final vertex in the reflected tile is $(1+\cos(2\theta)/2,w_2/2)$. For the chord the row ends with $o=-1$ and the last midpoint is $(Y-c-Cw_3/2,X-w_3/2)$. The corresponding vector is $(2c+\cos(3\theta)/2,w_3/2)$. The terminal labels are respectively 1 and 2, with linear parts given by reflection in side zero and the identity.

## Moving polygons and nested words

The following is the proposed comparison. The actual moving first-variation theorem remains open in this snapshot.

At the level of reflected isometries, use a full row of length $m$ followed by a fixed end correction. For length $m+1$ append the label $i$. For length $m-1$ append $i-h$, canceling the last reflection. In the pentagon use a fixed singleton for the collapsed row. The full row is the $2a$-th power of the $2n$-letter core loop with parameters $(i,i-h,0)$. Conjugate each powered loop by the fixed prefix preceding it, collecting fixed letters at the right. Each conjugate at the reference polygon translates by $nC\,2w_h$ along $e$ for a single loop.

The fixed parts of the three types of block are $[2t,2t+1]$, $[-6t,-6t-3]$ and $[1-2t,-2t]$. They have period $n$. Within each period they reproduce the core loops with pairs $(0,-1),(0,3),(1,2)$ at the zero outer parameter. Their initial translation vectors point respectively along the inner direction for the side, and opposite the inner direction for both chord blocks. Each period occurs $2b$ times. Taking inverses of the two chord periods matches the sign convention in the nested winding construction. The order of the conjugated powers matters for the first derivative.

[OrbitArmMovingRow](Polygon/OrbitArmMovingRow.lean) identifies the isometries of the moving rows for every marking. [OrbitArmPeriodJet](Polygon/OrbitArmPeriodJet.lean) lifts the ordered product of conjugated blocks to a moving period. [OrbitArmSideJet](Polygon/OrbitArmSideJet.lean) and [OrbitArmChordJetRealized](Polygon/OrbitArmChordJetRealized.lean) identify the resulting developments with the ones along the physical paths. The chord proof keeps the larger period before the smaller one. These arguments determine the jets directly from the wall order.

## Numerical cross-check

Independent straight flight and reflection, with $5\le n\le13$, $1\le a,b\le3$ and both spans, produced exactly these lists in 162 cases, totaling 1,583,703 impacts. This is a floating-point regression test. The case $n=6$ is included only for the geometry, since its inverse argument is separate.

