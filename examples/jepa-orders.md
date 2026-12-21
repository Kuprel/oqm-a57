# A separate search at orders 12 and 13

Neither search found a connected graph of average mixing rank two. This is computational evidence. The Lean proofs cover the necessary conditions, while the enumeration and its implementation require separate review.

| Order | Eleven-vertex seeds | Output records | Isomorphism classes | Simple spectra | Average rank two |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 12 | 1,018,997,864 | [2,752](../output/jepa-order12.g6) | 1,491 | 0 | 0 |
| 13 | 1,018,997,864 | [1,440](../output/jepa-order13.g6) | 164 | 0 | 0 |

## Check the saved records

Run `python3 -I examples/jepa-orders.py` from the project root. It reads every record, including duplicates, checks connectivity and computes the rank of the Gram matrix of $I,A,\ldots,A^{n-1}$ for the trace pairing. For a real symmetric adjacency matrix $A$ this rank is the number of distinct eigenvalues, by the Vandermonde determinant. All ranks are below $n$. By [Theorem G](../A57/Gap.lean) the four-cycle is the only connected rank-two example with a repeated root below order 128.

For a second check, put `labelg` from [nauty](https://pallini.di.uniroma1.it/) on the search path or set `LABELG` to its executable. Run `uv run --python 3.13 examples/jepa-orders.py --rank`. This computes canonical labels and uses [exact rational linear algebra](../check.py) to check the average rank of every class directly. The [recorded counts](../output/jepa-orders.txt) give minimum ranks three and six. Both checks start from the saved records. Recreating the search is a separate step.

## Why the search covers the candidates

All vector equations in this section use arithmetic modulo two. Write $D=A\mathbf1$. [Theorem P](../A57/Parity.lean) requires $AD=sD+p\mathbf1$ for some bits $s,p$. Let $F$ be the adjacency after deleting vertices, $u=F\mathbf1$ and $h$ the restriction of $D$ to the remaining vertices. The seed may be disconnected.

**Order 12.** Delete a vertex of minimum degree, with attachment column $x$ and degree parity $k$. Then $x=h+u$. The old rows of the equation give

$$
(F+(s+k)I)h=ku+p\mathbf1.
$$

The [enumerator](jepa-extend.cpp) solves both possible systems for the left side and tries all right sides. It checks the attachment parity and the minimum degree condition. Extra solutions are harmless.

**Order 13.** Delete the two vertices of lowest degree in the larger degree-parity class. Their common parity is $k$, their attachment columns are $x,y$, and $e$ indicates the edge between them. The odd case of P gives $AD=pD$ and characteristic polynomial $X(X+p)^{n-1}$. Thus

$$
z=x+y=h+u,\qquad (F+(p+k)I)h=ku,\qquad x^\top h=k(p+e).
$$

Both $h$ and $z$ have even weight by the handshaking lemma. Equal attachments would give a transposition, excluded by [Theorem T](../A57/Triple.lean). The coefficient of $X^{n-2}$ is the parity of the edge count. The two attachments together have even weight, so $e=|E(F)|+p(n-1)/2$ modulo two. For every solution the program enumerates unordered pairs with the required sum, parity and degree bounds. For an old vertex $i$ of parity $k$ its final degree is at most $\deg_F(i)+2-z_i$. The larger of the two deleted degrees must be at most this upper bound, and the program checks the actual degrees afterwards.

**Both orders.** The diagonal vectors of the powers $A^j$ are linear combinations of the squared eigenvector columns on [page 2](../output/pdf/Questions.pdf#page=2). At rank two these vectors together with $\mathbf1$ span at most two dimensions. The program first checks the degrees and incident triangle counts, then the remaining powers through $n-1$, and requires connectivity. Walk counts fit in signed 64-bit integers since $12^{12}<2^{63}$. The cross products use 128 bits.

## Recreate both searches

Use GCC and [nauty 2.9.3](https://pallini.di.uniroma1.it/nauty2_9_3.tar.gz). The tarball used here has SHA-256 `9fc4edae04f88a0f5883985be3b39cf7f898fd6cc96e96b9ee25452743cc1b5b`. From the project root, set `NAUTY` to the absolute path of the extracted directory. This run processes over a billion seeds twice. Allow several CPU hours.

```sh
set -eu
repo=$PWD
cd "$NAUTY"
./configure
make geng labelg
gcc -O3 -march=native -mpopcnt -DMAXN=WORDSIZE -DWORDSIZE=32 \
    -DOUTPROC=extension -DSUMMARY=totals -c geng.c -o jepa-geng.o
g++ -std=c++17 -O3 -march=native "$repo/examples/jepa-extend.cpp" \
    jepa-geng.o gtoolsW.o nautyW1.o nautilW1.o naugraphW1.o \
    schreierW.o naurng.o -o jepa
A57_ADD=1 nice ./jepa 11 > jepa-12.g6
A57_ADD=2 nice ./jepa 11 > jepa-13.g6
cmp jepa-12.g6 "$repo/output/jepa-order12.g6"
cmp jepa-13.g6 "$repo/output/jepa-order13.g6"
cd "$repo"
LABELG="$NAUTY/labelg" uv run --python 3.13 examples/jepa-orders.py --rank
```

The five numbers on each `totals` line count seeds, intermediate choices, extensions sent to the matrix checks, passes through the degree and triangle check, and output records. The intermediate choices count different stages in the two searches.

```text
totals 1018997864 3083768437 2179565754 489395 2752
totals 1018997864 5296478892 76966871 3734460 1440
```
