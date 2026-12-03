#!/usr/bin/env python3
# Copyright (c) 2026 Jorge Navani Bautista Serrano. Released under the GNU GPL, version 3 or later.
"""Laboratorio de la sesión 1: ¿qué sabe cada capa de `xn`?

    python3 Seminario/Sesion01/laboratorio.py          # la tabla de la sesión y tres experimentos
    python3 Seminario/Sesion01/laboratorio.py --check  # compara con los teoremas de Lean

Usa `scripts/fork.py`, que construye Γ̄ y el poset X desde cero, sin compartir código con Lean.
No hay datos inventados: el espacio de muestras es completo (las cuatro muestras `(d, n)`) y cada
número se calcula a partir de una ley que se escribe explícitamente.

Para experimentar, cambia la fusión (`XOR`, `AND`), la ley `ley(q)` o la lista de muestras.
"""
import itertools
import math
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "scripts"))
from fork import H, Net, condH, decided, partition  # noqa: E402

SUB = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")

# La red xn: 0 = dato d, 1 = ruido n, 2 = la fusión, 3 = copia de d.
RED = Net(4, [(0, 2), (1, 2), (0, 3)])
XOR = {2: lambda a: a[0] != a[1], 3: lambda a: a[0]}
AND = {2: lambda a: a[0] and a[1], 3: lambda a: a[0]}

MUESTRAS = list(itertools.product([False, True], repeat=2))  # (d, n)
P = [d for d, n in MUESTRAS]        # «el dato es verdadero»
Q = [d != n for d, n in MUESTRAS]   # «d xor n es verdadero»


def nombre(u):
    return str(u[1]) if u[0] == "o" else "A" + str(u[1]).translate(SUB)


def bit(b):
    return "1" if b else "0"


def ley(q):
    """El dato uniforme y el ruido con P(n = 1) = q, independientes."""
    return [0.5 * (q if n else 1 - q) for d, n in MUESTRAS]


def informacion(p, claves, etiqueta):
    """I(y ; P) = H(P) − H(P | y), en nats."""
    return H(p, partition(etiqueta)) - condH(p, etiqueta, partition(claves))


def puntos(red):
    """Los puntos de X, de arriba abajo (la tang primero)."""
    return sorted(red.X, key=lambda u: (u[0] != "t", u[1]))


def analiza(fusion, p, muestras=MUESTRAS):
    """Para cada punto de X: sus estados, si decide P y Q, y su información sobre P y Q. Si se
    escoge una parte de las muestras, la ley se condiciona a ellas (se renormaliza)."""
    corridas = [RED.run(fusion, {0: d, 1: n}) for d, n in muestras]
    idx = [MUESTRAS.index(m) for m in muestras]
    pP, pQ = [P[i] for i in idx], [Q[i] for i in idx]
    masa = sum(p[i] for i in idx)
    pp = [p[i] / masa for i in idx]
    filas = []
    for y in puntos(RED):
        claves = [RED.obs(y, v) for v in corridas]
        estados = [[muestras[i] for i in B] for B in partition(claves)]
        filas.append((y, estados, decided(claves, pP), decided(claves, pQ),
                      informacion(pp, claves, pP), informacion(pp, claves, pQ)))
    return corridas, filas


def muestra_tabla(titulo, fusion, p, muestras=MUESTRAS):
    corridas, filas = analiza(fusion, p, muestras)
    print(f"\n## {titulo}\n")
    print("Actividades (una columna por muestra (d, n)):")
    print("  capa  " + "  ".join(f"({bit(d)},{bit(n)})" for d, n in muestras))
    for b in range(RED.n):
        print(f"  {b:>4}  " + "  ".join(f"  {bit(v[b])}  " for v in corridas))
    print("\nPunto  estados                         decide P  decide Q  I(y;P)   I(y;Q)")
    for y, estados, dP, dQ, iP, iQ in filas:
        txt = " ".join("{" + ",".join(f"({bit(d)},{bit(n)})" for d, n in B) + "}" for B in estados)
        print(f"  {nombre(y):<4} {txt:<32} {'✓' if dP else '✗':^8}  {'✓' if dQ else '✗':^8}"
              f"  {iP:.4f}   {iQ:.4f}")


def check():
    """Lo que dicen los teoremas de XorNet, recalculado aquí."""
    _, filas = analiza(XOR, ley(0.5))
    t = {nombre(y): fila for y, *fila in filas}
    log2 = math.log(2)
    fallas = []

    def espera(cond, texto):
        if not cond:
            fallas.append(texto)

    # tang_injective (cuatro estados de una muestra), nonvacuous, decided_tang, synergy
    espera(sorted(map(len, t["A₂"][0])) == [1, 1, 1, 1], "tang_injective")
    espera(t["0"][1] and not t["2"][1] and t["A₂"][1], "nonvacuous")
    espera(all(t["A₂"][1:3]), "decided_tang (P y Q)")
    espera(not t["0"][2] and not t["1"][2] and t["A₂"][2], "synergy")
    # merge_destroys_information: I(0;P) = I(tang;P) = log 2, I(2;P) = 0
    espera(abs(t["0"][3] - log2) < 1e-12 and abs(t["A₂"][3] - log2) < 1e-12
           and abs(t["2"][3]) < 1e-12, "merge_destroys_information")
    # los ejercicios 3, 4 y 5, y el ejercicio 7 (la copia tiene los estados del dato)
    espera(not t["1"][1] and t["3"][1] and t["2"][2], "ejercicios 3, 4 y 5")
    espera(sorted(map(sorted, t["3"][0])) == sorted(map(sorted, t["0"][0])), "ejercicio 7")
    for f in fallas:
        print("LAB DISAGREES WITH LEAN:", f)
    print(f"lab 1: {7 - len(fallas)}/7 checks agree with the Lean theorems")
    return not fallas


def main():
    if "--check" in sys.argv:
        sys.exit(0 if check() else 1)
    print("# Laboratorio de la sesión 1: ¿qué sabe cada capa de xn?")
    print("P = «el dato es verdadero», Q = «d xor n es verdadero». Información en nats; log 2 = "
          f"{math.log(2):.4f}.")
    muestra_tabla("1. La red xn, ley uniforme (los teoremas de la sesión)", XOR, ley(0.5))
    muestra_tabla("2. Ruido sesgado: P(n = 1) = 1/4", XOR, ley(0.25))
    muestra_tabla("3. La fusión es «and» en lugar de «xor», ley uniforme", AND, ley(0.5))
    sin_ruido = [m for m in MUESTRAS if not m[1]]
    muestra_tabla("4. Sin ruido: sólo las muestras con n = 0 (toda capa no constante decide todo)",
                  XOR, ley(0.5), sin_ruido)
    print("\nPreguntas: ¿qué punto cambia de ✗ a ✓ en cada experimento? ¿Cuándo hay información"
          " sin decidir?")


if __name__ == "__main__":
    main()
