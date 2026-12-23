"""Input lines for `boundary eval`: the neighbour (2,2,2,n-6) and the balanced trees with the same step at every
end from versuche/m-stern.md, table in section 1, first row."""


def neighbour(n):
    d = ["0=L", "1=J,0,0", "2=N,1,1,1", "3=J,2,0"]
    d += [f"{i}=J,{i - 1},0" for i in range(4, n - 4)]
    return ";".join(d) + f";C,{len(d) - 1},0"


def doubled(j):
    d = ["0=L", "1=J,0,0", "2=N,1,1,1"]
    for _ in range(j):
        d.append(f"{len(d)}=J,{len(d) - 1},{len(d) - 1}")
    return ";".join(d) + f";C,{len(d) - 1},{len(d) - 1}"


for n in (18, 21, 24, 30, 36, 48, 60, 96, 150, 192, 384, 768, 1536, 3072):
    print("neighbour pair=" + neighbour(n))
for j in range(1, 9):
    print("balanced pair=" + doubled(j))
