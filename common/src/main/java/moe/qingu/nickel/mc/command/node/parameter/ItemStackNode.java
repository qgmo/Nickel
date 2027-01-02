/*
 * Copyright 2026 QGMoe
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 * 版权所有 2026 QGMoe
 * 根据Apache许可证第2.0版（“本许可证”）许可；
 * 除非符合本许可证的规定，否则你不得使用此文件。
 * 你可以在此获取本许可证的副本：
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * 除非所适用法律要求或经书面同意，在本许可证下分发的软件是“按原样”分发的，
 * 没有任何形式的担保或条件，不论明示或默示。
 * 请查阅本许可证了解有关本许可证下许可和限制的具体要求。
 * 中文译文来自开放原子开源基金会，非官方译文，如有疑议请以英文原文为准
 */

package moe.qingu.nickel.mc.command.node.parameter;

import moe.qingu.nickel.command.claim.ClaimResult;
import moe.qingu.nickel.command.exception.NickelException;
import moe.qingu.nickel.command.exception.NickelScanEOFSignal;
import moe.qingu.nickel.command.node.ICommandNode;
import moe.qingu.nickel.command.utils.OptionalMode;
import moe.qingu.nickel.reader.InputReader;
import moe.qingu.nickel.command.node.parameter.ParameterNode;
import moe.qingu.nickel.nbt.SNBTReader;
import moe.qingu.nickel.command.suggestor.DirectSuggestor;
import moe.qingu.nickel.command.claim.Claimer;
import moe.qingu.nickel.nbt.SNBTScanner;
import moe.qingu.nickel.util.ResourceLocations;
import net.minecraft.init.Items;
import net.minecraft.item.Item;
import net.minecraft.item.ItemStack;
import net.minecraft.nbt.NBTTagCompound;
import net.minecraft.util.ResourceLocation;

import javax.annotation.Nonnull;
import javax.annotation.Nullable;

/**
 * @author QiguaiAAAA
 */
public class ItemStackNode<S,B> extends ParameterNode<ItemStack,S,B> {
    public static final DefaultParser<ItemStack, Object> DEFAULT_PARSER =
            (node, context) -> new ItemStack(Items.AIR,1);
    public static final Claimer<Object> CLAIMER_WITH_NBT = ResourceLocations.CLAIM_RESOURCE_LOCATION_PRE
            .then(input -> input.canRead()? input.read() == '{'? ClaimResult.YES: ClaimResult.NO: ClaimResult.MAYBE);
    public static final DirectSuggestor.Static<ItemStack> DEFAULT_SUGGESTOR = DirectSuggestor.of(ItemSelectorNode.DEFAULT_SUGGESTOR.getData());

    protected final boolean allowNBT;
    protected int count = 1;
    protected int meta = 0;

    public ItemStackNode(@Nonnull final String name,
                         final boolean allowNBT,
                         @Nonnull final OptionalMode optional,
                         @Nullable final ICommandNode<? super S,? super B> child,
                         @Nullable final String localizedName,
                         @Nullable final String comment) {
        super(name, optional, child, localizedName, comment);
        this.allowNBT = allowNBT;
        setDefaultParser(DEFAULT_PARSER);
        setSuggestProvider(DEFAULT_SUGGESTOR);
    }

    public void setCount(final int count) {
        this.count = count;
    }

    public void setMeta(final int meta) {
        this.meta = meta;
    }

    @Nonnull
    @Override
    public Class<ItemStack> getTypeClass() {
        return ItemStack.class;
    }

    @Nonnull
    @Override
    public String getTypeTranslationKey() {
        return "nickel.command.parameter.minecraft.item_stack";
    }

    @Nonnull
    @Override
    public ItemStack parse(@Nonnull final InputReader<? extends S> input) throws NickelException {
        if(!allowNBT){
            final @Nonnull Item item = ItemSelectorNode.getItemFromToken(currentBranch, this, new ResourceLocation(input.readToken()));
            return new ItemStack(item,count,meta);
        }else return readStackWithNBT(input);
    }


    @Override
    public void scan(@Nonnull final InputReader<? extends S> input) throws NickelException, NickelScanEOFSignal {
        if(!allowNBT) input.skipContents();
        else scanStackWithNBT(input);
    }

    @Nonnull
    public ItemStack readStackWithNBT(@Nonnull final InputReader<? extends S> input) throws NickelException {
        input.skipWhitespaces();
        final int begin = input.getCursor();
        while (input.canRead() && !Character.isWhitespace(input.peek()) && input.peek() != '{') input.skip();
        final String itemId = input.getSubInput(begin,input.getCursor());
        final @Nonnull Item item = ItemSelectorNode.getItemFromToken(currentBranch, this, new ResourceLocation(itemId));

        final NBTTagCompound compound = !input.canRead() || Character.isWhitespace(input.peek())?null:SNBTReader.readSingleNBTFromInput(input);
        final ItemStack stack = new ItemStack(item,count,meta);
        stack.setTagCompound(compound);
        return stack;
    }

    public static void scanStackWithNBT(@Nonnull final InputReader<?> input) throws NickelException, NickelScanEOFSignal {
        input.skipWhitespaces();
        while (input.canRead() && !Character.isWhitespace(input.peek()) && input.peek() != '{') input.skip();
        if(input.canRead() && !Character.isWhitespace(input.peek())) SNBTScanner.scanSingleNBTFromInput(input);
    }

    @Nonnull
    @Override
    public ClaimResult recognise(@Nonnull final InputReader<? extends S> input) {
        if(allowNBT) return CLAIMER_WITH_NBT.judge(input);
        else return ResourceLocations.CLAIM_RESOURCE_LOCATION.judge(input);
    }
}
